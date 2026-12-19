import Std

namespace OMA.Linear393032
def Reach : List (List Nat) → Nat → Prop
  | [], m => m = 0
  | xs::tail, m => ∃ d ∈ xs, ∃ y, Reach tail y ∧ m = d + y

def Holds (w u : Nat) (groups : List (List Nat)) (v : List Nat) : Prop :=
  ∀ b, b<u → ∀ i, (v.getD b 0).testBit i = true → i<w ∧ Reach groups (w*b+i)

theorem start (w u : Nat) (wp : 0<w) : Holds w u [] [1] := by
  intro b _ i hit
  cases b with
  | zero =>
    change (1:Nat).testBit i=true at hit
    rw [show 1=(2:Nat)^1-1 by decide,Nat.testBit_two_pow_sub_one] at hit
    have := of_decide_eq_true hit
    change i<w ∧ w*0+i=0
    omega
  | succ j =>
    change (0:Nat).testBit i=true at hit
    simp at hit

def mask (w : Nat) := (1 <<< w)-1
def cut (w x : Nat) := x &&& mask w

theorem seen {w i n : Nat} (h : (cut w n).testBit i = true) :
    i<w ∧ n.testBit i = true := by
  simpa [cut,mask,Nat.shiftLeft_eq,Nat.and_two_pow_sub_one_eq_mod,
    Nat.testBit_mod_two_pow] using h

def view (w : Nat) (v : List Nat) (b d : Nat) : Nat :=
  (if d/w ≤ b then v.getD (b-d/w) 0 <<< (d%w) else 0) |||
  (if d/w < b then v.getD (b-d/w-1) 0 >>> (w-d%w) else 0)

theorem window {w u : Nat} (wp : 0<w) {gs v}
    (prev : Holds w u gs v) {b d i : Nat} (bu : b<u)
    (h : (view w v b d).testBit i = true) :
    ∃ y, Reach gs y ∧ w*b+i=d+y := by
  have dm := Nat.div_add_mod d w
  have rm := Nat.mod_lt d wp
  rw [view,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with e|e
  · split at e
    · rename_i hq
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at e
      have ok := prev (b-d/w) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) bu) _ e.2
      have eq : w*(b-d/w)+w*(d/w)=w*b := by
        rw [← Nat.mul_add,Nat.sub_add_cancel hq]
      exact ⟨_,ok.2,by omega⟩
    · simp at e
  · split at e
    · rw [Nat.testBit_shiftRight] at e
      have ok := prev (b-d/w-1) (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) bu) _ e
      have eq : w*(b-d/w-1)+w*(d/w)+w=w*b := by
        rw [← Nat.mul_add,← Nat.mul_succ,show (b-d/w-1+d/w).succ=b by omega]
      exact ⟨_,ok.2,by omega⟩
    · simp at e

def collect (w : Nat) (v : List Nat) (b : Nat) : List Nat → Nat
  | [] => 0
  | d::xs => view w v b d ||| collect w v b xs

def block (w : Nat) (v xs : List Nat) (b : Nat) :=
  cut w (collect w v b xs)

theorem takeSource {w u : Nat} (wp : 0<w) {gs v}
    (prev : Holds w u gs v) {b i : Nat} (bu : b<u) (xs : List Nat)
    (hit : (collect w v b xs).testBit i=true) :
    Reach (xs::gs) (w*b+i) := by
  induction xs with
  | nil => simp [collect] at hit
  | cons a xs ih =>
    rw [collect,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h|h
    · exact ⟨a,List.mem_cons_self,window wp prev bu h⟩
    · have hg := ih h
      rw [Reach] at hg
      obtain ⟨z,mem,r⟩ := hg
      exact ⟨z,List.mem_cons_of_mem _ mem,r⟩

abbrev Strip := Nat × List Nat

def Joint (f g : List (List Nat)) (p bits : Nat) :=
  ∀ x, 2^22≤x → x<2^32 → Reach f x ∨ Reach g x ∨ bits.testBit (x%p)=true

def Several (f g : List (List Nat)) (ps ms : List Nat) :=
  ∀ j : Nat, j<ps.length → Joint f g (ps.getD j 0) (ms.getD j 0)

structure Family where
  offset : Nat
  first : List (List Nat)
  second : List (List Nat)

def Supplied (ps : List Nat) : List Family → List Strip → Prop
  | [], [] => True
  | r::rs, c::cs =>
    r.offset=c.1 ∧ Several r.first r.second ps c.2 ∧ Supplied ps rs cs
  | _, _ => False

def shift (p s bad : Nat) := (bad >>> s) ||| (bad <<< (p-s))

def stack (q : Nat) : Nat → Nat → Nat
  | 0, v => v
  | k+1, v => stack q k (v ||| (v >>> (q*2^k)))

def meet (p : Nat) : List (Nat × Nat) → Nat
  | [] => mask p
  | (s,v)::xs => shift p s v &&& meet p xs

structure Round where
  p : Nat
  tests : List (Nat × Nat)

def weave (q k : Nat) : List Round → Nat
  | [] => mask q
  | r::rs => stack q k (meet r.p r.tests) &&& weave q k rs

def biased (z p e w : Nat) :=
  (z^3+2048+32768*(p*2^32)-(w^3+e))/32768

def rightCube (z p e w : Nat) :=
  decide (e≤18432) && decide (3≤w) && decide (w≤32769) &&
  (z^3+2048+32768*(p*2^32) == w^3+e+32768*biased z p e w)

def periodOK (q k p : Nat) :=
  decide (0<p) && (p%q==0) && decide (p≤q*2^k)

def selected (ps : List Nat) (cs : List Strip) (z : Nat) (ws : List Nat) (j : Nat) :=
  let p := ps.getD j 0
  let pairs := (cs.zip ws).map fun (c,w) => (biased z p c.1 w%p,c.2.getD j 0)
  Round.mk p pairs

def usableIndex (q k : Nat) (ps : List Nat) (cs : List Strip) (z : Nat) (ws : List Nat) (j : Nat) :=
  let p := ps.getD j 0
  decide (j<ps.length) && periodOK q k p &&
    (cs.zip ws).all (fun (c,w) => rightCube z p c.1 w)

def screened (q k : Nat) (ps : List Nat) (cs : List Strip) (i : Nat) (ws js : List Nat) :=
  let z := 3+2*i
  js.all (usableIndex q k ps cs z ws) &&
    (weave q k (js.map (selected ps cs z ws)) == 0)

def Checked (ps : List Nat) (cs : List Strip) (start len : Nat) :=
  ∀ i, start≤i → i<start+len →
    ∃ q k : Nat, 0<q ∧ ∃ ws js : List Nat, screened q k ps cs i ws js=true

def Flexible (fs : List Family) :=
  ∃ ps cs, Supplied ps fs cs ∧ Checked ps cs 0 16384

theorem flex (ps : List Nat) (fs : List Family) (cs : List Strip)
    (table : Supplied ps fs cs) (hit : Checked ps cs 0 16384) : Flexible fs :=
  ⟨ps,cs,table,hit⟩

namespace Input
/- An executable formula for the inputs to all ten congruence checks.
   All mathematical implications below hold for arbitrary lists of groups. -/

def words (w u : Nat) : List (List Nat) → List Nat
  | [] => [1]
  | xs :: gs => (List.range u).map (block w (words w u gs) xs)

theorem mapped {α β : Type} (xs : List α) (f : α → β) (a : α) (d : β)
    (i : Nat) (hi : i < xs.length) : (xs.map f).getD i d = f (xs.getD i a) := by
  simp [List.getD_eq_getElem?_getD,hi]

theorem row {w u j : Nat} (hj : j < u) (xs : List Nat) (gs : List (List Nat)) :
    (words w u (xs :: gs)).getD j 0 = block w (words w u gs) xs j := by
  rw [words,mapped _ _ 0 _ _ (by simpa)]
  simp [List.getD_eq_getElem?_getD,hj]

theorem sound (w u : Nat) (wp : 0 < w) (gs : List (List Nat)) :
    Holds w u gs (words w u gs) := by
  induction gs with
  | nil => exact start _ _ wp
  | cons xs gs ih =>
    intro b bu i hi
    rw [row bu] at hi
    exact ⟨(seen hi).1,takeSource wp ih bu xs (seen hi).2⟩

theorem maskBit (w i : Nat) : (mask w).testBit i = decide (i<w) := by
  rw [mask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]

theorem collectOne {w b i d : Nat} (v xs : List Nat)
    (mem : d ∈ xs) (hit : (view w v b d).testBit i = true) :
    (collect w v b xs).testBit i = true := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rw [collect,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp mem with e|h
    · exact Or.inl (e ▸ hit)
    · exact Or.inr (ih h)

theorem complete {w u : Nat} (wp : 0 < w) (gs : List (List Nat)) :
    ∀ b, b<u → ∀ i, i<w → Reach gs (w*b+i) →
      ((words w u gs).getD b 0).testBit i = true := by
  induction gs with
  | nil =>
    intro b _ i _ h
    change w*b+i=0 at h
    have be : b=0 := by
      apply Classical.byContradiction
      intro hb
      have := Nat.mul_pos wp (show 0<b by omega)
      omega
    subst b
    simp [show i=0 by omega,words,List.getD]
  | cons xs gs ih =>
    intro b bu i iw reach
    obtain ⟨d,mem,y,r,eq⟩ := reach
    rw [row bu,block,cut,Nat.testBit_and,maskBit,decide_eq_true iw,Bool.and_true]
    apply collectOne _ _ mem
    rw [view,Nat.testBit_or,Bool.or_eq_true]
    have dm := Nat.div_add_mod d w
    have rm := Nat.mod_lt d wp
    have dw : d/w ≤ b := by
      apply Classical.byContradiction
      intro hd
      have h := Nat.mul_le_mul_left w (show b+1 ≤ d/w by omega)
      rw [Nat.mul_add,Nat.mul_one] at h
      omega
    have e : w*(b-d/w)+w*(d/w)=w*b := by
      rw [← Nat.mul_add,Nat.sub_add_cancel dw]
    by_cases cond : d%w ≤ i
    · left
      rw [if_pos dw,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨cond,ih (b-d/w) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) bu) (i-d%w) (by omega) ?_⟩
      rwa [show w*(b-d/w)+(i-d%w)=y by omega]
    · have lt : d/w < b := by
        apply Classical.byContradiction
        intro h
        rw [show d/w=b by omega] at dm
        omega
      have e' : w*(b-d/w-1)+w*(d/w)+w=w*b := by
        rw [← Nat.mul_add,← Nat.mul_succ,show (b-d/w-1+d/w).succ=b by omega]
      right
      rw [if_pos lt,Nat.testBit_shiftRight]
      apply ih (b-d/w-1) (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)) bu) (w-d%w+i) (by omega)
      rwa [show w*(b-d/w-1)+(w-d%w+i)=y by omega]

/-- A one marks an integer above the cutoff missed by both menus. -/
def gaps (w u : Nat) (f g : List (List Nat)) (b : Nat) :=
  let a := (words w u f).getD b 0
  let c := (words w u g).getD b 0
  mask w ^^^ cut w (a ||| c ||| mask (2^22-w*b))

theorem exactWord {w u b i : Nat} (wp : 0<w) (bu : b<u) (iw : i<w) (f : List (List Nat)) :
    ((words w u f).getD b 0).testBit i = true ↔ Reach f (w*b+i) :=
  ⟨fun h => (sound w u wp f b bu i h).2, complete wp f b bu i iw⟩

theorem exactGaps {w u b : Nat} (wp : 0<w) (bu : b<u) (f g : List (List Nat)) (i : Nat) :
    (gaps w u f g b).testBit i = true ↔
      i<w ∧ 2^22 ≤ w*b+i ∧ ¬Reach f (w*b+i) ∧ ¬Reach g (w*b+i) := by
  by_cases iw : i<w
  · rw [← exactWord wp bu iw f,← exactWord wp bu iw g]
    have sub : (i < 2^22 - w*b) ↔ ¬ 2^22 ≤ w*b+i := by omega
    simp [gaps,cut,maskBit,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,iw,
      sub,and_comm]
  · simp [gaps,cut,maskBit,Nat.testBit_and,Nat.testBit_xor,iw]

def spin (w p b v : Nat) :=
  let s := w*b%p
  cut p ((v <<< s) ||| (v >>> (p-s)) ||| (v >>> (2*p-s)))

theorem exactSpin (w p b v i : Nat) (wp : 0<w) (bound : w ≤ 2*p)
    (small : ∀ j, v.testBit j = true → j<w) :
    (spin w p b v).testBit i = true ↔
      ∃ j, v.testBit j = true ∧ (w*b+j)%p=i := by
  have pos : 0<p := by omega
  let s := w*b%p
  have sl : s<p := Nat.mod_lt _ pos
  have eq (j : Nat) : (w*b+j)%p = (s+j)%p := (Nat.mod_add_mod _ _ _).symm
  change (cut p ((v <<< s) ||| (v >>> (p-s)) ||| (v >>> (2*p-s)))).testBit i = true ↔ _
  rw [cut,Nat.testBit_and,maskBit,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true,
    Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  constructor
  · rintro ⟨(⟨le,h⟩|h)|h,ip⟩
    · exact ⟨_,h,by rw [eq,Nat.add_sub_of_le le,Nat.mod_eq_of_lt ip]⟩
    · exact ⟨_,h,by rw [eq,show s+(p-s+i)=i+p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt ip]⟩
    · exact ⟨_,h,by rw [eq,show s+(2*p-s+i)=i+p+p by omega,Nat.add_mod_right,
        Nat.add_mod_right,Nat.mod_eq_of_lt ip]⟩
  · rintro ⟨j,h,rfl⟩
    refine ⟨?_,Nat.mod_lt _ pos⟩
    rw [eq]
    have jw := small _ h
    by_cases a : s+j < p
    · rw [Nat.mod_eq_of_lt a]
      exact Or.inl (Or.inl ⟨by omega,by rwa [show s+j-s=j by omega]⟩)
    by_cases c : s+j < 2*p
    · have e : (s+j)%p = s+j-p := by
        calc
          _ = (s+j-p+p)%p := by congr 1; omega
          _ = _ := by rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
      exact Or.inl (Or.inr (by rwa [show p-s+(s+j)%p=j by omega]))
    have e : (s+j)%p = s+j-2*p := by
      calc
        _ = (s+j-2*p+p+p)%p := by congr 1; omega
        _ = _ := by rw [Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    exact Or.inr (by rwa [show 2*p-s+(s+j)%p=j by omega])

def unionBits (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => a n ||| unionBits a n

theorem inUnion (a : Nat → Nat) (n i : Nat) :
    (unionBits a n).testBit i = true ↔ ∃ b, b<n ∧ (a b).testBit i = true := by
  induction n with
  | zero => simp [unionBits]
  | succ n ih =>
    rw [unionBits,Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨b,bn,h⟩)
      · exact ⟨n,by omega,h⟩
      · exact ⟨b,by omega,h⟩
    · rintro ⟨b,bn,h⟩
      by_cases e : b=n
      · exact Or.inl (e ▸ h)
      · exact Or.inr ⟨b,by omega,h⟩

def residues (w u : Nat) (f g : List (List Nat)) (p : Nat) : Nat :=
  unionBits (fun b => spin w p b (gaps w u f g b)) u

/-- The mask depends only on the menus, the interval and the modulus. -/
theorem exactResidues {w u p : Nat} (wp : 0<w) (area : w*u=2^32) (bound : w ≤ 2*p)
    (f g : List (List Nat)) (i : Nat) :
    (residues w u f g p).testBit i = true ↔
      ∃ x, 2^22 ≤ x ∧ x < 2^32 ∧ ¬Reach f x ∧ ¬Reach g x ∧ x%p=i := by
  rw [residues,inUnion]
  have small (b : Nat) (bu : b<u) (j : Nat) (hit : (gaps w u f g b).testBit j = true) :
      j<w := ((exactGaps wp bu f g j).mp hit).1
  constructor
  · rintro ⟨b,bu,h⟩
    obtain ⟨j,hit,eq⟩ := (exactSpin _ _ _ _ _ wp bound (small b bu)).mp h
    obtain ⟨jw,lo,nf,ng⟩ := (exactGaps wp bu f g j).mp hit
    have ub := Nat.mul_le_mul_left w (show b+1 ≤ u by omega)
    rw [Nat.mul_add,Nat.mul_one] at ub
    exact ⟨w*b+j,lo,by omega,nf,ng,eq⟩
  · rintro ⟨x,lo,hi,nf,ng,rfl⟩
    have bu : x/w<u := (Nat.div_lt_iff_lt_mul wp).mpr (by rwa [Nat.mul_comm,area])
    refine ⟨x/w,bu,(exactSpin _ _ _ _ _ wp bound (small _ bu)).mpr ?_⟩
    refine ⟨x%w,(exactGaps wp bu f g _).mpr ?_,by rw [Nat.div_add_mod]⟩
    rw [Nat.div_add_mod]
    exact ⟨Nat.mod_lt _ wp,lo,nf,ng⟩

theorem joint {w u p : Nat} (wp : 0<w) (area : w*u=2^32) (bound : w ≤ 2*p)
    (f g : List (List Nat)) : Joint f g p (residues w u f g p) := by
  intro x lo hi
  by_cases hf : Reach f x
  · exact Or.inl hf
  by_cases hg : Reach g x
  · exact Or.inr (Or.inl hg)
  exact Or.inr (Or.inr ((exactResidues wp area bound f g _).mpr ⟨x,lo,hi,hf,hg,rfl⟩))

def inputs (w u : Nat) (ps : List Nat) (fs : List Family) : List Strip :=
  fs.map fun r => (r.offset,ps.map (residues w u r.first r.second))

theorem supplied {w u : Nat} (wp : 0<w) (area : w*u=2^32) (ps : List Nat)
    (bounds : ∀ p ∈ ps, w ≤ 2*p) (fs : List Family) :
    Supplied ps fs (inputs w u ps fs) := by
  induction fs with
  | nil => trivial
  | cons r rs ih =>
    refine ⟨rfl,?_,ih⟩
    intro j hj
    change Joint r.first r.second (ps.getD j 0)
      ((ps.map (residues w u r.first r.second)).getD j 0)
    rw [mapped _ _ 0 _ _ hj]
    apply joint wp area (bounds _ ?_)
    simp [List.getD_eq_getElem?_getD,hj,List.getElem_mem]

#print axioms exactResidues
#print axioms supplied

/-- Changing the block width cannot change a projected mask. -/
theorem independent {w u v n p : Nat}
    (wp : 0<w) (wa : w*u=2^32) (wb : w ≤ 2*p)
    (vp : 0<v) (va : v*n=2^32) (vb : v ≤ 2*p) (f g : List (List Nat)) :
    residues w u f g p = residues v n f g p := by
  apply Nat.eq_of_testBit_eq
  intro i
  exact Bool.eq_iff_iff.mpr ((exactResidues wp wa wb f g i).trans
    (exactResidues vp va vb f g i).symm)

/-- Every admissible mask contains all the bits in this one. -/
theorem least {w u p bits : Nat} (wp : 0<w) (area : w*u=2^32) (bound : w ≤ 2*p)
    (f g : List (List Nat)) :
    Joint f g p bits ↔ ∀ i, (residues w u f g p).testBit i = true → bits.testBit i = true := by
  constructor
  · intro h i hit
    obtain ⟨x,lo,hi,nf,ng,rfl⟩ := (exactResidues wp area bound f g i).mp hit
    exact ((h x lo hi).resolve_left nf).resolve_left ng
  · intro h x lo hi
    exact (joint wp area bound f g x lo hi).imp_right (fun z => z.imp_right (h _))

#print axioms least
#print axioms independent

#print axioms complete
end Input

namespace Input

def g0 : List Nat := [0, 64, 2097152]
def g1 : List Nat := [0, 64, 1048576]
def g2 : List Nat := [0, 1, 65536]
def g3 : List Nat := [0, 1, 8192, 67108864]
def g4 : List Nat := [0, 1, 4096, 16777216]
def g5 : List Nat := [0, 8, 16384, 33554432]
def g6 : List Nat := [0, 64, 65536, 67108864]
def g7 : List Nat := [0, 64, 32768, 16777216]
def g8 : List Nat := [0, 1, 256, 65536, 16777216]
def g9 : List Nat := [0, 64, 8192, 1048576, 134217728]
def g10 : List Nat := [0, 1, 64, 4096, 262144, 16777216, 1073741824]
def g11 : List Nat := [0, 2, 64, 2048, 65536, 2097152, 67108864, 2147483648]
def g12 : List Nat := [0, 1, 16, 256, 4096, 65536, 1048576, 16777216, 268435456]
def g13 : List Nat := [0, 1, 8, 64, 512, 4096, 32768, 262144, 2097152, 16777216, 134217728, 1073741824]
def g14 : List Nat := [0, 1, 4, 16, 64, 256, 1024, 4096, 16384, 65536, 262144, 1048576, 4194304, 16777216, 67108864, 268435456, 1073741824]
def g15 : List Nat := [0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648]
def g16 : List Nat := [0, 5, 39, 150, 410, 915, 1785, 3164, 5220, 8145, 12155, 17490, 24414, 33215, 44205, 57720, 74120, 93789, 117135, 144590, 176610, 213675, 256289, 304980, 360300, 422825, 493155, 571914, 659750, 757335, 865365, 984560, 1115664, 1259445, 1416695, 1588230, 1774890, 1977539, 2197065, 2434380, 2690420, 2966145, 3262539, 3580610, 3921390, 4285935, 4675325, 5090664, 5533080, 6003725, 6503775, 7034430, 7596914, 8192475, 8822385, 9487940, 10190460, 10931289, 11711795, 12533370, 13397430, 14305415, 15258789, 16259040, 17307680, 18406245, 19556295, 20759414, 22017210, 23331315, 24703385, 26135100, 27628164, 29184305, 30805275, 32492850, 34248830, 36075039, 37973325, 39945560, 41993640, 44119485, 46325039, 48612270, 50983170, 53439755, 55984065, 58618164, 61344140, 64164105, 67080195, 70094570, 73209414, 76426935, 79749365, 83178960, 86718000, 90368789, 94133655, 98014950, 102015050, 106136355, 110381289, 114752300, 119251860, 123882465, 128646635, 133546914, 138585870, 143766095, 149090205, 154560840, 160180664, 165952365, 171878655, 177962270, 184205970, 190612539, 197184785, 203925540, 210837660, 217924025, 225187539, 232631130, 240257750, 248070375, 256072005, 264265664, 272654400, 281241285, 290029415, 299021910, 308221914, 317632595, 327257145, 337098780, 347160740, 357446289, 367958715, 378701330, 389677470, 400890495, 412343789, 424040760, 435984840, 448179485, 460628175, 473334414, 486301730, 499533675, 513033825, 526805780, 540853164, 555179625, 569788835, 584684490, 599870310, 615350039, 631127445, 647206320, 663590480, 680283765, 697290039, 714613190, 732257130, 750225795, 768523145, 787153164, 806119860, 825427265, 845079435, 865080450, 885434414, 906145455, 927217725, 948655400, 970462680, 992643789, 1015202975, 1038144510, 1061472690, 1085191835, 1109306289, 1133820420, 1158738620, 1184065305, 1209804915, 1235961914, 1262540790, 1289546055, 1316982245, 1344853920, 1373165664, 1401922085, 1431127815, 1460787510, 1490905850, 1521487539, 1552537305, 1584059900, 1616060100, 1648542705, 1681512539, 1714974450, 1748933310, 1783394015, 1818361485, 1853840664, 1889836520, 1926354045, 1963398255, 2000974190, 2039086914, 2077741515, 2116943105, 2156696820, 2197007820, 2237881289, 2279322435, 2321336490, 2363928710, 2407104375, 2450868789, 2495227280, 2540185200, 2585747925, 2631920855, 2678709414, 2726119050, 2774155235, 2822823465, 2872129260, 2922078164, 2972675745, 3023927595, 3075839330, 3128416590, 3181665039, 3235590365, 3290198280, 3345494520, 3401484845, 3458175039, 3515570910, 3573678290, 3632503035, 3692051025, 3752328164, 3813340380, 3875093625, 3937593875, 4000847130, 4064859414, 4129636775, 4195185285, 4261511040]
def g17 : List Nat := [1, 16, 81, 256, 625, 1296, 2401, 4096, 6561, 10000, 14641, 20736, 28561, 38416, 50625, 65536, 83521, 104976, 130321, 160000, 194481, 234256, 279841, 331776, 390625, 456976, 531441, 614656, 707281, 810000, 923521, 1048576, 1185921, 1336336, 1500625, 1679616, 1874161, 2085136, 2313441, 2560000, 2825761, 3111696, 3418801, 3748096, 4100625, 4477456, 4879681, 5308416, 5764801, 6250000, 6765201, 7311616, 7890481, 8503056, 9150625, 9834496, 10556001, 11316496, 12117361, 12960000, 13845841, 14776336, 15752961, 16777216, 17850625, 18974736, 20151121, 21381376, 22667121, 24010000, 25411681, 26873856, 28398241, 29986576, 31640625, 33362176, 35153041, 37015056, 38950081, 40960000, 43046721, 45212176, 47458321, 49787136, 52200625, 54700816, 57289761, 59969536, 62742241, 65610000, 68574961, 71639296, 74805201, 78074896, 81450625, 84934656, 88529281, 92236816, 96059601, 100000000, 104060401, 108243216, 112550881, 116985856, 121550625, 126247696, 131079601, 136048896, 141158161, 146410000, 151807041, 157351936, 163047361, 168896016, 174900625, 181063936, 187388721, 193877776, 200533921, 207360000, 214358881, 221533456, 228886641, 236421376, 244140625, 252047376, 260144641, 268435456, 276922881, 285610000, 294499921, 303595776, 312900721, 322417936, 332150625, 342102016, 352275361, 362673936, 373301041, 384160000, 395254161, 406586896, 418161601, 429981696, 442050625, 454371856, 466948881, 479785216, 492884401, 506250000, 519885601, 533794816, 547981281, 562448656, 577200625, 592240896, 607573201, 623201296, 639128961, 655360000, 671898241, 688747536, 705911761, 723394816, 741200625, 759333136, 777796321, 796594176, 815730721, 835210000, 855036081, 875213056, 895745041, 916636176, 937890625, 959512576, 981506241, 1003875856, 1026625681, 1049760000, 1073283121, 1097199376, 1121513121, 1146228736, 1171350625, 1196883216, 1222830961, 1249198336, 1275989841, 1303210000, 1330863361, 1358954496, 1387488001, 1416468496, 1445900625, 1475789056, 1506138481, 1536953616, 1568239201, 1600000000, 1632240801, 1664966416, 1698181681, 1731891456, 1766100625, 1800814096, 1836036801, 1871773696, 1908029761, 1944810000, 1982119441, 2019963136, 2058346161, 2097273616, 2136750625, 2176782336, 2217373921, 2258530576, 2300257521, 2342560000, 2385443281, 2428912656, 2472973441, 2517630976, 2562890625, 2608757776, 2655237841, 2702336256, 2750058481, 2798410000, 2847396321, 2897022976, 2947295521, 2998219536, 3049800625, 3102044416, 3154956561, 3208542736, 3262808641, 3317760000, 3373402561, 3429742096, 3486784401, 3544535296, 3603000625, 3662186256, 3722098081, 3782742016, 3844124001, 3906250000, 3969126001, 4032758016, 4097152081, 4162314256, 4228250625]
def g18 : List Nat := [0]
def g19 : List Nat := [0, 4096, 134217728]
def g20 : List Nat := [0, 4, 65536, 1073741824]
def g21 : List Nat := [0, 4096, 33554432]
def g22 : List Nat := [0, 4, 8192, 16777216]
def g23 : List Nat := [0, 4, 4096, 4194304]
def g24 : List Nat := [0, 4, 512, 65536, 8388608, 1073741824]
def g25 : List Nat := [0, 4, 128, 4096, 131072, 4194304, 134217728]
def g26 : List Nat := [0, 256, 16777216]
def g27 : List Nat := [0, 512, 16777216]
def g28 : List Nat := [0, 16, 262144]
def g29 : List Nat := [0, 64, 524288]
def g30 : List Nat := [0, 256, 524288, 1073741824]
def g31 : List Nat := [0, 16, 16384, 16777216]
def g32 : List Nat := [0, 16, 2048, 262144, 33554432]
def g33 : List Nat := [0, 16, 512, 16384, 524288, 16777216, 536870912]
def g34 : List Nat := [0, 1024, 16777216]
def g35 : List Nat := [0, 128, 1048576]
def g36 : List Nat := [0, 1, 2048, 4194304]
def g37 : List Nat := [0, 1, 512, 262144, 134217728]
def g38 : List Nat := [0, 16, 4096, 1048576, 268435456]
def g39 : List Nat := [0, 8, 1024, 131072, 16777216, 2147483648]
def g40 : List Nat := [0, 1024]
def g41 : List Nat := [0, 64, 131072, 268435456]
def g42 : List Nat := [0, 8, 4096, 2097152, 1073741824]
def g43 : List Nat := [0, 512]
def g44 : List Nat := [0, 1, 16384, 268435456]
def g45 : List Nat := [0, 8, 65536, 536870912]
def g46 : List Nat := [0, 1, 128, 16384, 2097152, 268435456]
def g47 : List Nat := [0, 1, 16384]
def g48 : List Nat := [0, 256, 4194304]
def g49 : List Nat := [0, 32, 65536, 134217728]
def g50 : List Nat := [0, 2, 256, 32768, 4194304, 536870912]
def g51 : List Nat := [0, 512, 4194304]
def g52 : List Nat := [0, 512, 1048576, 2147483648]
def g53 : List Nat := [0, 1, 1024, 1048576, 1073741824]
def g54 : List Nat := [0, 1, 32, 1024, 32768, 1048576, 33554432, 1073741824]
def g55 : List Nat := [0, 8, 262144]
def g56 : List Nat := [0, 1024, 8388608]
def g57 : List Nat := [0, 256, 262144, 268435456]
def g58 : List Nat := [0, 8, 256, 8192, 262144, 8388608, 268435456]
def g59 : List Nat := [0, 8]
def g60 : List Nat := [0, 4, 65536]
def g61 : List Nat := [0, 2, 16384, 134217728]
def g62 : List Nat := [0, 16, 32768, 67108864]

def p624 : List Nat := [2097152, 3407872, 4194304, 4980736]
def f624 : List Family := [
  ⟨2048,[g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16],[g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16]⟩,
  ⟨0,[g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g17],[g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g17]⟩,
  ⟨2112,[g18,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16],[g18,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16]⟩,
  ⟨64,[g18,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g17],[g18,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g17]⟩,
  ⟨2176,[g0,g18,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16],[g0,g18,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16]⟩]
def c624 := inputs 4194304 1024 p624 f624
theorem s624 : Supplied p624 f624 c624 :=
  supplied (by decide : 0<4194304) (by decide : 4194304*1024=2^32) p624 (by decide +kernel) f624

def p768 : List Nat := [2097152, 3407872, 4194304, 4980736, 6029312, 8388608, 12320768, 16777216, 23330816]
def f768 : List Family := [
  ⟨2048,[g19,g20,g2,g21,g4,g22,g23,g7,g8,g24,g10,g25,g12,g13,g14,g15,g16],[g19,g20,g2,g21,g4,g22,g23,g7,g8,g24,g10,g25,g12,g13,g14,g15,g16]⟩,
  ⟨6144,[g18,g20,g2,g21,g4,g22,g23,g7,g8,g24,g10,g25,g12,g13,g14,g15,g16],[g18,g20,g2,g21,g4,g22,g23,g7,g8,g24,g10,g25,g12,g13,g14,g15,g16]⟩,
  ⟨2056,[g19,g18,g2,g21,g4,g22,g23,g7,g8,g24,g10,g25,g12,g13,g14,g15,g16],[g19,g18,g2,g21,g4,g22,g23,g7,g8,g24,g10,g25,g12,g13,g14,g15,g16]⟩,
  ⟨0,[g19,g20,g2,g21,g4,g22,g23,g7,g8,g24,g10,g25,g12,g13,g14,g15,g17],[g19,g20,g2,g21,g4,g22,g23,g7,g8,g24,g10,g25,g12,g13,g14,g15,g17]⟩]
def c768 := inputs 4194304 1024 p768 f768
theorem s768 : Supplied p768 f768 c768 :=
  supplied (by decide : 0<4194304) (by decide : 4194304*1024=2^32) p768 (by decide +kernel) f768

def p696 : List Nat := [2097152, 3407872, 4194304, 4980736, 6029312, 8388608, 12320768, 16777216]
def f696 : List Family := [
  ⟨2048,[g26,g27,g28,g29,g4,g30,g31,g7,g8,g32,g10,g33,g12,g13,g14,g15,g16],[g26,g27,g28,g29,g4,g30,g31,g7,g8,g32,g10,g33,g12,g13,g14,g15,g16]⟩,
  ⟨2560,[g26,g18,g28,g29,g4,g30,g31,g7,g8,g32,g10,g33,g12,g13,g14,g15,g16],[g26,g18,g28,g29,g4,g30,g31,g7,g8,g32,g10,g33,g12,g13,g14,g15,g16]⟩,
  ⟨2080,[g26,g27,g18,g29,g4,g30,g31,g7,g8,g32,g10,g33,g12,g13,g14,g15,g16],[g26,g27,g18,g29,g4,g30,g31,g7,g8,g32,g10,g33,g12,g13,g14,g15,g16]⟩,
  ⟨0,[g26,g27,g28,g29,g4,g30,g31,g7,g8,g32,g10,g33,g12,g13,g14,g15,g17],[g26,g27,g28,g29,g4,g30,g31,g7,g8,g32,g10,g33,g12,g13,g14,g15,g17]⟩,
  ⟨512,[g26,g18,g28,g29,g4,g30,g31,g7,g8,g32,g10,g33,g12,g13,g14,g15,g17],[g26,g18,g28,g29,g4,g30,g31,g7,g8,g32,g10,g33,g12,g13,g14,g15,g17]⟩,
  ⟨32,[g26,g27,g18,g29,g4,g30,g31,g7,g8,g32,g10,g33,g12,g13,g14,g15,g17],[g26,g27,g18,g29,g4,g30,g31,g7,g8,g32,g10,g33,g12,g13,g14,g15,g17]⟩,
  ⟨2176,[g18,g27,g28,g29,g4,g30,g31,g7,g8,g32,g10,g33,g12,g13,g14,g15,g16],[g18,g27,g28,g29,g4,g30,g31,g7,g8,g32,g10,g33,g12,g13,g14,g15,g16]⟩]
def c696 := inputs 4194304 1024 p696 f696
theorem s696 : Supplied p696 f696 c696 :=
  supplied (by decide : 0<4194304) (by decide : 4194304*1024=2^32) p696 (by decide +kernel) f696

def p396 : List Nat := [16777216, 24117248, 32505856, 33554432, 42700352, 45088768, 59768832, 63529792, 66060288, 67108864, 74448896, 87031808, 91115013, 101022784]
def f396 : List Family := [
  ⟨2048,[g34,g35,g4,g36,g31,g37,g38,g39,g10,g33,g12,g13,g14,g15,g16],[g18,g35,g4,g36,g31,g37,g38,g39,g10,g33,g12,g13,g14,g15,g17]⟩,
  ⟨4096,[g18,g35,g4,g36,g31,g37,g38,g39,g10,g33,g12,g13,g14,g15,g16],[g18,g35,g4,g36,g31,g37,g38,g39,g10,g33,g12,g13,g14,g15,g16]⟩,
  ⟨2560,[g40,g18,g4,g36,g31,g37,g38,g39,g10,g33,g12,g13,g14,g15,g16],[g40,g18,g4,g36,g31,g37,g38,g39,g10,g33,g12,g13,g14,g15,g16]⟩,
  ⟨0,[g34,g35,g4,g36,g31,g37,g38,g39,g10,g33,g12,g13,g14,g15,g17],[g34,g35,g4,g36,g31,g37,g38,g39,g10,g33,g12,g13,g14,g15,g17]⟩,
  ⟨512,[g40,g18,g4,g36,g31,g37,g38,g39,g10,g33,g12,g13,g14,g15,g17],[g40,g18,g4,g36,g31,g37,g38,g39,g10,g33,g12,g13,g14,g15,g17]⟩]
def c396 := inputs 33554432 128 p396 f396
theorem s396 : Supplied p396 f396 c396 :=
  supplied (by decide : 0<33554432) (by decide : 33554432*128=2^32) p396 (by decide +kernel) f396

def p456 : List Nat := [16777216, 24117248, 32505856, 33554432, 45088768, 59768832, 66060288, 67108864, 74448896, 114155591]
def f456 : List Family := [
  ⟨2048,[g27,g1,g21,g41,g4,g31,g42,g8,g9,g10,g33,g12,g13,g14,g15,g16],[g27,g1,g21,g41,g4,g31,g42,g8,g9,g10,g33,g12,g13,g14,g15,g16]⟩,
  ⟨2176,[g43,g18,g21,g41,g4,g31,g42,g8,g9,g10,g33,g12,g13,g14,g15,g16],[g43,g18,g21,g41,g4,g31,g42,g8,g9,g10,g33,g12,g13,g14,g15,g16]⟩,
  ⟨18432,[g27,g1,g18,g41,g4,g31,g42,g8,g9,g10,g33,g12,g13,g14,g15,g16],[g27,g1,g18,g41,g4,g31,g42,g8,g9,g10,g33,g12,g13,g14,g15,g16]⟩,
  ⟨3072,[g27,g1,g21,g18,g4,g31,g42,g8,g9,g10,g33,g12,g13,g14,g15,g16],[g27,g1,g21,g18,g4,g31,g42,g8,g9,g10,g33,g12,g13,g14,g15,g16]⟩,
  ⟨0,[g27,g1,g21,g41,g4,g31,g42,g8,g9,g10,g33,g12,g13,g14,g15,g17],[g27,g1,g21,g41,g4,g31,g42,g8,g9,g10,g33,g12,g13,g14,g15,g17]⟩]
def c456 := inputs 33554432 128 p456 f456
theorem s456 : Supplied p456 f456 c456 :=
  supplied (by decide : 0<33554432) (by decide : 33554432*128=2^32) p456 (by decide +kernel) f456

def p504 : List Nat := [16777216, 18612224, 23330816, 29360128, 36438016, 40108032, 44826624, 45088768, 58458112, 66846720, 73662464]
def f504 : List Family := [
  ⟨2048,[g44,g45,g22,g4,g6,g37,g8,g46,g10,g11,g12,g13,g14,g15,g16],[g44,g45,g22,g4,g6,g37,g8,g46,g10,g11,g12,g13,g14,g15,g16]⟩,
  ⟨2080,[g47,g18,g22,g4,g6,g37,g8,g46,g10,g11,g12,g13,g14,g15,g16],[g47,g18,g22,g4,g6,g37,g8,g46,g10,g11,g12,g13,g14,g15,g16]⟩,
  ⟨2112,[g44,g45,g18,g4,g6,g37,g8,g46,g10,g11,g12,g13,g14,g15,g16],[g44,g45,g18,g4,g6,g37,g8,g46,g10,g11,g12,g13,g14,g15,g16]⟩,
  ⟨0,[g44,g45,g22,g4,g6,g37,g8,g46,g10,g11,g12,g13,g14,g15,g17],[g44,g45,g22,g4,g6,g37,g8,g46,g10,g11,g12,g13,g14,g15,g17]⟩,
  ⟨32,[g47,g18,g22,g4,g6,g37,g8,g46,g10,g11,g12,g13,g14,g15,g17],[g47,g18,g22,g4,g6,g37,g8,g46,g10,g11,g12,g13,g14,g15,g17]⟩]
def c504 := inputs 33554432 128 p504 f504
theorem s504 : Supplied p504 f504 c504 :=
  supplied (by decide : 0<33554432) (by decide : 33554432*128=2^32) p504 (by decide +kernel) f504

def p468 : List Nat := [16777216, 24117248, 32505856, 33554432, 42700352, 45088768, 59768832, 63529792, 66060288, 67108864, 74448896, 87031808, 92691008, 101022784, 123935168]
def f468 : List Family := [
  ⟨2048,[g48,g49,g38,g3,g4,g23,g37,g50,g10,g25,g12,g13,g14,g15,g16],[g48,g49,g18,g3,g4,g23,g37,g50,g10,g25,g12,g13,g14,g15,g17]⟩,
  ⟨2560,[g18,g49,g38,g3,g4,g23,g37,g50,g10,g25,g12,g13,g14,g15,g16],[g48,g18,g38,g3,g4,g23,g37,g50,g10,g25,g12,g13,g14,g15,g16]⟩,
  ⟨0,[g48,g49,g38,g3,g4,g23,g37,g50,g10,g25,g12,g13,g14,g15,g17],[g48,g49,g38,g3,g4,g23,g37,g50,g10,g25,g12,g13,g14,g15,g17]⟩,
  ⟨512,[g18,g49,g38,g3,g4,g23,g37,g50,g10,g25,g12,g13,g14,g15,g17],[g48,g18,g38,g3,g4,g23,g37,g50,g10,g25,g12,g13,g14,g15,g17]⟩,
  ⟨4096,[g48,g49,g18,g3,g4,g23,g37,g50,g10,g25,g12,g13,g14,g15,g16],[g48,g49,g18,g3,g4,g23,g37,g50,g10,g25,g12,g13,g14,g15,g16]⟩]
def c468 := inputs 33554432 128 p468 f468
theorem s468 : Supplied p468 f468 c468 :=
  supplied (by decide : 0<33554432) (by decide : 33554432*128=2^32) p468 (by decide +kernel) f468

def p420 : List Nat := [16777216, 24117248, 32505856, 33554432, 42700352, 45088768, 59768832, 63529792, 66060288, 67108864, 73944512, 74448896, 82276288, 87031808, 101022784, 111437504]
def f420 : List Family := [
  ⟨2048,[g44,g51,g52,g42,g4,g53,g38,g46,g10,g54,g12,g13,g14,g15,g16],[g47,g18,g52,g42,g4,g53,g38,g46,g10,g54,g12,g13,g14,g15,g17]⟩,
  ⟨4096,[g47,g18,g52,g42,g4,g53,g38,g46,g10,g54,g12,g13,g14,g15,g16],[g47,g18,g52,g42,g4,g53,g38,g46,g10,g54,g12,g13,g14,g15,g16]⟩,
  ⟨10240,[g44,g51,g18,g42,g4,g53,g38,g46,g10,g54,g12,g13,g14,g15,g16],[g44,g51,g18,g42,g4,g53,g38,g46,g10,g54,g12,g13,g14,g15,g16]⟩,
  ⟨0,[g44,g51,g52,g42,g4,g53,g38,g46,g10,g54,g12,g13,g14,g15,g17],[g44,g51,g52,g42,g4,g53,g38,g46,g10,g54,g12,g13,g14,g15,g17]⟩,
  ⟨8192,[g44,g51,g18,g42,g4,g53,g38,g46,g10,g54,g12,g13,g14,g15,g17],[g44,g51,g18,g42,g4,g53,g38,g46,g10,g54,g12,g13,g14,g15,g17]⟩,
  ⟨2560,[g44,g51,g52,g18,g4,g53,g38,g46,g10,g54,g12,g13,g14,g15,g16],[g44,g51,g52,g18,g4,g53,g38,g46,g10,g54,g12,g13,g14,g15,g16]⟩]
def c420 := inputs 33554432 128 p420 f420
theorem s420 : Supplied p420 f420 c420 :=
  supplied (by decide : 0<33554432) (by decide : 33554432*128=2^32) p420 (by decide +kernel) f420

def p432 : List Nat := [16777216, 24117248, 32505856, 33554432, 42700352, 45088768, 59768832, 63529792, 66060288, 67108864, 73944512, 74448896, 82276288, 87031808, 92691008]
def f432 : List Family := [
  ⟨2048,[g55,g20,g56,g30,g4,g57,g37,g8,g24,g10,g58,g12,g13,g14,g15,g16],[g55,g20,g56,g30,g4,g57,g37,g8,g24,g10,g58,g12,g13,g14,g15,g16]⟩,
  ⟨2056,[g59,g18,g56,g30,g4,g57,g37,g8,g24,g10,g58,g12,g13,g14,g15,g16],[g59,g18,g56,g30,g4,g57,g37,g8,g24,g10,g58,g12,g13,g14,g15,g16]⟩,
  ⟨6144,[g55,g60,g18,g30,g4,g57,g37,g8,g24,g10,g58,g12,g13,g14,g15,g16],[g55,g20,g56,g18,g4,g57,g37,g8,g24,g10,g58,g12,g13,g14,g15,g16]⟩,
  ⟨0,[g55,g20,g56,g30,g4,g57,g37,g8,g24,g10,g58,g12,g13,g14,g15,g17],[g55,g20,g56,g30,g4,g57,g37,g8,g24,g10,g58,g12,g13,g14,g15,g17]⟩,
  ⟨8,[g59,g18,g56,g30,g4,g57,g37,g8,g24,g10,g58,g12,g13,g14,g15,g17],[g59,g18,g56,g30,g4,g57,g37,g8,g24,g10,g58,g12,g13,g14,g15,g17]⟩,
  ⟨4096,[g55,g60,g18,g30,g4,g57,g37,g8,g24,g10,g58,g12,g13,g14,g15,g17],[g55,g60,g18,g30,g4,g57,g37,g8,g24,g10,g58,g12,g13,g14,g15,g17]⟩]
def c432 := inputs 33554432 128 p432 f432
theorem s432 : Supplied p432 f432 c432 :=
  supplied (by decide : 0<33554432) (by decide : 33554432*128=2^32) p432 (by decide +kernel) f432

def p480 : List Nat := [16777216, 24117248, 32505856, 33554432, 45088768, 59768832, 61865984, 63963136, 66060288, 67108864, 70254592, 74448896, 76546048, 80740352, 84934656, 87031808, 89128960]
def f480 : List Family := [
  ⟨2048,[g34,g61,g62,g7,g4,g53,g8,g39,g10,g54,g12,g13,g14,g15,g16],[g18,g61,g62,g7,g4,g53,g8,g39,g10,g54,g12,g13,g14,g15,g17]⟩,
  ⟨4096,[g18,g61,g62,g7,g4,g53,g8,g39,g10,g54,g12,g13,g14,g15,g16],[g18,g61,g62,g7,g4,g53,g8,g39,g10,g54,g12,g13,g14,g15,g16]⟩,
  ⟨2056,[g40,g18,g62,g7,g4,g53,g8,g39,g10,g54,g12,g13,g14,g15,g16],[g40,g18,g62,g7,g4,g53,g8,g39,g10,g54,g12,g13,g14,g15,g16]⟩,
  ⟨2304,[g34,g61,g18,g7,g4,g53,g8,g39,g10,g54,g12,g13,g14,g15,g16],[g34,g61,g18,g7,g4,g53,g8,g39,g10,g54,g12,g13,g14,g15,g16]⟩,
  ⟨0,[g34,g61,g62,g7,g4,g53,g8,g39,g10,g54,g12,g13,g14,g15,g17],[g34,g61,g62,g7,g4,g53,g8,g39,g10,g54,g12,g13,g14,g15,g17]⟩,
  ⟨8,[g40,g18,g62,g7,g4,g53,g8,g39,g10,g54,g12,g13,g14,g15,g17],[g40,g18,g62,g7,g4,g53,g8,g39,g10,g54,g12,g13,g14,g15,g17]⟩,
  ⟨256,[g34,g61,g18,g7,g4,g53,g8,g39,g10,g54,g12,g13,g14,g15,g17],[g34,g61,g18,g7,g4,g53,g8,g39,g10,g54,g12,g13,g14,g15,g17]⟩,
  ⟨6144,[g34,g61,g62,g18,g4,g53,g8,g39,g10,g54,g12,g13,g14,g15,g16],[g34,g61,g62,g18,g4,g53,g8,g39,g10,g54,g12,g13,g14,g15,g16]⟩]
def c480 := inputs 33554432 128 p480 f480
theorem s480 : Supplied p480 f480 c480 :=
  supplied (by decide : 0<33554432) (by decide : 33554432*128=2^32) p480 (by decide +kernel) f480

theorem allSupplied :
  Supplied p624 f624 c624 ∧
  Supplied p768 f768 c768 ∧
  Supplied p696 f696 c696 ∧
  Supplied p396 f396 c396 ∧
  Supplied p456 f456 c456 ∧
  Supplied p504 f504 c504 ∧
  Supplied p468 f468 c468 ∧
  Supplied p420 f420 c420 ∧
  Supplied p432 f432 c432 ∧
  Supplied p480 f480 c480 :=
  ⟨s624, s768, s696, s396, s456, s504, s468, s420, s432, s480⟩

theorem sufficient
    (h624 : Checked p624 c624 0 16384)
    (h768 : Checked p768 c768 0 16384)
    (h696 : Checked p696 c696 0 16384)
    (h396 : Checked p396 c396 0 16384)
    (h456 : Checked p456 c456 0 16384)
    (h504 : Checked p504 c504 0 16384)
    (h468 : Checked p468 c468 0 16384)
    (h420 : Checked p420 c420 0 16384)
    (h432 : Checked p432 c432 0 16384)
    (h480 : Checked p480 c480 0 16384) :
  Flexible f624 ∧
  Flexible f768 ∧
  Flexible f696 ∧
  Flexible f396 ∧
  Flexible f456 ∧
  Flexible f504 ∧
  Flexible f468 ∧
  Flexible f420 ∧
  Flexible f432 ∧
  Flexible f480 :=
  ⟨flex _ _ _ s624 h624,
   flex _ _ _ s768 h768,
   flex _ _ _ s696 h696,
   flex _ _ _ s396 h396,
   flex _ _ _ s456 h456,
   flex _ _ _ s504 h504,
   flex _ _ _ s468 h468,
   flex _ _ _ s420 h420,
   flex _ _ _ s432 h432,
   flex _ _ _ s480 h480⟩

#print axioms allSupplied
#print axioms sufficient
end Input
end OMA.Linear393032
