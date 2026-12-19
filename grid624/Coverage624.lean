import Std

/- OEIS A393032. Standalone numerical coverage at E = 624.
   See consolidated624 for the original grid statement and plain624 for the arithmetic result.
   bjquinn with OpenAI Codex. Distributed under Apache 2.0. -/
namespace OMA.Linear393032


/- The meaning of a sum and the single-block shift rule. -/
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

def Segment (w : Nat) (v xs out : List Nat) (start count : Nat) : Prop :=
  ∀ i, start ≤ i → i < start+count → out.getD i 0 = block w v xs i

theorem empty (w : Nat) (v xs out : List Nat) (i : Nat) : Segment w v xs out i 0 := by
  intro j a b; omega

theorem grow (w : Nat) (v xs out : List Nat) (i k : Nat)
    (one : out.getD i 0 = block w v xs i)
    (more : Segment w v xs out (i+1) k) : Segment w v xs out i (k+1) := by
  intro j a b
  by_cases h : i=j
  · exact h ▸ one
  exact more j (by omega) (by omega)

theorem stage (w u : Nat) (wp : 0<w) (gs : List (List Nat)) (v xs out : List Nat)
    (old : Holds w u gs v) (h : Segment w v xs out 0 u) :
    Holds w u (xs::gs) out := by
  intro b bu i hi
  rw [h b (Nat.zero_le _) (by omega)] at hi
  exact ⟨(seen hi).1,takeSource wp old bu xs (seen hi).2⟩

noncomputable section
structure Entry (n : Nat) where
  val : Nat
  good : val = n
def save (n : Nat) : Entry n := ⟨n,rfl⟩
def keep (n : Nat) := n &&& ((1 <<< 33554432)-1)
theorem advance {v xs out : List Nat} {i k : Nat}
    (one : out.getD i 0 = block 33554432 v xs i)
    (tail : Segment 33554432 v xs out (i+1) k) : Segment 33554432 v xs out i (k+1) :=
  grow _ _ _ _ _ _ one tail

def rA : List Nat := [1]
theorem hA : Holds 33554432 128 [] rA := start _ _ (by decide)
theorem viaOrder {a b : List (List Nat)} (p : a.Perm b) {x : Nat} (h : Reach a x) :
    Reach b x := by
  induction p generalizing x with
  | nil => exact h
  | cons v _ ih =>
    obtain ⟨d,mem,n,r,eq⟩ := h
    exact ⟨d,mem,n,ih r,eq⟩
  | swap a b l =>
    obtain ⟨d,mem,n,⟨e,me,k,r,en⟩,ex⟩ := h
    exact ⟨e,me,d+k,⟨d,mem,k,r,rfl⟩,by omega⟩
  | trans _ _ ab bc => exact bc (ab h)


def pairList (xs ys : List Nat) := xs.flatMap fun x => ys.map fun y => x+y

theorem convert (xs ys : List Nat) (gs : List (List Nat)) (n : Nat) :
    Reach (pairList xs ys::gs) n ↔ Reach (xs::ys::gs) n := by
  constructor
  · rintro ⟨v,h,t,r,eq⟩
    obtain ⟨x,hx,j⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,ev⟩ := List.mem_map.mp j
    exact ⟨x,hx,y+t,⟨y,hy,t,r,rfl⟩,by omega⟩
  · rintro ⟨x,hx,b,⟨y,hy,t,r,e⟩,eq⟩
    exact ⟨x+y,List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,t,r,by omega⟩


/- The common menu contains the odd fourth powers m0, shifts m1 through m13, and m16. The remaining choices m14 and m15 are added at the end. -/
def m0 : List Nat := [0, 5, 39, 150, 410, 915, 1785, 3164, 5220, 8145, 12155, 17490, 24414, 33215, 44205, 57720, 74120, 93789, 117135, 144590, 176610, 213675, 256289, 304980, 360300, 422825, 493155, 571914, 659750, 757335, 865365, 984560, 1115664, 1259445, 1416695, 1588230, 1774890, 1977539, 2197065, 2434380, 2690420, 2966145, 3262539, 3580610, 3921390, 4285935, 4675325, 5090664, 5533080, 6003725, 6503775, 7034430, 7596914, 8192475, 8822385, 9487940, 10190460, 10931289, 11711795, 12533370, 13397430, 14305415, 15258789, 16259040, 17307680, 18406245, 19556295, 20759414, 22017210, 23331315, 24703385, 26135100, 27628164, 29184305, 30805275, 32492850, 34248830, 36075039, 37973325, 39945560, 41993640, 44119485, 46325039, 48612270, 50983170, 53439755, 55984065, 58618164, 61344140, 64164105, 67080195, 70094570, 73209414, 76426935, 79749365, 83178960, 86718000, 90368789, 94133655, 98014950, 102015050, 106136355, 110381289, 114752300, 119251860, 123882465, 128646635, 133546914, 138585870, 143766095, 149090205, 154560840, 160180664, 165952365, 171878655, 177962270, 184205970, 190612539, 197184785, 203925540, 210837660, 217924025, 225187539, 232631130, 240257750, 248070375, 256072005, 264265664, 272654400, 281241285, 290029415, 299021910, 308221914, 317632595, 327257145, 337098780, 347160740, 357446289, 367958715, 378701330, 389677470, 400890495, 412343789, 424040760, 435984840, 448179485, 460628175, 473334414, 486301730, 499533675, 513033825, 526805780, 540853164, 555179625, 569788835, 584684490, 599870310, 615350039, 631127445, 647206320, 663590480, 680283765, 697290039, 714613190, 732257130, 750225795, 768523145, 787153164, 806119860, 825427265, 845079435, 865080450, 885434414, 906145455, 927217725, 948655400, 970462680, 992643789, 1015202975, 1038144510, 1061472690, 1085191835, 1109306289, 1133820420, 1158738620, 1184065305, 1209804915, 1235961914, 1262540790, 1289546055, 1316982245, 1344853920, 1373165664, 1401922085, 1431127815, 1460787510, 1490905850, 1521487539, 1552537305, 1584059900, 1616060100, 1648542705, 1681512539, 1714974450, 1748933310, 1783394015, 1818361485, 1853840664, 1889836520, 1926354045, 1963398255, 2000974190, 2039086914, 2077741515, 2116943105, 2156696820, 2197007820, 2237881289, 2279322435, 2321336490, 2363928710, 2407104375, 2450868789, 2495227280, 2540185200, 2585747925, 2631920855, 2678709414, 2726119050, 2774155235, 2822823465, 2872129260, 2922078164, 2972675745, 3023927595, 3075839330, 3128416590, 3181665039, 3235590365, 3290198280, 3345494520, 3401484845, 3458175039, 3515570910, 3573678290, 3632503035, 3692051025, 3752328164, 3813340380, 3875093625, 3937593875, 4000847130, 4064859414, 4129636775, 4195185285, 4261511040]
def m1 : List Nat := [0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648]
def m2 : List Nat := [0, 1, 4, 16, 64, 256, 1024, 4096, 16384, 65536, 262144, 1048576, 4194304, 16777216, 67108864, 268435456, 1073741824]
def m3 : List Nat := [0, 1, 8, 64, 512, 4096, 32768, 262144, 2097152, 16777216, 134217728, 1073741824]
def m4 : List Nat := [0, 1, 16, 256, 4096, 65536, 1048576, 16777216, 268435456]
def m5 : List Nat := [0, 2, 64, 2048, 65536, 2097152, 67108864, 2147483648]
def m6 : List Nat := [0, 1, 64, 4096, 262144, 16777216, 1073741824]
def m7 : List Nat := [0, 64, 8192, 1048576, 134217728]
def m8 : List Nat := [0, 1, 256, 65536, 16777216]
def m9 : List Nat := [0, 64, 32768, 16777216]
def m10 : List Nat := [0, 64, 65536, 67108864]
def m11 : List Nat := [0, 8, 16384, 33554432]
def m12 : List Nat := [0, 1, 4096, 16777216]
def m13 : List Nat := [0, 1, 8192, 67108864]
def m14 : List Nat := [0, 64, 1048576]
def m15 : List Nat := [0, 64, 2097152]
def m16 : List Nat := [0, 1, 65536]
def m17 : List Nat := [0]

/- Calculate the common part once. Theorems hB through hP certify successive layers. -/
def fB0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 65536) ||| (b >>> 33554431) ||| (b >>> 33488896)
def wB0 : Nat := (show Entry (keep (fB0 1 0)) from by
  dsimp [fB0,id,save,keep]
  exact save _).val
def rB : List Nat := [wB0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tB : Segment 33554432 rA m16 rB 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hB : Holds 33554432 128 [m16] rB := stage _ _ (by decide) _ _ _ _ hA tB
#print axioms hB
def fC0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 256) ||| (a <<< 65536) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554176) ||| (b >>> 33488896) ||| (b >>> 16777216)
def wC0 : Nat := (show Entry (keep (fC0 wB0 0)) from by
  dsimp [fC0,wB0,id,save,keep]
  exact save _).val
def rC : List Nat := [wC0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tC : Segment 33554432 rB m8 rC 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hC : Holds 33554432 128 [m8,m16] rC := stage _ _ (by decide) _ _ _ _ hB tC
#print axioms hC
def fD0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 4096) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33550336) ||| (b >>> 16777216)
def wD0 : Nat := (show Entry (keep (fD0 wC0 0)) from by
  dsimp [fD0,wC0,id,save,keep]
  exact save _).val
def wD1 : Nat := (show Entry (keep (fD0 0 wC0)) from by
  dsimp [fD0,wC0,id,save,keep]
  exact save _).val
def rD : List Nat := [wD0,wD1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tD : Segment 33554432 rC m12 rD 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hD : Holds 33554432 128 [m12,m8,m16] rD := stage _ _ (by decide) _ _ _ _ hC tD
#print axioms hD
def fE0 (a b : Nat) := a ||| (a <<< 64) ||| (a <<< 32768) ||| (a <<< 16777216) ||| (b >>> 33554368) ||| (b >>> 33521664) ||| (b >>> 16777216)
def wE0 : Nat := (show Entry (keep (fE0 wD0 0)) from by
  dsimp [fE0,wD0,id,save,keep]
  exact save _).val
def wE1 : Nat := (show Entry (keep (fE0 wD1 wD0)) from by
  dsimp [fE0,wD1,wD0,id,save,keep]
  exact save _).val
def rE : List Nat := [wE0,wE1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tE : Segment 33554432 rD m9 rE 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hE : Holds 33554432 128 [m9,m12,m8,m16] rE := stage _ _ (by decide) _ _ _ _ hD tE
#print axioms hE
def fF0 (a b : Nat) := a ||| (a <<< 8) ||| (a <<< 16384) ||| (b >>> 33554424) ||| (b >>> 33538048)
def wF0 : Nat := (show Entry (keep (fF0 wE0 0)) from by
  dsimp [fF0,wE0,id,save,keep]
  exact save _).val
def wF1 : Nat := (show Entry (keep (fF0 wE1 wE0 ||| wE0)) from by
  dsimp [fF0,wE1,wE0,id,save,keep]
  exact save _).val
def wF2 : Nat := (show Entry (keep (wE1)) from by
  dsimp [wE1,id,save,keep]
  exact save _).val
def rF : List Nat := [wF0,wF1,wF2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tF : Segment 33554432 rE m11 rF 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hF : Holds 33554432 128 [m11,m9,m12,m8,m16] rF := stage _ _ (by decide) _ _ _ _ hE tF
#print axioms hF
def fG0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 8192) ||| (b >>> 33554431) ||| (b >>> 33546240)
def wG0 : Nat := (show Entry (keep (fG0 wF0 0)) from by
  dsimp [fG0,wF0,id,save,keep]
  exact save _).val
def wG1 : Nat := (show Entry (keep (fG0 wF1 wF0)) from by
  dsimp [fG0,wF1,wF0,id,save,keep]
  exact save _).val
def wG2 : Nat := (show Entry (keep (fG0 wF2 wF1 ||| wF0)) from by
  dsimp [fG0,wF2,wF1,wF0,id,save,keep]
  exact save _).val
def wG3 : Nat := (show Entry (keep (wF1)) from by
  dsimp [wF1,id,save,keep]
  exact save _).val
def wG4 : Nat := (show Entry (keep (wF2)) from by
  dsimp [wF2,id,save,keep]
  exact save _).val
def rG : List Nat := [wG0,wG1,wG2,wG3,wG4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tG : Segment 33554432 rF m13 rG 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hG : Holds 33554432 128 [m13,m11,m9,m12,m8,m16] rG := stage _ _ (by decide) _ _ _ _ hF tG
#print axioms hG
def fH0 (a b : Nat) := a ||| (a <<< 64) ||| (a <<< 65536) ||| (b >>> 33554368) ||| (b >>> 33488896)
def wH0 : Nat := (show Entry (keep (fH0 wG0 0)) from by
  dsimp [fH0,wG0,id,save,keep]
  exact save _).val
def wH1 : Nat := (show Entry (keep (fH0 wG1 wG0)) from by
  dsimp [fH0,wG1,wG0,id,save,keep]
  exact save _).val
def wH2 : Nat := (show Entry (keep (fH0 wG2 wG1 ||| wG0)) from by
  dsimp [fH0,wG2,wG1,wG0,id,save,keep]
  exact save _).val
def wH3 : Nat := (show Entry (keep (fH0 wG3 wG2 ||| wG1)) from by
  dsimp [fH0,wG3,wG2,wG1,id,save,keep]
  exact save _).val
def wH4 : Nat := (show Entry (keep (fH0 wG4 wG3 ||| wG2)) from by
  dsimp [fH0,wG4,wG3,wG2,id,save,keep]
  exact save _).val
def wH5 : Nat := (show Entry (keep (wG3)) from by
  dsimp [wG3,id,save,keep]
  exact save _).val
def wH6 : Nat := (show Entry (keep (wG4)) from by
  dsimp [wG4,id,save,keep]
  exact save _).val
def rH : List Nat := [wH0,wH1,wH2,wH3,wH4,wH5,wH6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tH : Segment 33554432 rG m10 rH 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hH : Holds 33554432 128 [m10,m13,m11,m9,m12,m8,m16] rH := stage _ _ (by decide) _ _ _ _ hG tH
#print axioms hH
def fI0 (a b : Nat) := a ||| (a <<< 64) ||| (a <<< 8192) ||| (a <<< 1048576) ||| (b >>> 33554368) ||| (b >>> 33546240) ||| (b >>> 32505856)
def wI0 : Nat := (show Entry (keep (fI0 wH0 0)) from by
  dsimp [fI0,wH0,id,save,keep]
  exact save _).val
def wI1 : Nat := (show Entry (keep (fI0 wH1 wH0)) from by
  dsimp [fI0,wH1,wH0,id,save,keep]
  exact save _).val
def wI2 : Nat := (show Entry (keep (fI0 wH2 wH1)) from by
  dsimp [fI0,wH2,wH1,id,save,keep]
  exact save _).val
def wI3 : Nat := (show Entry (keep (fI0 wH3 wH2)) from by
  dsimp [fI0,wH3,wH2,id,save,keep]
  exact save _).val
def wI4 : Nat := (show Entry (keep (fI0 wH4 wH3 ||| wH0)) from by
  dsimp [fI0,wH4,wH3,wH0,id,save,keep]
  exact save _).val
def wI5 : Nat := (show Entry (keep (fI0 wH5 wH4 ||| wH1)) from by
  dsimp [fI0,wH5,wH4,wH1,id,save,keep]
  exact save _).val
def wI6 : Nat := (show Entry (keep (fI0 wH6 wH5 ||| wH2)) from by
  dsimp [fI0,wH6,wH5,wH2,id,save,keep]
  exact save _).val
def wI7 : Nat := (show Entry (keep (wH3)) from by
  dsimp [wH3,id,save,keep]
  exact save _).val
def wI8 : Nat := (show Entry (keep (wH4)) from by
  dsimp [wH4,id,save,keep]
  exact save _).val
def wI9 : Nat := (show Entry (keep (wH5)) from by
  dsimp [wH5,id,save,keep]
  exact save _).val
def wI10 : Nat := (show Entry (keep (wH6)) from by
  dsimp [wH6,id,save,keep]
  exact save _).val
def rI : List Nat := [wI0,wI1,wI2,wI3,wI4,wI5,wI6,wI7,wI8,wI9,wI10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tI : Segment 33554432 rH m7 rI 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hI : Holds 33554432 128 [m7,m10,m13,m11,m9,m12,m8,m16] rI := stage _ _ (by decide) _ _ _ _ hH tI
#print axioms hI
def fJ0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 16) ||| (a <<< 256) ||| (a <<< 4096) ||| (a <<< 65536) ||| (a <<< 1048576) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554416) ||| (b >>> 33554176) ||| (b >>> 33550336) ||| (b >>> 33488896) ||| (b >>> 32505856) ||| (b >>> 16777216)
def wJ0 : Nat := (show Entry (keep (fJ0 wI0 0)) from by
  dsimp [fJ0,wI0,id,save,keep]
  exact save _).val
def wJ1 : Nat := (show Entry (keep (fJ0 wI1 wI0)) from by
  dsimp [fJ0,wI1,wI0,id,save,keep]
  exact save _).val
def wJ2 : Nat := (show Entry (keep (fJ0 wI2 wI1)) from by
  dsimp [fJ0,wI2,wI1,id,save,keep]
  exact save _).val
def wJ3 : Nat := (show Entry (keep (fJ0 wI3 wI2)) from by
  dsimp [fJ0,wI3,wI2,id,save,keep]
  exact save _).val
def wJ4 : Nat := (show Entry (keep (fJ0 wI4 wI3)) from by
  dsimp [fJ0,wI4,wI3,id,save,keep]
  exact save _).val
def wJ5 : Nat := (show Entry (keep (fJ0 wI5 wI4)) from by
  dsimp [fJ0,wI5,wI4,id,save,keep]
  exact save _).val
def wJ6 : Nat := (show Entry (keep (fJ0 wI6 wI5)) from by
  dsimp [fJ0,wI6,wI5,id,save,keep]
  exact save _).val
def wJ7 : Nat := (show Entry (keep (fJ0 wI7 wI6)) from by
  dsimp [fJ0,wI7,wI6,id,save,keep]
  exact save _).val
def wJ8 : Nat := (show Entry (keep (fJ0 wI8 wI7 ||| wI0)) from by
  dsimp [fJ0,wI8,wI7,wI0,id,save,keep]
  exact save _).val
def wJ9 : Nat := (show Entry (keep (fJ0 wI9 wI8 ||| wI1)) from by
  dsimp [fJ0,wI9,wI8,wI1,id,save,keep]
  exact save _).val
def wJ10 : Nat := (show Entry (keep (fJ0 wI10 wI9 ||| wI2)) from by
  dsimp [fJ0,wI10,wI9,wI2,id,save,keep]
  exact save _).val
def wJ11 : Nat := (show Entry (keep (fJ0 0 wI10 ||| wI3)) from by
  dsimp [fJ0,wI10,wI3,id,save,keep]
  exact save _).val
def wJ12 : Nat := (show Entry (keep (wI4)) from by
  dsimp [wI4,id,save,keep]
  exact save _).val
def wJ13 : Nat := (show Entry (keep (wI5)) from by
  dsimp [wI5,id,save,keep]
  exact save _).val
def wJ14 : Nat := (show Entry (keep (wI6)) from by
  dsimp [wI6,id,save,keep]
  exact save _).val
def wJ15 : Nat := (show Entry (keep (wI7)) from by
  dsimp [wI7,id,save,keep]
  exact save _).val
def wJ16 : Nat := (show Entry (keep (wI8)) from by
  dsimp [wI8,id,save,keep]
  exact save _).val
def wJ17 : Nat := (show Entry (keep (wI9)) from by
  dsimp [wI9,id,save,keep]
  exact save _).val
def wJ18 : Nat := (show Entry (keep (wI10)) from by
  dsimp [wI10,id,save,keep]
  exact save _).val
def rJ : List Nat := [wJ0,wJ1,wJ2,wJ3,wJ4,wJ5,wJ6,wJ7,wJ8,wJ9,wJ10,wJ11,wJ12,wJ13,wJ14,wJ15,wJ16,wJ17,wJ18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tJ : Segment 33554432 rI m4 rJ 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hJ : Holds 33554432 128 [m4,m7,m10,m13,m11,m9,m12,m8,m16] rJ := stage _ _ (by decide) _ _ _ _ hI tJ
#print axioms hJ
def fK0 (a b : Nat) := a ||| (a <<< 5) ||| (a <<< 39) ||| (a <<< 150) ||| (a <<< 410) ||| (a <<< 915) ||| (a <<< 1785) ||| (a <<< 3164) ||| (a <<< 5220) ||| (a <<< 8145) ||| (a <<< 12155) ||| (a <<< 17490) ||| (a <<< 24414) ||| (a <<< 33215) ||| (a <<< 44205) ||| (a <<< 57720) ||| (a <<< 74120) ||| (a <<< 93789) ||| (a <<< 117135) ||| (a <<< 144590) ||| (a <<< 176610) ||| (a <<< 213675) ||| (a <<< 256289) ||| (a <<< 304980) ||| (a <<< 360300) ||| (a <<< 422825) ||| (a <<< 493155) ||| (a <<< 571914) ||| (a <<< 659750) ||| (a <<< 757335) ||| (a <<< 865365) ||| (a <<< 984560) ||| (a <<< 1115664) ||| (a <<< 1259445) ||| (a <<< 1416695) ||| (a <<< 1588230) ||| (a <<< 1774890) ||| (a <<< 1977539) ||| (a <<< 2197065) ||| (a <<< 2434380) ||| (a <<< 2690420) ||| (a <<< 2966145) ||| (a <<< 3262539) ||| (a <<< 3580610) ||| (a <<< 3921390) ||| (a <<< 4285935) ||| (a <<< 4675325) ||| (a <<< 5090664) ||| (a <<< 5533080) ||| (a <<< 6003725) ||| (a <<< 6503775) ||| (a <<< 7034430) ||| (a <<< 7596914) ||| (a <<< 8192475) ||| (a <<< 8822385) ||| (a <<< 9487940) ||| (a <<< 10190460) ||| (a <<< 10931289) ||| (a <<< 11711795) ||| (a <<< 12533370) ||| (a <<< 13397430) ||| (a <<< 14305415) ||| (a <<< 15258789) ||| (a <<< 16259040) ||| (a <<< 17307680) ||| (a <<< 18406245) ||| (a <<< 19556295) ||| (a <<< 20759414) ||| (a <<< 22017210) ||| (a <<< 23331315) ||| (a <<< 24703385) ||| (a <<< 26135100) ||| (a <<< 27628164) ||| (a <<< 29184305) ||| (a <<< 30805275) ||| (a <<< 32492850) ||| (b >>> 33554427) ||| (b >>> 33554393) ||| (b >>> 33554282) ||| (b >>> 33554022) ||| (b >>> 33553517) ||| (b >>> 33552647) ||| (b >>> 33551268) ||| (b >>> 33549212) ||| (b >>> 33546287) ||| (b >>> 33542277) ||| (b >>> 33536942) ||| (b >>> 33530018) ||| (b >>> 33521217) ||| (b >>> 33510227) ||| (b >>> 33496712) ||| (b >>> 33480312) ||| (b >>> 33460643) ||| (b >>> 33437297) ||| (b >>> 33409842) ||| (b >>> 33377822) ||| (b >>> 33340757) ||| (b >>> 33298143) ||| (b >>> 33249452) ||| (b >>> 33194132) ||| (b >>> 33131607) ||| (b >>> 33061277) ||| (b >>> 32982518) ||| (b >>> 32894682) ||| (b >>> 32797097) ||| (b >>> 32689067) ||| (b >>> 32569872) ||| (b >>> 32438768) ||| (b >>> 32294987) ||| (b >>> 32137737) ||| (b >>> 31966202) ||| (b >>> 31779542) ||| (b >>> 31576893) ||| (b >>> 31357367) ||| (b >>> 31120052) ||| (b >>> 30864012) ||| (b >>> 30588287) ||| (b >>> 30291893) ||| (b >>> 29973822) ||| (b >>> 29633042) ||| (b >>> 29268497) ||| (b >>> 28879107) ||| (b >>> 28463768) ||| (b >>> 28021352) ||| (b >>> 27550707) ||| (b >>> 27050657) ||| (b >>> 26520002) ||| (b >>> 25957518) ||| (b >>> 25361957) ||| (b >>> 24732047) ||| (b >>> 24066492) ||| (b >>> 23363972) ||| (b >>> 22623143) ||| (b >>> 21842637) ||| (b >>> 21021062) ||| (b >>> 20157002) ||| (b >>> 19249017) ||| (b >>> 18295643) ||| (b >>> 17295392) ||| (b >>> 16246752) ||| (b >>> 15148187) ||| (b >>> 13998137) ||| (b >>> 12795018) ||| (b >>> 11537222) ||| (b >>> 10223117) ||| (b >>> 8851047) ||| (b >>> 7419332) ||| (b >>> 5926268) ||| (b >>> 4370127) ||| (b >>> 2749157) ||| (b >>> 1061582)
def fK1 (a b : Nat) := (a <<< 694398) ||| (a <<< 2520607) ||| (a <<< 4418893) ||| (a <<< 6391128) ||| (a <<< 8439208) ||| (a <<< 10565053) ||| (a <<< 12770607) ||| (a <<< 15057838) ||| (a <<< 17428738) ||| (a <<< 19885323) ||| (a <<< 22429633) ||| (a <<< 25063732) ||| (a <<< 27789708) ||| (a <<< 30609673) ||| (a <<< 33525763) ||| (b >>> 32860034) ||| (b >>> 31033825) ||| (b >>> 29135539) ||| (b >>> 27163304) ||| (b >>> 25115224) ||| (b >>> 22989379) ||| (b >>> 20783825) ||| (b >>> 18496594) ||| (b >>> 16125694) ||| (b >>> 13669109) ||| (b >>> 11124799) ||| (b >>> 8490700) ||| (b >>> 5764724) ||| (b >>> 2944759) ||| (b >>> 28669)
def fK2 (a b : Nat) := (a <<< 2985706) ||| (a <<< 6100550) ||| (a <<< 9318071) ||| (a <<< 12640501) ||| (a <<< 16070096) ||| (a <<< 19609136) ||| (a <<< 23259925) ||| (a <<< 27024791) ||| (a <<< 30906086) ||| (b >>> 30568726) ||| (b >>> 27453882) ||| (b >>> 24236361) ||| (b >>> 20913931) ||| (b >>> 17484336) ||| (b >>> 13945296) ||| (b >>> 10294507) ||| (b >>> 6529641) ||| (b >>> 2648346)
def fK3 (a b : Nat) := (a <<< 1351754) ||| (a <<< 5473059) ||| (a <<< 9717993) ||| (a <<< 14089004) ||| (a <<< 18588564) ||| (a <<< 23219169) ||| (a <<< 27983339) ||| (a <<< 32883618) ||| (b >>> 32202678) ||| (b >>> 28081373) ||| (b >>> 23836439) ||| (b >>> 19465428) ||| (b >>> 14965868) ||| (b >>> 10335263) ||| (b >>> 5571093) ||| (b >>> 670814)
def fK4 (a b : Nat) := (a <<< 4368142) ||| (a <<< 9548367) ||| (a <<< 14872477) ||| (a <<< 20343112) ||| (a <<< 25962936) ||| (a <<< 31734637) ||| (b >>> 29186290) ||| (b >>> 24006065) ||| (b >>> 18681955) ||| (b >>> 13211320) ||| (b >>> 7591496) ||| (b >>> 1819795)
def fK5 (a b : Nat) := (a <<< 4106495) ||| (a <<< 10190110) ||| (a <<< 16433810) ||| (a <<< 22840379) ||| (a <<< 29412625) ||| (b >>> 29447937) ||| (b >>> 23364322) ||| (b >>> 17120622) ||| (b >>> 10714053) ||| (b >>> 4141807)
def fK6 (a b : Nat) := (a <<< 2598948) ||| (a <<< 9511068) ||| (a <<< 16597433) ||| (a <<< 23860947) ||| (a <<< 31304538) ||| (b >>> 30955484) ||| (b >>> 24043364) ||| (b >>> 16956999) ||| (b >>> 9693485) ||| (b >>> 2249894)
def fK7 (a b : Nat) := (a <<< 5376726) ||| (a <<< 13189351) ||| (a <<< 21190981) ||| (a <<< 29384640) ||| (b >>> 28177706) ||| (b >>> 20365081) ||| (b >>> 12363451) ||| (b >>> 4169792)
def fK8 (a b : Nat) := (a <<< 4218944) ||| (a <<< 12805829) ||| (a <<< 21593959) ||| (a <<< 30586454) ||| (b >>> 29335488) ||| (b >>> 20748603) ||| (b >>> 11960473) ||| (b >>> 2967978)
def fK9 (a b : Nat) := (a <<< 6232026) ||| (a <<< 15642707) ||| (a <<< 25267257) ||| (b >>> 27322406) ||| (b >>> 17911725) ||| (b >>> 8287175)
def fK10 (a b : Nat) := (a <<< 1554460) ||| (a <<< 11616420) ||| (a <<< 21901969) ||| (a <<< 32414395) ||| (b >>> 31999972) ||| (b >>> 21938012) ||| (b >>> 11652463) ||| (b >>> 1140037)
def fK11 (a b : Nat) := (a <<< 9602578) ||| (a <<< 20578718) ||| (a <<< 31791743) ||| (b >>> 23951854) ||| (b >>> 12975714) ||| (b >>> 1762689)
def fK12 (a b : Nat) := (a <<< 9690605) ||| (a <<< 21387576) ||| (a <<< 33331656) ||| (b >>> 23863827) ||| (b >>> 12166856) ||| (b >>> 222776)
def fK13 (a b : Nat) := (a <<< 11971869) ||| (a <<< 24420559) ||| (b >>> 21582563) ||| (b >>> 9133873)
def fK14 (a b : Nat) := (a <<< 3572366) ||| (a <<< 16539682) ||| (a <<< 29771627) ||| (b >>> 29982066) ||| (b >>> 17014750) ||| (b >>> 3782805)
def fK15 (a b : Nat) := (a <<< 9717345) ||| (a <<< 23489300) ||| (b >>> 23837087) ||| (b >>> 10065132)
def fK16 (a b : Nat) := (a <<< 3982252) ||| (a <<< 18308713) ||| (a <<< 32917923) ||| (b >>> 29572180) ||| (b >>> 15245719) ||| (b >>> 636509)
def fK17 (a b : Nat) := (a <<< 14259146) ||| (a <<< 29444966) ||| (b >>> 19295286) ||| (b >>> 4109466)
def fK18 (a b : Nat) := (a <<< 11370263) ||| (a <<< 27147669) ||| (b >>> 22184169) ||| (b >>> 6406763)
def fK19 (a b : Nat) := (a <<< 9672112) ||| (a <<< 26056272) ||| (b >>> 23882320) ||| (b >>> 7498160)
def fK20 (a b : Nat) := (a <<< 9195125) ||| (a <<< 26201399) ||| (b >>> 24359307) ||| (b >>> 7353033)
def fK21 (a b : Nat) := (a <<< 9970118) ||| (a <<< 27614058) ||| (b >>> 23584314) ||| (b >>> 5940374)
def fK22 (a b : Nat) := (a <<< 12028291) ||| (a <<< 30325641) ||| (b >>> 21526141) ||| (b >>> 3228791)
def fK23 (a b : Nat) := (a <<< 15401228) ||| (b >>> 18153204)
def fK24 (a b : Nat) := (a <<< 813492) ||| (a <<< 20120897) ||| (b >>> 32740940) ||| (b >>> 13433535)
def fK25 (a b : Nat) := (a <<< 6218635) ||| (a <<< 26219650) ||| (b >>> 27335797) ||| (b >>> 7334782)
def fK26 (a b : Nat) := (a <<< 13019182) ||| (b >>> 20535250)
def fK27 (a b : Nat) := (a <<< 175791) ||| (a <<< 21248061) ||| (b >>> 33378641) ||| (b >>> 12306371)
def fK28 (a b : Nat) := (a <<< 9131304) ||| (a <<< 30938584) ||| (b >>> 24423128) ||| (b >>> 2615848)
def fK29 (a b : Nat) := (a <<< 19565261) ||| (b >>> 13989171)
def fK30 (a b : Nat) := (a <<< 8570015) ||| (a <<< 31511550) ||| (b >>> 24984417) ||| (b >>> 2042882)
def fK31 (a b : Nat) := (a <<< 21285298) ||| (b >>> 12269134)
def fK32 (a b : Nat) := (a <<< 11450011) ||| (b >>> 22104421)
def fK33 (a b : Nat) := (a <<< 2010033) ||| (a <<< 26524164) ||| (b >>> 31544399) ||| (b >>> 7030268)
def fK34 (a b : Nat) := (a <<< 17887932) ||| (b >>> 15666500)
def fK35 (a b : Nat) := (a <<< 9660185) ||| (b >>> 23894247)
def fK36 (a b : Nat) := (a <<< 1845363) ||| (a <<< 28002362) ||| (b >>> 31709069) ||| (b >>> 5552070)
def fK37 (a b : Nat) := (a <<< 21026806) ||| (b >>> 12527626)
def fK38 (a b : Nat) := (a <<< 14477639) ||| (b >>> 19076793)
def fK39 (a b : Nat) := (a <<< 8359397) ||| (b >>> 25195035)
def fK40 (a b : Nat) := (a <<< 2676640) ||| (a <<< 30988384) ||| (b >>> 30877792) ||| (b >>> 2566048)
def fK41 (a b : Nat) := (a <<< 26190373) ||| (b >>> 7364059)
def fK42 (a b : Nat) := (a <<< 21841671) ||| (b >>> 11712761)
def fK43 (a b : Nat) := (a <<< 17946934) ||| (b >>> 15607498)
def fK44 (a b : Nat) := (a <<< 14510842) ||| (b >>> 19043590)
def fK45 (a b : Nat) := (a <<< 11538099) ||| (b >>> 22016333)
def fK46 (a b : Nat) := (a <<< 9033433) ||| (b >>> 24520999)
def fK47 (a b : Nat) := (a <<< 7001596) ||| (b >>> 26552836)
def fK48 (a b : Nat) := (a <<< 5447364) ||| (b >>> 28107068)
def fK49 (a b : Nat) := (a <<< 4375537) ||| (b >>> 29178895)
def fK50 (a b : Nat) := (a <<< 3790939) ||| (b >>> 29763493)
def fK51 (a b : Nat) := (a <<< 3698418) ||| (b >>> 29856014)
def fK52 (a b : Nat) := (a <<< 4102846) ||| (b >>> 29451586)
def fK53 (a b : Nat) := (a <<< 5009119) ||| (b >>> 28545313)
def fK54 (a b : Nat) := (a <<< 6422157) ||| (b >>> 27132275)
def fK55 (a b : Nat) := (a <<< 8346904) ||| (b >>> 25207528)
def fK56 (a b : Nat) := (a <<< 10788328) ||| (b >>> 22766104)
def fK57 (a b : Nat) := (a <<< 13751421) ||| (b >>> 19803011)
def fK58 (a b : Nat) := (a <<< 17241199) ||| (b >>> 16313233)
def fK59 (a b : Nat) := (a <<< 21262702) ||| (b >>> 12291730)
def fK60 (a b : Nat) := (a <<< 25820994) ||| (b >>> 7733438)
def fK61 (a b : Nat) := (a <<< 30921163) ||| (b >>> 2633269)
def fK63 (a b : Nat) := (a <<< 3013889) ||| (b >>> 30540543)
def fK64 (a b : Nat) := (a <<< 9213172) ||| (b >>> 24341260)
def fK65 (a b : Nat) := (a <<< 15969740) ||| (b >>> 17584692)
def fK66 (a b : Nat) := (a <<< 23288777) ||| (b >>> 10265655)
def fK67 (a b : Nat) := (a <<< 31175491) ||| (b >>> 2378941)
def fK69 (a b : Nat) := (a <<< 6080682) ||| (b >>> 27473750)
def fK70 (a b : Nat) := (a <<< 15118470) ||| (b >>> 18435962)
def fK71 (a b : Nat) := (a <<< 24739703) ||| (b >>> 8814729)
def fK73 (a b : Nat) := (a <<< 1395253) ||| (b >>> 32159179)
def fK74 (a b : Nat) := (a <<< 12199312) ||| (b >>> 21355120)
def fK75 (a b : Nat) := (a <<< 23602800) ||| (b >>> 9951632)
def fK77 (a b : Nat) := (a <<< 2056661) ||| (b >>> 31497771)
def fK78 (a b : Nat) := (a <<< 14675159) ||| (b >>> 18879273)
def fK79 (a b : Nat) := (a <<< 27909286) ||| (b >>> 5645146)
def fK81 (a b : Nat) := (a <<< 8210058) ||| (b >>> 25344374)
def fK82 (a b : Nat) := (a <<< 22691811) ||| (b >>> 10862621)
def fK84 (a b : Nat) := (a <<< 4251177) ||| (b >>> 29303255)
def fK85 (a b : Nat) := (a <<< 20002540) ||| (b >>> 13551892)
def fK87 (a b : Nat) := (a <<< 2842580) ||| (b >>> 30711852)
def fK88 (a b : Nat) := (a <<< 19885729) ||| (b >>> 13668703)
def fK90 (a b : Nat) := (a <<< 4028715) ||| (b >>> 29525717)
def fK91 (a b : Nat) := (a <<< 22386018) ||| (b >>> 11168414)
def fK93 (a b : Nat) := (a <<< 7854414) ||| (b >>> 25700018)
def fK94 (a b : Nat) := (a <<< 27548431) ||| (b >>> 6006001)
def fK96 (a b : Nat) := (a <<< 14364893) ||| (b >>> 19189539)
def fK98 (a b : Nat) := (a <<< 1863944) ||| (b >>> 31690488)
def fK99 (a b : Nat) := (a <<< 23605752) ||| (b >>> 9948680)
def fK101 (a b : Nat) := (a <<< 12487213) ||| (b >>> 21067219)
def fK103 (a b : Nat) := (a <<< 2068543) ||| (b >>> 31485889)
def fK104 (a b : Nat) := (a <<< 25909982) ||| (b >>> 7644450)
def fK106 (a b : Nat) := (a <<< 16908498) ||| (b >>> 16645934)
def fK108 (a b : Nat) := (a <<< 8624379) ||| (b >>> 24930053)
def fK110 (a b : Nat) := (a <<< 1063505) ||| (b >>> 32490927)
def fK111 (a b : Nat) := (a <<< 27786212) ||| (b >>> 5768220)
def fK113 (a b : Nat) := (a <<< 21689564) ||| (b >>> 11864868)
def fK115 (a b : Nat) := (a <<< 16333945) ||| (b >>> 17220487)
def fK117 (a b : Nat) := (a <<< 11725331) ||| (b >>> 21829101)
def fK119 (a b : Nat) := (a <<< 7869722) ||| (b >>> 25684710)
def fK121 (a b : Nat) := (a <<< 4773142) ||| (b >>> 28781290)
def fK123 (a b : Nat) := (a <<< 2441639) ||| (b >>> 31112793)
def fK125 (a b : Nat) := (a <<< 881285) ||| (b >>> 32673147)
def fK127 (a b : Nat) := (a <<< 98176) ||| (b >>> 33456256)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK0 : Nat := (show Entry (keep (fK0 wJ0 0)) from by
  dsimp [fK0,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK1 : Nat := (show Entry (keep (fK0 wJ1 wJ0 ||| fK1 wJ0 0)) from by
  dsimp [fK0,fK1,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK2 : Nat := (show Entry (keep (fK0 wJ2 wJ1 ||| fK1 wJ1 wJ0 ||| fK2 wJ0 0)) from by
  dsimp [fK0,fK1,fK2,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK3 : Nat := (show Entry (keep (fK0 wJ3 wJ2 ||| fK1 wJ2 wJ1 ||| fK2 wJ1 wJ0 ||| fK3 wJ0 0)) from by
  dsimp [fK0,fK1,fK2,fK3,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK4 : Nat := (show Entry (keep (fK0 wJ4 wJ3 ||| fK1 wJ3 wJ2 ||| fK2 wJ2 wJ1 ||| fK3 wJ1 wJ0 ||| fK4 wJ0 0)) from by
  dsimp [fK0,fK1,fK2,fK3,fK4,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK5 : Nat := (show Entry (keep (fK0 wJ5 wJ4 ||| fK1 wJ4 wJ3 ||| fK2 wJ3 wJ2 ||| fK3 wJ2 wJ1 ||| fK4 wJ1 wJ0 ||| fK5 wJ0 0)) from by
  dsimp [fK0,fK1,fK2,fK3,fK4,fK5,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK6 : Nat := (show Entry (keep (fK0 wJ6 wJ5 ||| fK1 wJ5 wJ4 ||| fK2 wJ4 wJ3 ||| fK3 wJ3 wJ2 ||| fK4 wJ2 wJ1 ||| fK5 wJ1 wJ0 ||| fK6 wJ0 0)) from by
  dsimp [fK0,fK1,fK2,fK3,fK4,fK5,fK6,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK7 : Nat := (show Entry (keep (fK0 wJ7 wJ6 ||| fK1 wJ6 wJ5 ||| fK2 wJ5 wJ4 ||| fK3 wJ4 wJ3 ||| fK4 wJ3 wJ2 ||| fK5 wJ2 wJ1 ||| fK6 wJ1 wJ0 ||| fK7 wJ0 0)) from by
  dsimp [fK0,fK1,fK2,fK3,fK4,fK5,fK6,fK7,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK8 : Nat := (show Entry (keep (fK0 wJ8 wJ7 ||| fK1 wJ7 wJ6 ||| fK2 wJ6 wJ5 ||| fK3 wJ5 wJ4 ||| fK4 wJ4 wJ3 ||| fK5 wJ3 wJ2 ||| fK6 wJ2 wJ1 ||| fK7 wJ1 wJ0 ||| fK8 wJ0 0)) from by
  dsimp [fK0,fK1,fK2,fK3,fK4,fK5,fK6,fK7,fK8,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK9 : Nat := (show Entry (keep (fK0 wJ9 wJ8 ||| fK1 wJ8 wJ7 ||| fK2 wJ7 wJ6 ||| fK3 wJ6 wJ5 ||| fK4 wJ5 wJ4 ||| fK5 wJ4 wJ3 ||| fK6 wJ3 wJ2 ||| fK7 wJ2 wJ1 ||| fK8 wJ1 wJ0 ||| fK9 wJ0 0)) from by
  dsimp [fK0,fK1,fK2,fK3,fK4,fK5,fK6,fK7,fK8,fK9,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK10 : Nat := (show Entry (keep (fK0 wJ10 wJ9 ||| fK1 wJ9 wJ8 ||| fK2 wJ8 wJ7 ||| fK3 wJ7 wJ6 ||| fK4 wJ6 wJ5 ||| fK5 wJ5 wJ4 ||| fK6 wJ4 wJ3 ||| fK7 wJ3 wJ2 ||| fK8 wJ2 wJ1 ||| fK9 wJ1 wJ0 ||| fK10 wJ0 0)) from by
  dsimp [fK0,fK1,fK10,fK2,fK3,fK4,fK5,fK6,fK7,fK8,fK9,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK11 : Nat := (show Entry (keep (fK0 wJ11 wJ10 ||| fK1 wJ10 wJ9 ||| fK2 wJ9 wJ8 ||| fK3 wJ8 wJ7 ||| fK4 wJ7 wJ6 ||| fK5 wJ6 wJ5 ||| fK6 wJ5 wJ4 ||| fK7 wJ4 wJ3 ||| fK8 wJ3 wJ2 ||| fK9 wJ2 wJ1 ||| fK10 wJ1 wJ0 ||| fK11 wJ0 0)) from by
  dsimp [fK0,fK1,fK10,fK11,fK2,fK3,fK4,fK5,fK6,fK7,fK8,fK9,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK12 : Nat := (show Entry (keep (fK0 wJ12 wJ11 ||| fK1 wJ11 wJ10 ||| fK2 wJ10 wJ9 ||| fK3 wJ9 wJ8 ||| fK4 wJ8 wJ7 ||| fK5 wJ7 wJ6 ||| fK6 wJ6 wJ5 ||| fK7 wJ5 wJ4 ||| fK8 wJ4 wJ3 ||| fK9 wJ3 wJ2 ||| fK10 wJ2 wJ1 ||| fK11 wJ1 wJ0 ||| fK12 wJ0 0)) from by
  dsimp [fK0,fK1,fK10,fK11,fK12,fK2,fK3,fK4,fK5,fK6,fK7,fK8,fK9,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK13 : Nat := (show Entry (keep (fK0 wJ13 wJ12 ||| fK1 wJ12 wJ11 ||| fK2 wJ11 wJ10 ||| fK3 wJ10 wJ9 ||| fK4 wJ9 wJ8 ||| fK5 wJ8 wJ7 ||| fK6 wJ7 wJ6 ||| fK7 wJ6 wJ5 ||| fK8 wJ5 wJ4 ||| fK9 wJ4 wJ3 ||| fK10 wJ3 wJ2 ||| fK11 wJ2 wJ1 ||| fK12 wJ1 wJ0 ||| fK13 wJ0 0)) from by
  dsimp [fK0,fK1,fK10,fK11,fK12,fK13,fK2,fK3,fK4,fK5,fK6,fK7,fK8,fK9,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK14 : Nat := (show Entry (keep (fK0 wJ14 wJ13 ||| fK1 wJ13 wJ12 ||| fK2 wJ12 wJ11 ||| fK3 wJ11 wJ10 ||| fK4 wJ10 wJ9 ||| fK5 wJ9 wJ8 ||| fK6 wJ8 wJ7 ||| fK7 wJ7 wJ6 ||| fK8 wJ6 wJ5 ||| fK9 wJ5 wJ4 ||| fK10 wJ4 wJ3 ||| fK11 wJ3 wJ2 ||| fK12 wJ2 wJ1 ||| fK13 wJ1 wJ0 ||| fK14 wJ0 0)) from by
  dsimp [fK0,fK1,fK10,fK11,fK12,fK13,fK14,fK2,fK3,fK4,fK5,fK6,fK7,fK8,fK9,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK15 : Nat := (show Entry (keep (fK0 wJ15 wJ14 ||| fK1 wJ14 wJ13 ||| fK2 wJ13 wJ12 ||| fK3 wJ12 wJ11 ||| fK4 wJ11 wJ10 ||| fK5 wJ10 wJ9 ||| fK6 wJ9 wJ8 ||| fK7 wJ8 wJ7 ||| fK8 wJ7 wJ6 ||| fK9 wJ6 wJ5 ||| fK10 wJ5 wJ4 ||| fK11 wJ4 wJ3 ||| fK12 wJ3 wJ2 ||| fK13 wJ2 wJ1 ||| fK14 wJ1 wJ0 ||| fK15 wJ0 0)) from by
  dsimp [fK0,fK1,fK10,fK11,fK12,fK13,fK14,fK15,fK2,fK3,fK4,fK5,fK6,fK7,fK8,fK9,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK16 : Nat := (show Entry (keep (fK0 wJ16 wJ15 ||| fK1 wJ15 wJ14 ||| fK2 wJ14 wJ13 ||| fK3 wJ13 wJ12 ||| fK4 wJ12 wJ11 ||| fK5 wJ11 wJ10 ||| fK6 wJ10 wJ9 ||| fK7 wJ9 wJ8 ||| fK8 wJ8 wJ7 ||| fK9 wJ7 wJ6 ||| fK10 wJ6 wJ5 ||| fK11 wJ5 wJ4 ||| fK12 wJ4 wJ3 ||| fK13 wJ3 wJ2 ||| fK14 wJ2 wJ1 ||| fK15 wJ1 wJ0 ||| fK16 wJ0 0)) from by
  dsimp [fK0,fK1,fK10,fK11,fK12,fK13,fK14,fK15,fK16,fK2,fK3,fK4,fK5,fK6,fK7,fK8,fK9,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK17 : Nat := (show Entry (keep (fK0 wJ17 wJ16 ||| fK1 wJ16 wJ15 ||| fK2 wJ15 wJ14 ||| fK3 wJ14 wJ13 ||| fK4 wJ13 wJ12 ||| fK5 wJ12 wJ11 ||| fK6 wJ11 wJ10 ||| fK7 wJ10 wJ9 ||| fK8 wJ9 wJ8 ||| fK9 wJ8 wJ7 ||| fK10 wJ7 wJ6 ||| fK11 wJ6 wJ5 ||| fK12 wJ5 wJ4 ||| fK13 wJ4 wJ3 ||| fK14 wJ3 wJ2 ||| fK15 wJ2 wJ1 ||| fK16 wJ1 wJ0 ||| fK17 wJ0 0)) from by
  dsimp [fK0,fK1,fK10,fK11,fK12,fK13,fK14,fK15,fK16,fK17,fK2,fK3,fK4,fK5,fK6,fK7,fK8,fK9,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK18 : Nat := (show Entry (keep (fK0 wJ18 wJ17 ||| fK1 wJ17 wJ16 ||| fK2 wJ16 wJ15 ||| fK3 wJ15 wJ14 ||| fK4 wJ14 wJ13 ||| fK5 wJ13 wJ12 ||| fK6 wJ12 wJ11 ||| fK7 wJ11 wJ10 ||| fK8 wJ10 wJ9 ||| fK9 wJ9 wJ8 ||| fK10 wJ8 wJ7 ||| fK11 wJ7 wJ6 ||| fK12 wJ6 wJ5 ||| fK13 wJ5 wJ4 ||| fK14 wJ4 wJ3 ||| fK15 wJ3 wJ2 ||| fK16 wJ2 wJ1 ||| fK17 wJ1 wJ0 ||| fK18 wJ0 0)) from by
  dsimp [fK0,fK1,fK10,fK11,fK12,fK13,fK14,fK15,fK16,fK17,fK18,fK2,fK3,fK4,fK5,fK6,fK7,fK8,fK9,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK19 : Nat := (show Entry (keep (fK0 0 wJ18 ||| fK1 wJ18 wJ17 ||| fK2 wJ17 wJ16 ||| fK3 wJ16 wJ15 ||| fK4 wJ15 wJ14 ||| fK5 wJ14 wJ13 ||| fK6 wJ13 wJ12 ||| fK7 wJ12 wJ11 ||| fK8 wJ11 wJ10 ||| fK9 wJ10 wJ9 ||| fK10 wJ9 wJ8 ||| fK11 wJ8 wJ7 ||| fK12 wJ7 wJ6 ||| fK13 wJ6 wJ5 ||| fK14 wJ5 wJ4 ||| fK15 wJ4 wJ3 ||| fK16 wJ3 wJ2 ||| fK17 wJ2 wJ1 ||| fK18 wJ1 wJ0 ||| fK19 wJ0 0)) from by
  dsimp [fK0,fK1,fK10,fK11,fK12,fK13,fK14,fK15,fK16,fK17,fK18,fK19,fK2,fK3,fK4,fK5,fK6,fK7,fK8,fK9,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK20 : Nat := (show Entry (keep (fK1 0 wJ18 ||| fK2 wJ18 wJ17 ||| fK3 wJ17 wJ16 ||| fK4 wJ16 wJ15 ||| fK5 wJ15 wJ14 ||| fK6 wJ14 wJ13 ||| fK7 wJ13 wJ12 ||| fK8 wJ12 wJ11 ||| fK9 wJ11 wJ10 ||| fK10 wJ10 wJ9 ||| fK11 wJ9 wJ8 ||| fK12 wJ8 wJ7 ||| fK13 wJ7 wJ6 ||| fK14 wJ6 wJ5 ||| fK15 wJ5 wJ4 ||| fK16 wJ4 wJ3 ||| fK17 wJ3 wJ2 ||| fK18 wJ2 wJ1 ||| fK19 wJ1 wJ0 ||| fK20 wJ0 0)) from by
  dsimp [fK1,fK10,fK11,fK12,fK13,fK14,fK15,fK16,fK17,fK18,fK19,fK2,fK20,fK3,fK4,fK5,fK6,fK7,fK8,fK9,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK21 : Nat := (show Entry (keep (fK2 0 wJ18 ||| fK3 wJ18 wJ17 ||| fK4 wJ17 wJ16 ||| fK5 wJ16 wJ15 ||| fK6 wJ15 wJ14 ||| fK7 wJ14 wJ13 ||| fK8 wJ13 wJ12 ||| fK9 wJ12 wJ11 ||| fK10 wJ11 wJ10 ||| fK11 wJ10 wJ9 ||| fK12 wJ9 wJ8 ||| fK13 wJ8 wJ7 ||| fK14 wJ7 wJ6 ||| fK15 wJ6 wJ5 ||| fK16 wJ5 wJ4 ||| fK17 wJ4 wJ3 ||| fK18 wJ3 wJ2 ||| fK19 wJ2 wJ1 ||| fK20 wJ1 wJ0 ||| fK21 wJ0 0)) from by
  dsimp [fK10,fK11,fK12,fK13,fK14,fK15,fK16,fK17,fK18,fK19,fK2,fK20,fK21,fK3,fK4,fK5,fK6,fK7,fK8,fK9,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK22 : Nat := (show Entry (keep (fK3 0 wJ18 ||| fK4 wJ18 wJ17 ||| fK5 wJ17 wJ16 ||| fK6 wJ16 wJ15 ||| fK7 wJ15 wJ14 ||| fK8 wJ14 wJ13 ||| fK9 wJ13 wJ12 ||| fK10 wJ12 wJ11 ||| fK11 wJ11 wJ10 ||| fK12 wJ10 wJ9 ||| fK13 wJ9 wJ8 ||| fK14 wJ8 wJ7 ||| fK15 wJ7 wJ6 ||| fK16 wJ6 wJ5 ||| fK17 wJ5 wJ4 ||| fK18 wJ4 wJ3 ||| fK19 wJ3 wJ2 ||| fK20 wJ2 wJ1 ||| fK21 wJ1 wJ0 ||| fK22 wJ0 0)) from by
  dsimp [fK10,fK11,fK12,fK13,fK14,fK15,fK16,fK17,fK18,fK19,fK20,fK21,fK22,fK3,fK4,fK5,fK6,fK7,fK8,fK9,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK23 : Nat := (show Entry (keep (fK4 0 wJ18 ||| fK5 wJ18 wJ17 ||| fK6 wJ17 wJ16 ||| fK7 wJ16 wJ15 ||| fK8 wJ15 wJ14 ||| fK9 wJ14 wJ13 ||| fK10 wJ13 wJ12 ||| fK11 wJ12 wJ11 ||| fK12 wJ11 wJ10 ||| fK13 wJ10 wJ9 ||| fK14 wJ9 wJ8 ||| fK15 wJ8 wJ7 ||| fK16 wJ7 wJ6 ||| fK17 wJ6 wJ5 ||| fK18 wJ5 wJ4 ||| fK19 wJ4 wJ3 ||| fK20 wJ3 wJ2 ||| fK21 wJ2 wJ1 ||| fK22 wJ1 wJ0 ||| fK23 wJ0 0)) from by
  dsimp [fK10,fK11,fK12,fK13,fK14,fK15,fK16,fK17,fK18,fK19,fK20,fK21,fK22,fK23,fK4,fK5,fK6,fK7,fK8,fK9,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK24 : Nat := (show Entry (keep (fK5 0 wJ18 ||| fK6 wJ18 wJ17 ||| fK7 wJ17 wJ16 ||| fK8 wJ16 wJ15 ||| fK9 wJ15 wJ14 ||| fK10 wJ14 wJ13 ||| fK11 wJ13 wJ12 ||| fK12 wJ12 wJ11 ||| fK13 wJ11 wJ10 ||| fK14 wJ10 wJ9 ||| fK15 wJ9 wJ8 ||| fK16 wJ8 wJ7 ||| fK17 wJ7 wJ6 ||| fK18 wJ6 wJ5 ||| fK19 wJ5 wJ4 ||| fK20 wJ4 wJ3 ||| fK21 wJ3 wJ2 ||| fK22 wJ2 wJ1 ||| fK23 wJ1 wJ0 ||| fK24 wJ0 0)) from by
  dsimp [fK10,fK11,fK12,fK13,fK14,fK15,fK16,fK17,fK18,fK19,fK20,fK21,fK22,fK23,fK24,fK5,fK6,fK7,fK8,fK9,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK25 : Nat := (show Entry (keep (fK6 0 wJ18 ||| fK7 wJ18 wJ17 ||| fK8 wJ17 wJ16 ||| fK9 wJ16 wJ15 ||| fK10 wJ15 wJ14 ||| fK11 wJ14 wJ13 ||| fK12 wJ13 wJ12 ||| fK13 wJ12 wJ11 ||| fK14 wJ11 wJ10 ||| fK15 wJ10 wJ9 ||| fK16 wJ9 wJ8 ||| fK17 wJ8 wJ7 ||| fK18 wJ7 wJ6 ||| fK19 wJ6 wJ5 ||| fK20 wJ5 wJ4 ||| fK21 wJ4 wJ3 ||| fK22 wJ3 wJ2 ||| fK23 wJ2 wJ1 ||| fK24 wJ1 wJ0 ||| fK25 wJ0 0)) from by
  dsimp [fK10,fK11,fK12,fK13,fK14,fK15,fK16,fK17,fK18,fK19,fK20,fK21,fK22,fK23,fK24,fK25,fK6,fK7,fK8,fK9,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK26 : Nat := (show Entry (keep (fK7 0 wJ18 ||| fK8 wJ18 wJ17 ||| fK9 wJ17 wJ16 ||| fK10 wJ16 wJ15 ||| fK11 wJ15 wJ14 ||| fK12 wJ14 wJ13 ||| fK13 wJ13 wJ12 ||| fK14 wJ12 wJ11 ||| fK15 wJ11 wJ10 ||| fK16 wJ10 wJ9 ||| fK17 wJ9 wJ8 ||| fK18 wJ8 wJ7 ||| fK19 wJ7 wJ6 ||| fK20 wJ6 wJ5 ||| fK21 wJ5 wJ4 ||| fK22 wJ4 wJ3 ||| fK23 wJ3 wJ2 ||| fK24 wJ2 wJ1 ||| fK25 wJ1 wJ0 ||| fK26 wJ0 0)) from by
  dsimp [fK10,fK11,fK12,fK13,fK14,fK15,fK16,fK17,fK18,fK19,fK20,fK21,fK22,fK23,fK24,fK25,fK26,fK7,fK8,fK9,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK27 : Nat := (show Entry (keep (fK8 0 wJ18 ||| fK9 wJ18 wJ17 ||| fK10 wJ17 wJ16 ||| fK11 wJ16 wJ15 ||| fK12 wJ15 wJ14 ||| fK13 wJ14 wJ13 ||| fK14 wJ13 wJ12 ||| fK15 wJ12 wJ11 ||| fK16 wJ11 wJ10 ||| fK17 wJ10 wJ9 ||| fK18 wJ9 wJ8 ||| fK19 wJ8 wJ7 ||| fK20 wJ7 wJ6 ||| fK21 wJ6 wJ5 ||| fK22 wJ5 wJ4 ||| fK23 wJ4 wJ3 ||| fK24 wJ3 wJ2 ||| fK25 wJ2 wJ1 ||| fK26 wJ1 wJ0 ||| fK27 wJ0 0)) from by
  dsimp [fK10,fK11,fK12,fK13,fK14,fK15,fK16,fK17,fK18,fK19,fK20,fK21,fK22,fK23,fK24,fK25,fK26,fK27,fK8,fK9,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK28 : Nat := (show Entry (keep (fK9 0 wJ18 ||| fK10 wJ18 wJ17 ||| fK11 wJ17 wJ16 ||| fK12 wJ16 wJ15 ||| fK13 wJ15 wJ14 ||| fK14 wJ14 wJ13 ||| fK15 wJ13 wJ12 ||| fK16 wJ12 wJ11 ||| fK17 wJ11 wJ10 ||| fK18 wJ10 wJ9 ||| fK19 wJ9 wJ8 ||| fK20 wJ8 wJ7 ||| fK21 wJ7 wJ6 ||| fK22 wJ6 wJ5 ||| fK23 wJ5 wJ4 ||| fK24 wJ4 wJ3 ||| fK25 wJ3 wJ2 ||| fK26 wJ2 wJ1 ||| fK27 wJ1 wJ0 ||| fK28 wJ0 0)) from by
  dsimp [fK10,fK11,fK12,fK13,fK14,fK15,fK16,fK17,fK18,fK19,fK20,fK21,fK22,fK23,fK24,fK25,fK26,fK27,fK28,fK9,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK29 : Nat := (show Entry (keep (fK10 0 wJ18 ||| fK11 wJ18 wJ17 ||| fK12 wJ17 wJ16 ||| fK13 wJ16 wJ15 ||| fK14 wJ15 wJ14 ||| fK15 wJ14 wJ13 ||| fK16 wJ13 wJ12 ||| fK17 wJ12 wJ11 ||| fK18 wJ11 wJ10 ||| fK19 wJ10 wJ9 ||| fK20 wJ9 wJ8 ||| fK21 wJ8 wJ7 ||| fK22 wJ7 wJ6 ||| fK23 wJ6 wJ5 ||| fK24 wJ5 wJ4 ||| fK25 wJ4 wJ3 ||| fK26 wJ3 wJ2 ||| fK27 wJ2 wJ1 ||| fK28 wJ1 wJ0 ||| fK29 wJ0 0)) from by
  dsimp [fK10,fK11,fK12,fK13,fK14,fK15,fK16,fK17,fK18,fK19,fK20,fK21,fK22,fK23,fK24,fK25,fK26,fK27,fK28,fK29,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK30 : Nat := (show Entry (keep (fK11 0 wJ18 ||| fK12 wJ18 wJ17 ||| fK13 wJ17 wJ16 ||| fK14 wJ16 wJ15 ||| fK15 wJ15 wJ14 ||| fK16 wJ14 wJ13 ||| fK17 wJ13 wJ12 ||| fK18 wJ12 wJ11 ||| fK19 wJ11 wJ10 ||| fK20 wJ10 wJ9 ||| fK21 wJ9 wJ8 ||| fK22 wJ8 wJ7 ||| fK23 wJ7 wJ6 ||| fK24 wJ6 wJ5 ||| fK25 wJ5 wJ4 ||| fK26 wJ4 wJ3 ||| fK27 wJ3 wJ2 ||| fK28 wJ2 wJ1 ||| fK29 wJ1 wJ0 ||| fK30 wJ0 0)) from by
  dsimp [fK11,fK12,fK13,fK14,fK15,fK16,fK17,fK18,fK19,fK20,fK21,fK22,fK23,fK24,fK25,fK26,fK27,fK28,fK29,fK30,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK31 : Nat := (show Entry (keep (fK12 0 wJ18 ||| fK13 wJ18 wJ17 ||| fK14 wJ17 wJ16 ||| fK15 wJ16 wJ15 ||| fK16 wJ15 wJ14 ||| fK17 wJ14 wJ13 ||| fK18 wJ13 wJ12 ||| fK19 wJ12 wJ11 ||| fK20 wJ11 wJ10 ||| fK21 wJ10 wJ9 ||| fK22 wJ9 wJ8 ||| fK23 wJ8 wJ7 ||| fK24 wJ7 wJ6 ||| fK25 wJ6 wJ5 ||| fK26 wJ5 wJ4 ||| fK27 wJ4 wJ3 ||| fK28 wJ3 wJ2 ||| fK29 wJ2 wJ1 ||| fK30 wJ1 wJ0 ||| fK31 wJ0 0)) from by
  dsimp [fK12,fK13,fK14,fK15,fK16,fK17,fK18,fK19,fK20,fK21,fK22,fK23,fK24,fK25,fK26,fK27,fK28,fK29,fK30,fK31,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK32 : Nat := (show Entry (keep (fK13 0 wJ18 ||| fK14 wJ18 wJ17 ||| fK15 wJ17 wJ16 ||| fK16 wJ16 wJ15 ||| fK17 wJ15 wJ14 ||| fK18 wJ14 wJ13 ||| fK19 wJ13 wJ12 ||| fK20 wJ12 wJ11 ||| fK21 wJ11 wJ10 ||| fK22 wJ10 wJ9 ||| fK23 wJ9 wJ8 ||| fK24 wJ8 wJ7 ||| fK25 wJ7 wJ6 ||| fK26 wJ6 wJ5 ||| fK27 wJ5 wJ4 ||| fK28 wJ4 wJ3 ||| fK29 wJ3 wJ2 ||| fK30 wJ2 wJ1 ||| fK31 wJ1 wJ0 ||| fK32 wJ0 0)) from by
  dsimp [fK13,fK14,fK15,fK16,fK17,fK18,fK19,fK20,fK21,fK22,fK23,fK24,fK25,fK26,fK27,fK28,fK29,fK30,fK31,fK32,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK33 : Nat := (show Entry (keep (fK14 0 wJ18 ||| fK15 wJ18 wJ17 ||| fK16 wJ17 wJ16 ||| fK17 wJ16 wJ15 ||| fK18 wJ15 wJ14 ||| fK19 wJ14 wJ13 ||| fK20 wJ13 wJ12 ||| fK21 wJ12 wJ11 ||| fK22 wJ11 wJ10 ||| fK23 wJ10 wJ9 ||| fK24 wJ9 wJ8 ||| fK25 wJ8 wJ7 ||| fK26 wJ7 wJ6 ||| fK27 wJ6 wJ5 ||| fK28 wJ5 wJ4 ||| fK29 wJ4 wJ3 ||| fK30 wJ3 wJ2 ||| fK31 wJ2 wJ1 ||| fK32 wJ1 wJ0 ||| fK33 wJ0 0)) from by
  dsimp [fK14,fK15,fK16,fK17,fK18,fK19,fK20,fK21,fK22,fK23,fK24,fK25,fK26,fK27,fK28,fK29,fK30,fK31,fK32,fK33,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK34 : Nat := (show Entry (keep (fK15 0 wJ18 ||| fK16 wJ18 wJ17 ||| fK17 wJ17 wJ16 ||| fK18 wJ16 wJ15 ||| fK19 wJ15 wJ14 ||| fK20 wJ14 wJ13 ||| fK21 wJ13 wJ12 ||| fK22 wJ12 wJ11 ||| fK23 wJ11 wJ10 ||| fK24 wJ10 wJ9 ||| fK25 wJ9 wJ8 ||| fK26 wJ8 wJ7 ||| fK27 wJ7 wJ6 ||| fK28 wJ6 wJ5 ||| fK29 wJ5 wJ4 ||| fK30 wJ4 wJ3 ||| fK31 wJ3 wJ2 ||| fK32 wJ2 wJ1 ||| fK33 wJ1 wJ0 ||| fK34 wJ0 0)) from by
  dsimp [fK15,fK16,fK17,fK18,fK19,fK20,fK21,fK22,fK23,fK24,fK25,fK26,fK27,fK28,fK29,fK30,fK31,fK32,fK33,fK34,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK35 : Nat := (show Entry (keep (fK16 0 wJ18 ||| fK17 wJ18 wJ17 ||| fK18 wJ17 wJ16 ||| fK19 wJ16 wJ15 ||| fK20 wJ15 wJ14 ||| fK21 wJ14 wJ13 ||| fK22 wJ13 wJ12 ||| fK23 wJ12 wJ11 ||| fK24 wJ11 wJ10 ||| fK25 wJ10 wJ9 ||| fK26 wJ9 wJ8 ||| fK27 wJ8 wJ7 ||| fK28 wJ7 wJ6 ||| fK29 wJ6 wJ5 ||| fK30 wJ5 wJ4 ||| fK31 wJ4 wJ3 ||| fK32 wJ3 wJ2 ||| fK33 wJ2 wJ1 ||| fK34 wJ1 wJ0 ||| fK35 wJ0 0)) from by
  dsimp [fK16,fK17,fK18,fK19,fK20,fK21,fK22,fK23,fK24,fK25,fK26,fK27,fK28,fK29,fK30,fK31,fK32,fK33,fK34,fK35,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK36 : Nat := (show Entry (keep (fK17 0 wJ18 ||| fK18 wJ18 wJ17 ||| fK19 wJ17 wJ16 ||| fK20 wJ16 wJ15 ||| fK21 wJ15 wJ14 ||| fK22 wJ14 wJ13 ||| fK23 wJ13 wJ12 ||| fK24 wJ12 wJ11 ||| fK25 wJ11 wJ10 ||| fK26 wJ10 wJ9 ||| fK27 wJ9 wJ8 ||| fK28 wJ8 wJ7 ||| fK29 wJ7 wJ6 ||| fK30 wJ6 wJ5 ||| fK31 wJ5 wJ4 ||| fK32 wJ4 wJ3 ||| fK33 wJ3 wJ2 ||| fK34 wJ2 wJ1 ||| fK35 wJ1 wJ0 ||| fK36 wJ0 0)) from by
  dsimp [fK17,fK18,fK19,fK20,fK21,fK22,fK23,fK24,fK25,fK26,fK27,fK28,fK29,fK30,fK31,fK32,fK33,fK34,fK35,fK36,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK37 : Nat := (show Entry (keep (fK18 0 wJ18 ||| fK19 wJ18 wJ17 ||| fK20 wJ17 wJ16 ||| fK21 wJ16 wJ15 ||| fK22 wJ15 wJ14 ||| fK23 wJ14 wJ13 ||| fK24 wJ13 wJ12 ||| fK25 wJ12 wJ11 ||| fK26 wJ11 wJ10 ||| fK27 wJ10 wJ9 ||| fK28 wJ9 wJ8 ||| fK29 wJ8 wJ7 ||| fK30 wJ7 wJ6 ||| fK31 wJ6 wJ5 ||| fK32 wJ5 wJ4 ||| fK33 wJ4 wJ3 ||| fK34 wJ3 wJ2 ||| fK35 wJ2 wJ1 ||| fK36 wJ1 wJ0 ||| fK37 wJ0 0)) from by
  dsimp [fK18,fK19,fK20,fK21,fK22,fK23,fK24,fK25,fK26,fK27,fK28,fK29,fK30,fK31,fK32,fK33,fK34,fK35,fK36,fK37,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK38 : Nat := (show Entry (keep (fK19 0 wJ18 ||| fK20 wJ18 wJ17 ||| fK21 wJ17 wJ16 ||| fK22 wJ16 wJ15 ||| fK23 wJ15 wJ14 ||| fK24 wJ14 wJ13 ||| fK25 wJ13 wJ12 ||| fK26 wJ12 wJ11 ||| fK27 wJ11 wJ10 ||| fK28 wJ10 wJ9 ||| fK29 wJ9 wJ8 ||| fK30 wJ8 wJ7 ||| fK31 wJ7 wJ6 ||| fK32 wJ6 wJ5 ||| fK33 wJ5 wJ4 ||| fK34 wJ4 wJ3 ||| fK35 wJ3 wJ2 ||| fK36 wJ2 wJ1 ||| fK37 wJ1 wJ0 ||| fK38 wJ0 0)) from by
  dsimp [fK19,fK20,fK21,fK22,fK23,fK24,fK25,fK26,fK27,fK28,fK29,fK30,fK31,fK32,fK33,fK34,fK35,fK36,fK37,fK38,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK39 : Nat := (show Entry (keep (fK20 0 wJ18 ||| fK21 wJ18 wJ17 ||| fK22 wJ17 wJ16 ||| fK23 wJ16 wJ15 ||| fK24 wJ15 wJ14 ||| fK25 wJ14 wJ13 ||| fK26 wJ13 wJ12 ||| fK27 wJ12 wJ11 ||| fK28 wJ11 wJ10 ||| fK29 wJ10 wJ9 ||| fK30 wJ9 wJ8 ||| fK31 wJ8 wJ7 ||| fK32 wJ7 wJ6 ||| fK33 wJ6 wJ5 ||| fK34 wJ5 wJ4 ||| fK35 wJ4 wJ3 ||| fK36 wJ3 wJ2 ||| fK37 wJ2 wJ1 ||| fK38 wJ1 wJ0 ||| fK39 wJ0 0)) from by
  dsimp [fK20,fK21,fK22,fK23,fK24,fK25,fK26,fK27,fK28,fK29,fK30,fK31,fK32,fK33,fK34,fK35,fK36,fK37,fK38,fK39,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK40 : Nat := (show Entry (keep (fK21 0 wJ18 ||| fK22 wJ18 wJ17 ||| fK23 wJ17 wJ16 ||| fK24 wJ16 wJ15 ||| fK25 wJ15 wJ14 ||| fK26 wJ14 wJ13 ||| fK27 wJ13 wJ12 ||| fK28 wJ12 wJ11 ||| fK29 wJ11 wJ10 ||| fK30 wJ10 wJ9 ||| fK31 wJ9 wJ8 ||| fK32 wJ8 wJ7 ||| fK33 wJ7 wJ6 ||| fK34 wJ6 wJ5 ||| fK35 wJ5 wJ4 ||| fK36 wJ4 wJ3 ||| fK37 wJ3 wJ2 ||| fK38 wJ2 wJ1 ||| fK39 wJ1 wJ0 ||| fK40 wJ0 0)) from by
  dsimp [fK21,fK22,fK23,fK24,fK25,fK26,fK27,fK28,fK29,fK30,fK31,fK32,fK33,fK34,fK35,fK36,fK37,fK38,fK39,fK40,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK41 : Nat := (show Entry (keep (fK22 0 wJ18 ||| fK23 wJ18 wJ17 ||| fK24 wJ17 wJ16 ||| fK25 wJ16 wJ15 ||| fK26 wJ15 wJ14 ||| fK27 wJ14 wJ13 ||| fK28 wJ13 wJ12 ||| fK29 wJ12 wJ11 ||| fK30 wJ11 wJ10 ||| fK31 wJ10 wJ9 ||| fK32 wJ9 wJ8 ||| fK33 wJ8 wJ7 ||| fK34 wJ7 wJ6 ||| fK35 wJ6 wJ5 ||| fK36 wJ5 wJ4 ||| fK37 wJ4 wJ3 ||| fK38 wJ3 wJ2 ||| fK39 wJ2 wJ1 ||| fK40 wJ1 wJ0 ||| fK41 wJ0 0)) from by
  dsimp [fK22,fK23,fK24,fK25,fK26,fK27,fK28,fK29,fK30,fK31,fK32,fK33,fK34,fK35,fK36,fK37,fK38,fK39,fK40,fK41,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK42 : Nat := (show Entry (keep (fK24 wJ18 wJ17 ||| fK25 wJ17 wJ16 ||| fK26 wJ16 wJ15 ||| fK27 wJ15 wJ14 ||| fK28 wJ14 wJ13 ||| fK29 wJ13 wJ12 ||| fK30 wJ12 wJ11 ||| fK31 wJ11 wJ10 ||| fK32 wJ10 wJ9 ||| fK33 wJ9 wJ8 ||| fK34 wJ8 wJ7 ||| fK35 wJ7 wJ6 ||| fK36 wJ6 wJ5 ||| fK37 wJ5 wJ4 ||| fK38 wJ4 wJ3 ||| fK39 wJ3 wJ2 ||| fK40 wJ2 wJ1 ||| fK41 wJ1 wJ0 ||| fK42 wJ0 0)) from by
  dsimp [fK24,fK25,fK26,fK27,fK28,fK29,fK30,fK31,fK32,fK33,fK34,fK35,fK36,fK37,fK38,fK39,fK40,fK41,fK42,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK43 : Nat := (show Entry (keep (fK24 0 wJ18 ||| fK25 wJ18 wJ17 ||| fK26 wJ17 wJ16 ||| fK27 wJ16 wJ15 ||| fK28 wJ15 wJ14 ||| fK29 wJ14 wJ13 ||| fK30 wJ13 wJ12 ||| fK31 wJ12 wJ11 ||| fK32 wJ11 wJ10 ||| fK33 wJ10 wJ9 ||| fK34 wJ9 wJ8 ||| fK35 wJ8 wJ7 ||| fK36 wJ7 wJ6 ||| fK37 wJ6 wJ5 ||| fK38 wJ5 wJ4 ||| fK39 wJ4 wJ3 ||| fK40 wJ3 wJ2 ||| fK41 wJ2 wJ1 ||| fK42 wJ1 wJ0 ||| fK43 wJ0 0)) from by
  dsimp [fK24,fK25,fK26,fK27,fK28,fK29,fK30,fK31,fK32,fK33,fK34,fK35,fK36,fK37,fK38,fK39,fK40,fK41,fK42,fK43,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK44 : Nat := (show Entry (keep (fK25 0 wJ18 ||| fK26 wJ18 wJ17 ||| fK27 wJ17 wJ16 ||| fK28 wJ16 wJ15 ||| fK29 wJ15 wJ14 ||| fK30 wJ14 wJ13 ||| fK31 wJ13 wJ12 ||| fK32 wJ12 wJ11 ||| fK33 wJ11 wJ10 ||| fK34 wJ10 wJ9 ||| fK35 wJ9 wJ8 ||| fK36 wJ8 wJ7 ||| fK37 wJ7 wJ6 ||| fK38 wJ6 wJ5 ||| fK39 wJ5 wJ4 ||| fK40 wJ4 wJ3 ||| fK41 wJ3 wJ2 ||| fK42 wJ2 wJ1 ||| fK43 wJ1 wJ0 ||| fK44 wJ0 0)) from by
  dsimp [fK25,fK26,fK27,fK28,fK29,fK30,fK31,fK32,fK33,fK34,fK35,fK36,fK37,fK38,fK39,fK40,fK41,fK42,fK43,fK44,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK45 : Nat := (show Entry (keep (fK27 wJ18 wJ17 ||| fK28 wJ17 wJ16 ||| fK29 wJ16 wJ15 ||| fK30 wJ15 wJ14 ||| fK31 wJ14 wJ13 ||| fK32 wJ13 wJ12 ||| fK33 wJ12 wJ11 ||| fK34 wJ11 wJ10 ||| fK35 wJ10 wJ9 ||| fK36 wJ9 wJ8 ||| fK37 wJ8 wJ7 ||| fK38 wJ7 wJ6 ||| fK39 wJ6 wJ5 ||| fK40 wJ5 wJ4 ||| fK41 wJ4 wJ3 ||| fK42 wJ3 wJ2 ||| fK43 wJ2 wJ1 ||| fK44 wJ1 wJ0 ||| fK45 wJ0 0)) from by
  dsimp [fK27,fK28,fK29,fK30,fK31,fK32,fK33,fK34,fK35,fK36,fK37,fK38,fK39,fK40,fK41,fK42,fK43,fK44,fK45,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK46 : Nat := (show Entry (keep (fK27 0 wJ18 ||| fK28 wJ18 wJ17 ||| fK29 wJ17 wJ16 ||| fK30 wJ16 wJ15 ||| fK31 wJ15 wJ14 ||| fK32 wJ14 wJ13 ||| fK33 wJ13 wJ12 ||| fK34 wJ12 wJ11 ||| fK35 wJ11 wJ10 ||| fK36 wJ10 wJ9 ||| fK37 wJ9 wJ8 ||| fK38 wJ8 wJ7 ||| fK39 wJ7 wJ6 ||| fK40 wJ6 wJ5 ||| fK41 wJ5 wJ4 ||| fK42 wJ4 wJ3 ||| fK43 wJ3 wJ2 ||| fK44 wJ2 wJ1 ||| fK45 wJ1 wJ0 ||| fK46 wJ0 0)) from by
  dsimp [fK27,fK28,fK29,fK30,fK31,fK32,fK33,fK34,fK35,fK36,fK37,fK38,fK39,fK40,fK41,fK42,fK43,fK44,fK45,fK46,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK47 : Nat := (show Entry (keep (fK28 0 wJ18 ||| fK29 wJ18 wJ17 ||| fK30 wJ17 wJ16 ||| fK31 wJ16 wJ15 ||| fK32 wJ15 wJ14 ||| fK33 wJ14 wJ13 ||| fK34 wJ13 wJ12 ||| fK35 wJ12 wJ11 ||| fK36 wJ11 wJ10 ||| fK37 wJ10 wJ9 ||| fK38 wJ9 wJ8 ||| fK39 wJ8 wJ7 ||| fK40 wJ7 wJ6 ||| fK41 wJ6 wJ5 ||| fK42 wJ5 wJ4 ||| fK43 wJ4 wJ3 ||| fK44 wJ3 wJ2 ||| fK45 wJ2 wJ1 ||| fK46 wJ1 wJ0 ||| fK47 wJ0 0)) from by
  dsimp [fK28,fK29,fK30,fK31,fK32,fK33,fK34,fK35,fK36,fK37,fK38,fK39,fK40,fK41,fK42,fK43,fK44,fK45,fK46,fK47,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK48 : Nat := (show Entry (keep (fK29 0 wJ18 ||| fK30 wJ18 wJ17 ||| fK31 wJ17 wJ16 ||| fK32 wJ16 wJ15 ||| fK33 wJ15 wJ14 ||| fK34 wJ14 wJ13 ||| fK35 wJ13 wJ12 ||| fK36 wJ12 wJ11 ||| fK37 wJ11 wJ10 ||| fK38 wJ10 wJ9 ||| fK39 wJ9 wJ8 ||| fK40 wJ8 wJ7 ||| fK41 wJ7 wJ6 ||| fK42 wJ6 wJ5 ||| fK43 wJ5 wJ4 ||| fK44 wJ4 wJ3 ||| fK45 wJ3 wJ2 ||| fK46 wJ2 wJ1 ||| fK47 wJ1 wJ0 ||| fK48 wJ0 0)) from by
  dsimp [fK29,fK30,fK31,fK32,fK33,fK34,fK35,fK36,fK37,fK38,fK39,fK40,fK41,fK42,fK43,fK44,fK45,fK46,fK47,fK48,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK49 : Nat := (show Entry (keep (fK30 0 wJ18 ||| fK31 wJ18 wJ17 ||| fK32 wJ17 wJ16 ||| fK33 wJ16 wJ15 ||| fK34 wJ15 wJ14 ||| fK35 wJ14 wJ13 ||| fK36 wJ13 wJ12 ||| fK37 wJ12 wJ11 ||| fK38 wJ11 wJ10 ||| fK39 wJ10 wJ9 ||| fK40 wJ9 wJ8 ||| fK41 wJ8 wJ7 ||| fK42 wJ7 wJ6 ||| fK43 wJ6 wJ5 ||| fK44 wJ5 wJ4 ||| fK45 wJ4 wJ3 ||| fK46 wJ3 wJ2 ||| fK47 wJ2 wJ1 ||| fK48 wJ1 wJ0 ||| fK49 wJ0 0)) from by
  dsimp [fK30,fK31,fK32,fK33,fK34,fK35,fK36,fK37,fK38,fK39,fK40,fK41,fK42,fK43,fK44,fK45,fK46,fK47,fK48,fK49,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK50 : Nat := (show Entry (keep (fK31 0 wJ18 ||| fK32 wJ18 wJ17 ||| fK33 wJ17 wJ16 ||| fK34 wJ16 wJ15 ||| fK35 wJ15 wJ14 ||| fK36 wJ14 wJ13 ||| fK37 wJ13 wJ12 ||| fK38 wJ12 wJ11 ||| fK39 wJ11 wJ10 ||| fK40 wJ10 wJ9 ||| fK41 wJ9 wJ8 ||| fK42 wJ8 wJ7 ||| fK43 wJ7 wJ6 ||| fK44 wJ6 wJ5 ||| fK45 wJ5 wJ4 ||| fK46 wJ4 wJ3 ||| fK47 wJ3 wJ2 ||| fK48 wJ2 wJ1 ||| fK49 wJ1 wJ0 ||| fK50 wJ0 0)) from by
  dsimp [fK31,fK32,fK33,fK34,fK35,fK36,fK37,fK38,fK39,fK40,fK41,fK42,fK43,fK44,fK45,fK46,fK47,fK48,fK49,fK50,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK51 : Nat := (show Entry (keep (fK33 wJ18 wJ17 ||| fK34 wJ17 wJ16 ||| fK35 wJ16 wJ15 ||| fK36 wJ15 wJ14 ||| fK37 wJ14 wJ13 ||| fK38 wJ13 wJ12 ||| fK39 wJ12 wJ11 ||| fK40 wJ11 wJ10 ||| fK41 wJ10 wJ9 ||| fK42 wJ9 wJ8 ||| fK43 wJ8 wJ7 ||| fK44 wJ7 wJ6 ||| fK45 wJ6 wJ5 ||| fK46 wJ5 wJ4 ||| fK47 wJ4 wJ3 ||| fK48 wJ3 wJ2 ||| fK49 wJ2 wJ1 ||| fK50 wJ1 wJ0 ||| fK51 wJ0 0)) from by
  dsimp [fK33,fK34,fK35,fK36,fK37,fK38,fK39,fK40,fK41,fK42,fK43,fK44,fK45,fK46,fK47,fK48,fK49,fK50,fK51,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK52 : Nat := (show Entry (keep (fK33 0 wJ18 ||| fK34 wJ18 wJ17 ||| fK35 wJ17 wJ16 ||| fK36 wJ16 wJ15 ||| fK37 wJ15 wJ14 ||| fK38 wJ14 wJ13 ||| fK39 wJ13 wJ12 ||| fK40 wJ12 wJ11 ||| fK41 wJ11 wJ10 ||| fK42 wJ10 wJ9 ||| fK43 wJ9 wJ8 ||| fK44 wJ8 wJ7 ||| fK45 wJ7 wJ6 ||| fK46 wJ6 wJ5 ||| fK47 wJ5 wJ4 ||| fK48 wJ4 wJ3 ||| fK49 wJ3 wJ2 ||| fK50 wJ2 wJ1 ||| fK51 wJ1 wJ0 ||| fK52 wJ0 0)) from by
  dsimp [fK33,fK34,fK35,fK36,fK37,fK38,fK39,fK40,fK41,fK42,fK43,fK44,fK45,fK46,fK47,fK48,fK49,fK50,fK51,fK52,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK53 : Nat := (show Entry (keep (fK34 0 wJ18 ||| fK35 wJ18 wJ17 ||| fK36 wJ17 wJ16 ||| fK37 wJ16 wJ15 ||| fK38 wJ15 wJ14 ||| fK39 wJ14 wJ13 ||| fK40 wJ13 wJ12 ||| fK41 wJ12 wJ11 ||| fK42 wJ11 wJ10 ||| fK43 wJ10 wJ9 ||| fK44 wJ9 wJ8 ||| fK45 wJ8 wJ7 ||| fK46 wJ7 wJ6 ||| fK47 wJ6 wJ5 ||| fK48 wJ5 wJ4 ||| fK49 wJ4 wJ3 ||| fK50 wJ3 wJ2 ||| fK51 wJ2 wJ1 ||| fK52 wJ1 wJ0 ||| fK53 wJ0 0)) from by
  dsimp [fK34,fK35,fK36,fK37,fK38,fK39,fK40,fK41,fK42,fK43,fK44,fK45,fK46,fK47,fK48,fK49,fK50,fK51,fK52,fK53,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK54 : Nat := (show Entry (keep (fK36 wJ18 wJ17 ||| fK37 wJ17 wJ16 ||| fK38 wJ16 wJ15 ||| fK39 wJ15 wJ14 ||| fK40 wJ14 wJ13 ||| fK41 wJ13 wJ12 ||| fK42 wJ12 wJ11 ||| fK43 wJ11 wJ10 ||| fK44 wJ10 wJ9 ||| fK45 wJ9 wJ8 ||| fK46 wJ8 wJ7 ||| fK47 wJ7 wJ6 ||| fK48 wJ6 wJ5 ||| fK49 wJ5 wJ4 ||| fK50 wJ4 wJ3 ||| fK51 wJ3 wJ2 ||| fK52 wJ2 wJ1 ||| fK53 wJ1 wJ0 ||| fK54 wJ0 0)) from by
  dsimp [fK36,fK37,fK38,fK39,fK40,fK41,fK42,fK43,fK44,fK45,fK46,fK47,fK48,fK49,fK50,fK51,fK52,fK53,fK54,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK55 : Nat := (show Entry (keep (fK36 0 wJ18 ||| fK37 wJ18 wJ17 ||| fK38 wJ17 wJ16 ||| fK39 wJ16 wJ15 ||| fK40 wJ15 wJ14 ||| fK41 wJ14 wJ13 ||| fK42 wJ13 wJ12 ||| fK43 wJ12 wJ11 ||| fK44 wJ11 wJ10 ||| fK45 wJ10 wJ9 ||| fK46 wJ9 wJ8 ||| fK47 wJ8 wJ7 ||| fK48 wJ7 wJ6 ||| fK49 wJ6 wJ5 ||| fK50 wJ5 wJ4 ||| fK51 wJ4 wJ3 ||| fK52 wJ3 wJ2 ||| fK53 wJ2 wJ1 ||| fK54 wJ1 wJ0 ||| fK55 wJ0 0)) from by
  dsimp [fK36,fK37,fK38,fK39,fK40,fK41,fK42,fK43,fK44,fK45,fK46,fK47,fK48,fK49,fK50,fK51,fK52,fK53,fK54,fK55,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK56 : Nat := (show Entry (keep (fK37 0 wJ18 ||| fK38 wJ18 wJ17 ||| fK39 wJ17 wJ16 ||| fK40 wJ16 wJ15 ||| fK41 wJ15 wJ14 ||| fK42 wJ14 wJ13 ||| fK43 wJ13 wJ12 ||| fK44 wJ12 wJ11 ||| fK45 wJ11 wJ10 ||| fK46 wJ10 wJ9 ||| fK47 wJ9 wJ8 ||| fK48 wJ8 wJ7 ||| fK49 wJ7 wJ6 ||| fK50 wJ6 wJ5 ||| fK51 wJ5 wJ4 ||| fK52 wJ4 wJ3 ||| fK53 wJ3 wJ2 ||| fK54 wJ2 wJ1 ||| fK55 wJ1 wJ0 ||| fK56 wJ0 0)) from by
  dsimp [fK37,fK38,fK39,fK40,fK41,fK42,fK43,fK44,fK45,fK46,fK47,fK48,fK49,fK50,fK51,fK52,fK53,fK54,fK55,fK56,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK57 : Nat := (show Entry (keep (fK39 wJ18 wJ17 ||| fK40 wJ17 wJ16 ||| fK41 wJ16 wJ15 ||| fK42 wJ15 wJ14 ||| fK43 wJ14 wJ13 ||| fK44 wJ13 wJ12 ||| fK45 wJ12 wJ11 ||| fK46 wJ11 wJ10 ||| fK47 wJ10 wJ9 ||| fK48 wJ9 wJ8 ||| fK49 wJ8 wJ7 ||| fK50 wJ7 wJ6 ||| fK51 wJ6 wJ5 ||| fK52 wJ5 wJ4 ||| fK53 wJ4 wJ3 ||| fK54 wJ3 wJ2 ||| fK55 wJ2 wJ1 ||| fK56 wJ1 wJ0 ||| fK57 wJ0 0)) from by
  dsimp [fK39,fK40,fK41,fK42,fK43,fK44,fK45,fK46,fK47,fK48,fK49,fK50,fK51,fK52,fK53,fK54,fK55,fK56,fK57,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK58 : Nat := (show Entry (keep (fK40 wJ18 wJ17 ||| fK41 wJ17 wJ16 ||| fK42 wJ16 wJ15 ||| fK43 wJ15 wJ14 ||| fK44 wJ14 wJ13 ||| fK45 wJ13 wJ12 ||| fK46 wJ12 wJ11 ||| fK47 wJ11 wJ10 ||| fK48 wJ10 wJ9 ||| fK49 wJ9 wJ8 ||| fK50 wJ8 wJ7 ||| fK51 wJ7 wJ6 ||| fK52 wJ6 wJ5 ||| fK53 wJ5 wJ4 ||| fK54 wJ4 wJ3 ||| fK55 wJ3 wJ2 ||| fK56 wJ2 wJ1 ||| fK57 wJ1 wJ0 ||| fK58 wJ0 0)) from by
  dsimp [fK40,fK41,fK42,fK43,fK44,fK45,fK46,fK47,fK48,fK49,fK50,fK51,fK52,fK53,fK54,fK55,fK56,fK57,fK58,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK59 : Nat := (show Entry (keep (fK40 0 wJ18 ||| fK41 wJ18 wJ17 ||| fK42 wJ17 wJ16 ||| fK43 wJ16 wJ15 ||| fK44 wJ15 wJ14 ||| fK45 wJ14 wJ13 ||| fK46 wJ13 wJ12 ||| fK47 wJ12 wJ11 ||| fK48 wJ11 wJ10 ||| fK49 wJ10 wJ9 ||| fK50 wJ9 wJ8 ||| fK51 wJ8 wJ7 ||| fK52 wJ7 wJ6 ||| fK53 wJ6 wJ5 ||| fK54 wJ5 wJ4 ||| fK55 wJ4 wJ3 ||| fK56 wJ3 wJ2 ||| fK57 wJ2 wJ1 ||| fK58 wJ1 wJ0 ||| fK59 wJ0 0)) from by
  dsimp [fK40,fK41,fK42,fK43,fK44,fK45,fK46,fK47,fK48,fK49,fK50,fK51,fK52,fK53,fK54,fK55,fK56,fK57,fK58,fK59,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK60 : Nat := (show Entry (keep (fK41 0 wJ18 ||| fK42 wJ18 wJ17 ||| fK43 wJ17 wJ16 ||| fK44 wJ16 wJ15 ||| fK45 wJ15 wJ14 ||| fK46 wJ14 wJ13 ||| fK47 wJ13 wJ12 ||| fK48 wJ12 wJ11 ||| fK49 wJ11 wJ10 ||| fK50 wJ10 wJ9 ||| fK51 wJ9 wJ8 ||| fK52 wJ8 wJ7 ||| fK53 wJ7 wJ6 ||| fK54 wJ6 wJ5 ||| fK55 wJ5 wJ4 ||| fK56 wJ4 wJ3 ||| fK57 wJ3 wJ2 ||| fK58 wJ2 wJ1 ||| fK59 wJ1 wJ0 ||| fK60 wJ0 0)) from by
  dsimp [fK41,fK42,fK43,fK44,fK45,fK46,fK47,fK48,fK49,fK50,fK51,fK52,fK53,fK54,fK55,fK56,fK57,fK58,fK59,fK60,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK61 : Nat := (show Entry (keep (fK42 0 wJ18 ||| fK43 wJ18 wJ17 ||| fK44 wJ17 wJ16 ||| fK45 wJ16 wJ15 ||| fK46 wJ15 wJ14 ||| fK47 wJ14 wJ13 ||| fK48 wJ13 wJ12 ||| fK49 wJ12 wJ11 ||| fK50 wJ11 wJ10 ||| fK51 wJ10 wJ9 ||| fK52 wJ9 wJ8 ||| fK53 wJ8 wJ7 ||| fK54 wJ7 wJ6 ||| fK55 wJ6 wJ5 ||| fK56 wJ5 wJ4 ||| fK57 wJ4 wJ3 ||| fK58 wJ3 wJ2 ||| fK59 wJ2 wJ1 ||| fK60 wJ1 wJ0 ||| fK61 wJ0 0)) from by
  dsimp [fK42,fK43,fK44,fK45,fK46,fK47,fK48,fK49,fK50,fK51,fK52,fK53,fK54,fK55,fK56,fK57,fK58,fK59,fK60,fK61,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK62 : Nat := (show Entry (keep (fK43 0 wJ18 ||| fK44 wJ18 wJ17 ||| fK45 wJ17 wJ16 ||| fK46 wJ16 wJ15 ||| fK47 wJ15 wJ14 ||| fK48 wJ14 wJ13 ||| fK49 wJ13 wJ12 ||| fK50 wJ12 wJ11 ||| fK51 wJ11 wJ10 ||| fK52 wJ10 wJ9 ||| fK53 wJ9 wJ8 ||| fK54 wJ8 wJ7 ||| fK55 wJ7 wJ6 ||| fK56 wJ6 wJ5 ||| fK57 wJ5 wJ4 ||| fK58 wJ4 wJ3 ||| fK59 wJ3 wJ2 ||| fK60 wJ2 wJ1 ||| fK61 wJ1 wJ0)) from by
  dsimp [fK43,fK44,fK45,fK46,fK47,fK48,fK49,fK50,fK51,fK52,fK53,fK54,fK55,fK56,fK57,fK58,fK59,fK60,fK61,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK63 : Nat := (show Entry (keep (fK45 wJ18 wJ17 ||| fK46 wJ17 wJ16 ||| fK47 wJ16 wJ15 ||| fK48 wJ15 wJ14 ||| fK49 wJ14 wJ13 ||| fK50 wJ13 wJ12 ||| fK51 wJ12 wJ11 ||| fK52 wJ11 wJ10 ||| fK53 wJ10 wJ9 ||| fK54 wJ9 wJ8 ||| fK55 wJ8 wJ7 ||| fK56 wJ7 wJ6 ||| fK57 wJ6 wJ5 ||| fK58 wJ5 wJ4 ||| fK59 wJ4 wJ3 ||| fK60 wJ3 wJ2 ||| fK61 wJ2 wJ1 ||| fK63 wJ0 0)) from by
  dsimp [fK45,fK46,fK47,fK48,fK49,fK50,fK51,fK52,fK53,fK54,fK55,fK56,fK57,fK58,fK59,fK60,fK61,fK63,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK64 : Nat := (show Entry (keep (fK46 wJ18 wJ17 ||| fK47 wJ17 wJ16 ||| fK48 wJ16 wJ15 ||| fK49 wJ15 wJ14 ||| fK50 wJ14 wJ13 ||| fK51 wJ13 wJ12 ||| fK52 wJ12 wJ11 ||| fK53 wJ11 wJ10 ||| fK54 wJ10 wJ9 ||| fK55 wJ9 wJ8 ||| fK56 wJ8 wJ7 ||| fK57 wJ7 wJ6 ||| fK58 wJ6 wJ5 ||| fK59 wJ5 wJ4 ||| fK60 wJ4 wJ3 ||| fK61 wJ3 wJ2 ||| fK63 wJ1 wJ0 ||| fK64 wJ0 0)) from by
  dsimp [fK46,fK47,fK48,fK49,fK50,fK51,fK52,fK53,fK54,fK55,fK56,fK57,fK58,fK59,fK60,fK61,fK63,fK64,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK65 : Nat := (show Entry (keep (fK47 wJ18 wJ17 ||| fK48 wJ17 wJ16 ||| fK49 wJ16 wJ15 ||| fK50 wJ15 wJ14 ||| fK51 wJ14 wJ13 ||| fK52 wJ13 wJ12 ||| fK53 wJ12 wJ11 ||| fK54 wJ11 wJ10 ||| fK55 wJ10 wJ9 ||| fK56 wJ9 wJ8 ||| fK57 wJ8 wJ7 ||| fK58 wJ7 wJ6 ||| fK59 wJ6 wJ5 ||| fK60 wJ5 wJ4 ||| fK61 wJ4 wJ3 ||| fK63 wJ2 wJ1 ||| fK64 wJ1 wJ0 ||| fK65 wJ0 0)) from by
  dsimp [fK47,fK48,fK49,fK50,fK51,fK52,fK53,fK54,fK55,fK56,fK57,fK58,fK59,fK60,fK61,fK63,fK64,fK65,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK66 : Nat := (show Entry (keep (fK48 wJ18 wJ17 ||| fK49 wJ17 wJ16 ||| fK50 wJ16 wJ15 ||| fK51 wJ15 wJ14 ||| fK52 wJ14 wJ13 ||| fK53 wJ13 wJ12 ||| fK54 wJ12 wJ11 ||| fK55 wJ11 wJ10 ||| fK56 wJ10 wJ9 ||| fK57 wJ9 wJ8 ||| fK58 wJ8 wJ7 ||| fK59 wJ7 wJ6 ||| fK60 wJ6 wJ5 ||| fK61 wJ5 wJ4 ||| fK63 wJ3 wJ2 ||| fK64 wJ2 wJ1 ||| fK65 wJ1 wJ0 ||| fK66 wJ0 0)) from by
  dsimp [fK48,fK49,fK50,fK51,fK52,fK53,fK54,fK55,fK56,fK57,fK58,fK59,fK60,fK61,fK63,fK64,fK65,fK66,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK67 : Nat := (show Entry (keep (fK49 wJ18 wJ17 ||| fK50 wJ17 wJ16 ||| fK51 wJ16 wJ15 ||| fK52 wJ15 wJ14 ||| fK53 wJ14 wJ13 ||| fK54 wJ13 wJ12 ||| fK55 wJ12 wJ11 ||| fK56 wJ11 wJ10 ||| fK57 wJ10 wJ9 ||| fK58 wJ9 wJ8 ||| fK59 wJ8 wJ7 ||| fK60 wJ7 wJ6 ||| fK61 wJ6 wJ5 ||| fK63 wJ4 wJ3 ||| fK64 wJ3 wJ2 ||| fK65 wJ2 wJ1 ||| fK66 wJ1 wJ0 ||| fK67 wJ0 0)) from by
  dsimp [fK49,fK50,fK51,fK52,fK53,fK54,fK55,fK56,fK57,fK58,fK59,fK60,fK61,fK63,fK64,fK65,fK66,fK67,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK68 : Nat := (show Entry (keep (fK50 wJ18 wJ17 ||| fK51 wJ17 wJ16 ||| fK52 wJ16 wJ15 ||| fK53 wJ15 wJ14 ||| fK54 wJ14 wJ13 ||| fK55 wJ13 wJ12 ||| fK56 wJ12 wJ11 ||| fK57 wJ11 wJ10 ||| fK58 wJ10 wJ9 ||| fK59 wJ9 wJ8 ||| fK60 wJ8 wJ7 ||| fK61 wJ7 wJ6 ||| fK63 wJ5 wJ4 ||| fK64 wJ4 wJ3 ||| fK65 wJ3 wJ2 ||| fK66 wJ2 wJ1 ||| fK67 wJ1 wJ0)) from by
  dsimp [fK50,fK51,fK52,fK53,fK54,fK55,fK56,fK57,fK58,fK59,fK60,fK61,fK63,fK64,fK65,fK66,fK67,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK69 : Nat := (show Entry (keep (fK51 wJ18 wJ17 ||| fK52 wJ17 wJ16 ||| fK53 wJ16 wJ15 ||| fK54 wJ15 wJ14 ||| fK55 wJ14 wJ13 ||| fK56 wJ13 wJ12 ||| fK57 wJ12 wJ11 ||| fK58 wJ11 wJ10 ||| fK59 wJ10 wJ9 ||| fK60 wJ9 wJ8 ||| fK61 wJ8 wJ7 ||| fK63 wJ6 wJ5 ||| fK64 wJ5 wJ4 ||| fK65 wJ4 wJ3 ||| fK66 wJ3 wJ2 ||| fK67 wJ2 wJ1 ||| fK69 wJ0 0)) from by
  dsimp [fK51,fK52,fK53,fK54,fK55,fK56,fK57,fK58,fK59,fK60,fK61,fK63,fK64,fK65,fK66,fK67,fK69,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK70 : Nat := (show Entry (keep (fK52 wJ18 wJ17 ||| fK53 wJ17 wJ16 ||| fK54 wJ16 wJ15 ||| fK55 wJ15 wJ14 ||| fK56 wJ14 wJ13 ||| fK57 wJ13 wJ12 ||| fK58 wJ12 wJ11 ||| fK59 wJ11 wJ10 ||| fK60 wJ10 wJ9 ||| fK61 wJ9 wJ8 ||| fK63 wJ7 wJ6 ||| fK64 wJ6 wJ5 ||| fK65 wJ5 wJ4 ||| fK66 wJ4 wJ3 ||| fK67 wJ3 wJ2 ||| fK69 wJ1 wJ0 ||| fK70 wJ0 0)) from by
  dsimp [fK52,fK53,fK54,fK55,fK56,fK57,fK58,fK59,fK60,fK61,fK63,fK64,fK65,fK66,fK67,fK69,fK70,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK71 : Nat := (show Entry (keep (fK53 wJ18 wJ17 ||| fK54 wJ17 wJ16 ||| fK55 wJ16 wJ15 ||| fK56 wJ15 wJ14 ||| fK57 wJ14 wJ13 ||| fK58 wJ13 wJ12 ||| fK59 wJ12 wJ11 ||| fK60 wJ11 wJ10 ||| fK61 wJ10 wJ9 ||| fK63 wJ8 wJ7 ||| fK64 wJ7 wJ6 ||| fK65 wJ6 wJ5 ||| fK66 wJ5 wJ4 ||| fK67 wJ4 wJ3 ||| fK69 wJ2 wJ1 ||| fK70 wJ1 wJ0 ||| fK71 wJ0 0)) from by
  dsimp [fK53,fK54,fK55,fK56,fK57,fK58,fK59,fK60,fK61,fK63,fK64,fK65,fK66,fK67,fK69,fK70,fK71,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK72 : Nat := (show Entry (keep (fK54 wJ18 wJ17 ||| fK55 wJ17 wJ16 ||| fK56 wJ16 wJ15 ||| fK57 wJ15 wJ14 ||| fK58 wJ14 wJ13 ||| fK59 wJ13 wJ12 ||| fK60 wJ12 wJ11 ||| fK61 wJ11 wJ10 ||| fK63 wJ9 wJ8 ||| fK64 wJ8 wJ7 ||| fK65 wJ7 wJ6 ||| fK66 wJ6 wJ5 ||| fK67 wJ5 wJ4 ||| fK69 wJ3 wJ2 ||| fK70 wJ2 wJ1 ||| fK71 wJ1 wJ0)) from by
  dsimp [fK54,fK55,fK56,fK57,fK58,fK59,fK60,fK61,fK63,fK64,fK65,fK66,fK67,fK69,fK70,fK71,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK73 : Nat := (show Entry (keep (fK55 wJ18 wJ17 ||| fK56 wJ17 wJ16 ||| fK57 wJ16 wJ15 ||| fK58 wJ15 wJ14 ||| fK59 wJ14 wJ13 ||| fK60 wJ13 wJ12 ||| fK61 wJ12 wJ11 ||| fK63 wJ10 wJ9 ||| fK64 wJ9 wJ8 ||| fK65 wJ8 wJ7 ||| fK66 wJ7 wJ6 ||| fK67 wJ6 wJ5 ||| fK69 wJ4 wJ3 ||| fK70 wJ3 wJ2 ||| fK71 wJ2 wJ1 ||| fK73 wJ0 0)) from by
  dsimp [fK55,fK56,fK57,fK58,fK59,fK60,fK61,fK63,fK64,fK65,fK66,fK67,fK69,fK70,fK71,fK73,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK74 : Nat := (show Entry (keep (fK56 wJ18 wJ17 ||| fK57 wJ17 wJ16 ||| fK58 wJ16 wJ15 ||| fK59 wJ15 wJ14 ||| fK60 wJ14 wJ13 ||| fK61 wJ13 wJ12 ||| fK63 wJ11 wJ10 ||| fK64 wJ10 wJ9 ||| fK65 wJ9 wJ8 ||| fK66 wJ8 wJ7 ||| fK67 wJ7 wJ6 ||| fK69 wJ5 wJ4 ||| fK70 wJ4 wJ3 ||| fK71 wJ3 wJ2 ||| fK73 wJ1 wJ0 ||| fK74 wJ0 0)) from by
  dsimp [fK56,fK57,fK58,fK59,fK60,fK61,fK63,fK64,fK65,fK66,fK67,fK69,fK70,fK71,fK73,fK74,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK75 : Nat := (show Entry (keep (fK57 wJ18 wJ17 ||| fK58 wJ17 wJ16 ||| fK59 wJ16 wJ15 ||| fK60 wJ15 wJ14 ||| fK61 wJ14 wJ13 ||| fK63 wJ12 wJ11 ||| fK64 wJ11 wJ10 ||| fK65 wJ10 wJ9 ||| fK66 wJ9 wJ8 ||| fK67 wJ8 wJ7 ||| fK69 wJ6 wJ5 ||| fK70 wJ5 wJ4 ||| fK71 wJ4 wJ3 ||| fK73 wJ2 wJ1 ||| fK74 wJ1 wJ0 ||| fK75 wJ0 0)) from by
  dsimp [fK57,fK58,fK59,fK60,fK61,fK63,fK64,fK65,fK66,fK67,fK69,fK70,fK71,fK73,fK74,fK75,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK76 : Nat := (show Entry (keep (fK58 wJ18 wJ17 ||| fK59 wJ17 wJ16 ||| fK60 wJ16 wJ15 ||| fK61 wJ15 wJ14 ||| fK63 wJ13 wJ12 ||| fK64 wJ12 wJ11 ||| fK65 wJ11 wJ10 ||| fK66 wJ10 wJ9 ||| fK67 wJ9 wJ8 ||| fK69 wJ7 wJ6 ||| fK70 wJ6 wJ5 ||| fK71 wJ5 wJ4 ||| fK73 wJ3 wJ2 ||| fK74 wJ2 wJ1 ||| fK75 wJ1 wJ0)) from by
  dsimp [fK58,fK59,fK60,fK61,fK63,fK64,fK65,fK66,fK67,fK69,fK70,fK71,fK73,fK74,fK75,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK77 : Nat := (show Entry (keep (fK58 0 wJ18 ||| fK59 wJ18 wJ17 ||| fK60 wJ17 wJ16 ||| fK61 wJ16 wJ15 ||| fK63 wJ14 wJ13 ||| fK64 wJ13 wJ12 ||| fK65 wJ12 wJ11 ||| fK66 wJ11 wJ10 ||| fK67 wJ10 wJ9 ||| fK69 wJ8 wJ7 ||| fK70 wJ7 wJ6 ||| fK71 wJ6 wJ5 ||| fK73 wJ4 wJ3 ||| fK74 wJ3 wJ2 ||| fK75 wJ2 wJ1 ||| fK77 wJ0 0)) from by
  dsimp [fK58,fK59,fK60,fK61,fK63,fK64,fK65,fK66,fK67,fK69,fK70,fK71,fK73,fK74,fK75,fK77,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK78 : Nat := (show Entry (keep (fK59 0 wJ18 ||| fK60 wJ18 wJ17 ||| fK61 wJ17 wJ16 ||| fK63 wJ15 wJ14 ||| fK64 wJ14 wJ13 ||| fK65 wJ13 wJ12 ||| fK66 wJ12 wJ11 ||| fK67 wJ11 wJ10 ||| fK69 wJ9 wJ8 ||| fK70 wJ8 wJ7 ||| fK71 wJ7 wJ6 ||| fK73 wJ5 wJ4 ||| fK74 wJ4 wJ3 ||| fK75 wJ3 wJ2 ||| fK77 wJ1 wJ0 ||| fK78 wJ0 0)) from by
  dsimp [fK59,fK60,fK61,fK63,fK64,fK65,fK66,fK67,fK69,fK70,fK71,fK73,fK74,fK75,fK77,fK78,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK79 : Nat := (show Entry (keep (fK60 0 wJ18 ||| fK61 wJ18 wJ17 ||| fK63 wJ16 wJ15 ||| fK64 wJ15 wJ14 ||| fK65 wJ14 wJ13 ||| fK66 wJ13 wJ12 ||| fK67 wJ12 wJ11 ||| fK69 wJ10 wJ9 ||| fK70 wJ9 wJ8 ||| fK71 wJ8 wJ7 ||| fK73 wJ6 wJ5 ||| fK74 wJ5 wJ4 ||| fK75 wJ4 wJ3 ||| fK77 wJ2 wJ1 ||| fK78 wJ1 wJ0 ||| fK79 wJ0 0)) from by
  dsimp [fK60,fK61,fK63,fK64,fK65,fK66,fK67,fK69,fK70,fK71,fK73,fK74,fK75,fK77,fK78,fK79,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK80 : Nat := (show Entry (keep (fK61 0 wJ18 ||| fK63 wJ17 wJ16 ||| fK64 wJ16 wJ15 ||| fK65 wJ15 wJ14 ||| fK66 wJ14 wJ13 ||| fK67 wJ13 wJ12 ||| fK69 wJ11 wJ10 ||| fK70 wJ10 wJ9 ||| fK71 wJ9 wJ8 ||| fK73 wJ7 wJ6 ||| fK74 wJ6 wJ5 ||| fK75 wJ5 wJ4 ||| fK77 wJ3 wJ2 ||| fK78 wJ2 wJ1 ||| fK79 wJ1 wJ0)) from by
  dsimp [fK61,fK63,fK64,fK65,fK66,fK67,fK69,fK70,fK71,fK73,fK74,fK75,fK77,fK78,fK79,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK81 : Nat := (show Entry (keep (fK63 wJ18 wJ17 ||| fK64 wJ17 wJ16 ||| fK65 wJ16 wJ15 ||| fK66 wJ15 wJ14 ||| fK67 wJ14 wJ13 ||| fK69 wJ12 wJ11 ||| fK70 wJ11 wJ10 ||| fK71 wJ10 wJ9 ||| fK73 wJ8 wJ7 ||| fK74 wJ7 wJ6 ||| fK75 wJ6 wJ5 ||| fK77 wJ4 wJ3 ||| fK78 wJ3 wJ2 ||| fK79 wJ2 wJ1 ||| fK81 wJ0 0)) from by
  dsimp [fK63,fK64,fK65,fK66,fK67,fK69,fK70,fK71,fK73,fK74,fK75,fK77,fK78,fK79,fK81,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK82 : Nat := (show Entry (keep (fK64 wJ18 wJ17 ||| fK65 wJ17 wJ16 ||| fK66 wJ16 wJ15 ||| fK67 wJ15 wJ14 ||| fK69 wJ13 wJ12 ||| fK70 wJ12 wJ11 ||| fK71 wJ11 wJ10 ||| fK73 wJ9 wJ8 ||| fK74 wJ8 wJ7 ||| fK75 wJ7 wJ6 ||| fK77 wJ5 wJ4 ||| fK78 wJ4 wJ3 ||| fK79 wJ3 wJ2 ||| fK81 wJ1 wJ0 ||| fK82 wJ0 0)) from by
  dsimp [fK64,fK65,fK66,fK67,fK69,fK70,fK71,fK73,fK74,fK75,fK77,fK78,fK79,fK81,fK82,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK83 : Nat := (show Entry (keep (fK65 wJ18 wJ17 ||| fK66 wJ17 wJ16 ||| fK67 wJ16 wJ15 ||| fK69 wJ14 wJ13 ||| fK70 wJ13 wJ12 ||| fK71 wJ12 wJ11 ||| fK73 wJ10 wJ9 ||| fK74 wJ9 wJ8 ||| fK75 wJ8 wJ7 ||| fK77 wJ6 wJ5 ||| fK78 wJ5 wJ4 ||| fK79 wJ4 wJ3 ||| fK81 wJ2 wJ1 ||| fK82 wJ1 wJ0)) from by
  dsimp [fK65,fK66,fK67,fK69,fK70,fK71,fK73,fK74,fK75,fK77,fK78,fK79,fK81,fK82,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK84 : Nat := (show Entry (keep (fK66 wJ18 wJ17 ||| fK67 wJ17 wJ16 ||| fK69 wJ15 wJ14 ||| fK70 wJ14 wJ13 ||| fK71 wJ13 wJ12 ||| fK73 wJ11 wJ10 ||| fK74 wJ10 wJ9 ||| fK75 wJ9 wJ8 ||| fK77 wJ7 wJ6 ||| fK78 wJ6 wJ5 ||| fK79 wJ5 wJ4 ||| fK81 wJ3 wJ2 ||| fK82 wJ2 wJ1 ||| fK84 wJ0 0)) from by
  dsimp [fK66,fK67,fK69,fK70,fK71,fK73,fK74,fK75,fK77,fK78,fK79,fK81,fK82,fK84,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK85 : Nat := (show Entry (keep (fK66 0 wJ18 ||| fK67 wJ18 wJ17 ||| fK69 wJ16 wJ15 ||| fK70 wJ15 wJ14 ||| fK71 wJ14 wJ13 ||| fK73 wJ12 wJ11 ||| fK74 wJ11 wJ10 ||| fK75 wJ10 wJ9 ||| fK77 wJ8 wJ7 ||| fK78 wJ7 wJ6 ||| fK79 wJ6 wJ5 ||| fK81 wJ4 wJ3 ||| fK82 wJ3 wJ2 ||| fK84 wJ1 wJ0 ||| fK85 wJ0 0)) from by
  dsimp [fK66,fK67,fK69,fK70,fK71,fK73,fK74,fK75,fK77,fK78,fK79,fK81,fK82,fK84,fK85,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK86 : Nat := (show Entry (keep (fK67 0 wJ18 ||| fK69 wJ17 wJ16 ||| fK70 wJ16 wJ15 ||| fK71 wJ15 wJ14 ||| fK73 wJ13 wJ12 ||| fK74 wJ12 wJ11 ||| fK75 wJ11 wJ10 ||| fK77 wJ9 wJ8 ||| fK78 wJ8 wJ7 ||| fK79 wJ7 wJ6 ||| fK81 wJ5 wJ4 ||| fK82 wJ4 wJ3 ||| fK84 wJ2 wJ1 ||| fK85 wJ1 wJ0)) from by
  dsimp [fK67,fK69,fK70,fK71,fK73,fK74,fK75,fK77,fK78,fK79,fK81,fK82,fK84,fK85,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK87 : Nat := (show Entry (keep (fK69 wJ18 wJ17 ||| fK70 wJ17 wJ16 ||| fK71 wJ16 wJ15 ||| fK73 wJ14 wJ13 ||| fK74 wJ13 wJ12 ||| fK75 wJ12 wJ11 ||| fK77 wJ10 wJ9 ||| fK78 wJ9 wJ8 ||| fK79 wJ8 wJ7 ||| fK81 wJ6 wJ5 ||| fK82 wJ5 wJ4 ||| fK84 wJ3 wJ2 ||| fK85 wJ2 wJ1 ||| fK87 wJ0 0)) from by
  dsimp [fK69,fK70,fK71,fK73,fK74,fK75,fK77,fK78,fK79,fK81,fK82,fK84,fK85,fK87,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK88 : Nat := (show Entry (keep (fK70 wJ18 wJ17 ||| fK71 wJ17 wJ16 ||| fK73 wJ15 wJ14 ||| fK74 wJ14 wJ13 ||| fK75 wJ13 wJ12 ||| fK77 wJ11 wJ10 ||| fK78 wJ10 wJ9 ||| fK79 wJ9 wJ8 ||| fK81 wJ7 wJ6 ||| fK82 wJ6 wJ5 ||| fK84 wJ4 wJ3 ||| fK85 wJ3 wJ2 ||| fK87 wJ1 wJ0 ||| fK88 wJ0 0)) from by
  dsimp [fK70,fK71,fK73,fK74,fK75,fK77,fK78,fK79,fK81,fK82,fK84,fK85,fK87,fK88,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK89 : Nat := (show Entry (keep (fK71 wJ18 wJ17 ||| fK73 wJ16 wJ15 ||| fK74 wJ15 wJ14 ||| fK75 wJ14 wJ13 ||| fK77 wJ12 wJ11 ||| fK78 wJ11 wJ10 ||| fK79 wJ10 wJ9 ||| fK81 wJ8 wJ7 ||| fK82 wJ7 wJ6 ||| fK84 wJ5 wJ4 ||| fK85 wJ4 wJ3 ||| fK87 wJ2 wJ1 ||| fK88 wJ1 wJ0)) from by
  dsimp [fK71,fK73,fK74,fK75,fK77,fK78,fK79,fK81,fK82,fK84,fK85,fK87,fK88,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK90 : Nat := (show Entry (keep (fK71 0 wJ18 ||| fK73 wJ17 wJ16 ||| fK74 wJ16 wJ15 ||| fK75 wJ15 wJ14 ||| fK77 wJ13 wJ12 ||| fK78 wJ12 wJ11 ||| fK79 wJ11 wJ10 ||| fK81 wJ9 wJ8 ||| fK82 wJ8 wJ7 ||| fK84 wJ6 wJ5 ||| fK85 wJ5 wJ4 ||| fK87 wJ3 wJ2 ||| fK88 wJ2 wJ1 ||| fK90 wJ0 0)) from by
  dsimp [fK71,fK73,fK74,fK75,fK77,fK78,fK79,fK81,fK82,fK84,fK85,fK87,fK88,fK90,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK91 : Nat := (show Entry (keep (fK73 wJ18 wJ17 ||| fK74 wJ17 wJ16 ||| fK75 wJ16 wJ15 ||| fK77 wJ14 wJ13 ||| fK78 wJ13 wJ12 ||| fK79 wJ12 wJ11 ||| fK81 wJ10 wJ9 ||| fK82 wJ9 wJ8 ||| fK84 wJ7 wJ6 ||| fK85 wJ6 wJ5 ||| fK87 wJ4 wJ3 ||| fK88 wJ3 wJ2 ||| fK90 wJ1 wJ0 ||| fK91 wJ0 0)) from by
  dsimp [fK73,fK74,fK75,fK77,fK78,fK79,fK81,fK82,fK84,fK85,fK87,fK88,fK90,fK91,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK92 : Nat := (show Entry (keep (fK74 wJ18 wJ17 ||| fK75 wJ17 wJ16 ||| fK77 wJ15 wJ14 ||| fK78 wJ14 wJ13 ||| fK79 wJ13 wJ12 ||| fK81 wJ11 wJ10 ||| fK82 wJ10 wJ9 ||| fK84 wJ8 wJ7 ||| fK85 wJ7 wJ6 ||| fK87 wJ5 wJ4 ||| fK88 wJ4 wJ3 ||| fK90 wJ2 wJ1 ||| fK91 wJ1 wJ0)) from by
  dsimp [fK74,fK75,fK77,fK78,fK79,fK81,fK82,fK84,fK85,fK87,fK88,fK90,fK91,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK93 : Nat := (show Entry (keep (fK75 wJ18 wJ17 ||| fK77 wJ16 wJ15 ||| fK78 wJ15 wJ14 ||| fK79 wJ14 wJ13 ||| fK81 wJ12 wJ11 ||| fK82 wJ11 wJ10 ||| fK84 wJ9 wJ8 ||| fK85 wJ8 wJ7 ||| fK87 wJ6 wJ5 ||| fK88 wJ5 wJ4 ||| fK90 wJ3 wJ2 ||| fK91 wJ2 wJ1 ||| fK93 wJ0 0)) from by
  dsimp [fK75,fK77,fK78,fK79,fK81,fK82,fK84,fK85,fK87,fK88,fK90,fK91,fK93,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK94 : Nat := (show Entry (keep (fK75 0 wJ18 ||| fK77 wJ17 wJ16 ||| fK78 wJ16 wJ15 ||| fK79 wJ15 wJ14 ||| fK81 wJ13 wJ12 ||| fK82 wJ12 wJ11 ||| fK84 wJ10 wJ9 ||| fK85 wJ9 wJ8 ||| fK87 wJ7 wJ6 ||| fK88 wJ6 wJ5 ||| fK90 wJ4 wJ3 ||| fK91 wJ3 wJ2 ||| fK93 wJ1 wJ0 ||| fK94 wJ0 0)) from by
  dsimp [fK75,fK77,fK78,fK79,fK81,fK82,fK84,fK85,fK87,fK88,fK90,fK91,fK93,fK94,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK95 : Nat := (show Entry (keep (fK77 wJ18 wJ17 ||| fK78 wJ17 wJ16 ||| fK79 wJ16 wJ15 ||| fK81 wJ14 wJ13 ||| fK82 wJ13 wJ12 ||| fK84 wJ11 wJ10 ||| fK85 wJ10 wJ9 ||| fK87 wJ8 wJ7 ||| fK88 wJ7 wJ6 ||| fK90 wJ5 wJ4 ||| fK91 wJ4 wJ3 ||| fK93 wJ2 wJ1 ||| fK94 wJ1 wJ0)) from by
  dsimp [fK77,fK78,fK79,fK81,fK82,fK84,fK85,fK87,fK88,fK90,fK91,fK93,fK94,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK96 : Nat := (show Entry (keep (fK78 wJ18 wJ17 ||| fK79 wJ17 wJ16 ||| fK81 wJ15 wJ14 ||| fK82 wJ14 wJ13 ||| fK84 wJ12 wJ11 ||| fK85 wJ11 wJ10 ||| fK87 wJ9 wJ8 ||| fK88 wJ8 wJ7 ||| fK90 wJ6 wJ5 ||| fK91 wJ5 wJ4 ||| fK93 wJ3 wJ2 ||| fK94 wJ2 wJ1 ||| fK96 wJ0 0)) from by
  dsimp [fK78,fK79,fK81,fK82,fK84,fK85,fK87,fK88,fK90,fK91,fK93,fK94,fK96,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK97 : Nat := (show Entry (keep (fK79 wJ18 wJ17 ||| fK81 wJ16 wJ15 ||| fK82 wJ15 wJ14 ||| fK84 wJ13 wJ12 ||| fK85 wJ12 wJ11 ||| fK87 wJ10 wJ9 ||| fK88 wJ9 wJ8 ||| fK90 wJ7 wJ6 ||| fK91 wJ6 wJ5 ||| fK93 wJ4 wJ3 ||| fK94 wJ3 wJ2 ||| fK96 wJ1 wJ0)) from by
  dsimp [fK79,fK81,fK82,fK84,fK85,fK87,fK88,fK90,fK91,fK93,fK94,fK96,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK98 : Nat := (show Entry (keep (fK79 0 wJ18 ||| fK81 wJ17 wJ16 ||| fK82 wJ16 wJ15 ||| fK84 wJ14 wJ13 ||| fK85 wJ13 wJ12 ||| fK87 wJ11 wJ10 ||| fK88 wJ10 wJ9 ||| fK90 wJ8 wJ7 ||| fK91 wJ7 wJ6 ||| fK93 wJ5 wJ4 ||| fK94 wJ4 wJ3 ||| fK96 wJ2 wJ1 ||| fK98 wJ0 0)) from by
  dsimp [fK79,fK81,fK82,fK84,fK85,fK87,fK88,fK90,fK91,fK93,fK94,fK96,fK98,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK99 : Nat := (show Entry (keep (fK81 wJ18 wJ17 ||| fK82 wJ17 wJ16 ||| fK84 wJ15 wJ14 ||| fK85 wJ14 wJ13 ||| fK87 wJ12 wJ11 ||| fK88 wJ11 wJ10 ||| fK90 wJ9 wJ8 ||| fK91 wJ8 wJ7 ||| fK93 wJ6 wJ5 ||| fK94 wJ5 wJ4 ||| fK96 wJ3 wJ2 ||| fK98 wJ1 wJ0 ||| fK99 wJ0 0)) from by
  dsimp [fK81,fK82,fK84,fK85,fK87,fK88,fK90,fK91,fK93,fK94,fK96,fK98,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK100 : Nat := (show Entry (keep (fK82 wJ18 wJ17 ||| fK84 wJ16 wJ15 ||| fK85 wJ15 wJ14 ||| fK87 wJ13 wJ12 ||| fK88 wJ12 wJ11 ||| fK90 wJ10 wJ9 ||| fK91 wJ9 wJ8 ||| fK93 wJ7 wJ6 ||| fK94 wJ6 wJ5 ||| fK96 wJ4 wJ3 ||| fK98 wJ2 wJ1 ||| fK99 wJ1 wJ0)) from by
  dsimp [fK82,fK84,fK85,fK87,fK88,fK90,fK91,fK93,fK94,fK96,fK98,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK101 : Nat := (show Entry (keep (fK82 0 wJ18 ||| fK84 wJ17 wJ16 ||| fK85 wJ16 wJ15 ||| fK87 wJ14 wJ13 ||| fK88 wJ13 wJ12 ||| fK90 wJ11 wJ10 ||| fK91 wJ10 wJ9 ||| fK93 wJ8 wJ7 ||| fK94 wJ7 wJ6 ||| fK96 wJ5 wJ4 ||| fK98 wJ3 wJ2 ||| fK99 wJ2 wJ1 ||| fK101 wJ0 0)) from by
  dsimp [fK101,fK82,fK84,fK85,fK87,fK88,fK90,fK91,fK93,fK94,fK96,fK98,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK102 : Nat := (show Entry (keep (fK84 wJ18 wJ17 ||| fK85 wJ17 wJ16 ||| fK87 wJ15 wJ14 ||| fK88 wJ14 wJ13 ||| fK90 wJ12 wJ11 ||| fK91 wJ11 wJ10 ||| fK93 wJ9 wJ8 ||| fK94 wJ8 wJ7 ||| fK96 wJ6 wJ5 ||| fK98 wJ4 wJ3 ||| fK99 wJ3 wJ2 ||| fK101 wJ1 wJ0)) from by
  dsimp [fK101,fK84,fK85,fK87,fK88,fK90,fK91,fK93,fK94,fK96,fK98,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK103 : Nat := (show Entry (keep (fK85 wJ18 wJ17 ||| fK87 wJ16 wJ15 ||| fK88 wJ15 wJ14 ||| fK90 wJ13 wJ12 ||| fK91 wJ12 wJ11 ||| fK93 wJ10 wJ9 ||| fK94 wJ9 wJ8 ||| fK96 wJ7 wJ6 ||| fK98 wJ5 wJ4 ||| fK99 wJ4 wJ3 ||| fK101 wJ2 wJ1 ||| fK103 wJ0 0)) from by
  dsimp [fK101,fK103,fK85,fK87,fK88,fK90,fK91,fK93,fK94,fK96,fK98,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK104 : Nat := (show Entry (keep (fK85 0 wJ18 ||| fK87 wJ17 wJ16 ||| fK88 wJ16 wJ15 ||| fK90 wJ14 wJ13 ||| fK91 wJ13 wJ12 ||| fK93 wJ11 wJ10 ||| fK94 wJ10 wJ9 ||| fK96 wJ8 wJ7 ||| fK98 wJ6 wJ5 ||| fK99 wJ5 wJ4 ||| fK101 wJ3 wJ2 ||| fK103 wJ1 wJ0 ||| fK104 wJ0 0)) from by
  dsimp [fK101,fK103,fK104,fK85,fK87,fK88,fK90,fK91,fK93,fK94,fK96,fK98,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK105 : Nat := (show Entry (keep (fK87 wJ18 wJ17 ||| fK88 wJ17 wJ16 ||| fK90 wJ15 wJ14 ||| fK91 wJ14 wJ13 ||| fK93 wJ12 wJ11 ||| fK94 wJ11 wJ10 ||| fK96 wJ9 wJ8 ||| fK98 wJ7 wJ6 ||| fK99 wJ6 wJ5 ||| fK101 wJ4 wJ3 ||| fK103 wJ2 wJ1 ||| fK104 wJ1 wJ0)) from by
  dsimp [fK101,fK103,fK104,fK87,fK88,fK90,fK91,fK93,fK94,fK96,fK98,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK106 : Nat := (show Entry (keep (fK88 wJ18 wJ17 ||| fK90 wJ16 wJ15 ||| fK91 wJ15 wJ14 ||| fK93 wJ13 wJ12 ||| fK94 wJ12 wJ11 ||| fK96 wJ10 wJ9 ||| fK98 wJ8 wJ7 ||| fK99 wJ7 wJ6 ||| fK101 wJ5 wJ4 ||| fK103 wJ3 wJ2 ||| fK104 wJ2 wJ1 ||| fK106 wJ0 0)) from by
  dsimp [fK101,fK103,fK104,fK106,fK88,fK90,fK91,fK93,fK94,fK96,fK98,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK107 : Nat := (show Entry (keep (fK88 0 wJ18 ||| fK90 wJ17 wJ16 ||| fK91 wJ16 wJ15 ||| fK93 wJ14 wJ13 ||| fK94 wJ13 wJ12 ||| fK96 wJ11 wJ10 ||| fK98 wJ9 wJ8 ||| fK99 wJ8 wJ7 ||| fK101 wJ6 wJ5 ||| fK103 wJ4 wJ3 ||| fK104 wJ3 wJ2 ||| fK106 wJ1 wJ0)) from by
  dsimp [fK101,fK103,fK104,fK106,fK88,fK90,fK91,fK93,fK94,fK96,fK98,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK108 : Nat := (show Entry (keep (fK90 wJ18 wJ17 ||| fK91 wJ17 wJ16 ||| fK93 wJ15 wJ14 ||| fK94 wJ14 wJ13 ||| fK96 wJ12 wJ11 ||| fK98 wJ10 wJ9 ||| fK99 wJ9 wJ8 ||| fK101 wJ7 wJ6 ||| fK103 wJ5 wJ4 ||| fK104 wJ4 wJ3 ||| fK106 wJ2 wJ1 ||| fK108 wJ0 0)) from by
  dsimp [fK101,fK103,fK104,fK106,fK108,fK90,fK91,fK93,fK94,fK96,fK98,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK109 : Nat := (show Entry (keep (fK91 wJ18 wJ17 ||| fK93 wJ16 wJ15 ||| fK94 wJ15 wJ14 ||| fK96 wJ13 wJ12 ||| fK98 wJ11 wJ10 ||| fK99 wJ10 wJ9 ||| fK101 wJ8 wJ7 ||| fK103 wJ6 wJ5 ||| fK104 wJ5 wJ4 ||| fK106 wJ3 wJ2 ||| fK108 wJ1 wJ0)) from by
  dsimp [fK101,fK103,fK104,fK106,fK108,fK91,fK93,fK94,fK96,fK98,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK110 : Nat := (show Entry (keep (fK91 0 wJ18 ||| fK93 wJ17 wJ16 ||| fK94 wJ16 wJ15 ||| fK96 wJ14 wJ13 ||| fK98 wJ12 wJ11 ||| fK99 wJ11 wJ10 ||| fK101 wJ9 wJ8 ||| fK103 wJ7 wJ6 ||| fK104 wJ6 wJ5 ||| fK106 wJ4 wJ3 ||| fK108 wJ2 wJ1 ||| fK110 wJ0 0)) from by
  dsimp [fK101,fK103,fK104,fK106,fK108,fK110,fK91,fK93,fK94,fK96,fK98,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK111 : Nat := (show Entry (keep (fK93 wJ18 wJ17 ||| fK94 wJ17 wJ16 ||| fK96 wJ15 wJ14 ||| fK98 wJ13 wJ12 ||| fK99 wJ12 wJ11 ||| fK101 wJ10 wJ9 ||| fK103 wJ8 wJ7 ||| fK104 wJ7 wJ6 ||| fK106 wJ5 wJ4 ||| fK108 wJ3 wJ2 ||| fK110 wJ1 wJ0 ||| fK111 wJ0 0)) from by
  dsimp [fK101,fK103,fK104,fK106,fK108,fK110,fK111,fK93,fK94,fK96,fK98,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK112 : Nat := (show Entry (keep (fK94 wJ18 wJ17 ||| fK96 wJ16 wJ15 ||| fK98 wJ14 wJ13 ||| fK99 wJ13 wJ12 ||| fK101 wJ11 wJ10 ||| fK103 wJ9 wJ8 ||| fK104 wJ8 wJ7 ||| fK106 wJ6 wJ5 ||| fK108 wJ4 wJ3 ||| fK110 wJ2 wJ1 ||| fK111 wJ1 wJ0)) from by
  dsimp [fK101,fK103,fK104,fK106,fK108,fK110,fK111,fK94,fK96,fK98,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK113 : Nat := (show Entry (keep (fK94 0 wJ18 ||| fK96 wJ17 wJ16 ||| fK98 wJ15 wJ14 ||| fK99 wJ14 wJ13 ||| fK101 wJ12 wJ11 ||| fK103 wJ10 wJ9 ||| fK104 wJ9 wJ8 ||| fK106 wJ7 wJ6 ||| fK108 wJ5 wJ4 ||| fK110 wJ3 wJ2 ||| fK111 wJ2 wJ1 ||| fK113 wJ0 0)) from by
  dsimp [fK101,fK103,fK104,fK106,fK108,fK110,fK111,fK113,fK94,fK96,fK98,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK114 : Nat := (show Entry (keep (fK96 wJ18 wJ17 ||| fK98 wJ16 wJ15 ||| fK99 wJ15 wJ14 ||| fK101 wJ13 wJ12 ||| fK103 wJ11 wJ10 ||| fK104 wJ10 wJ9 ||| fK106 wJ8 wJ7 ||| fK108 wJ6 wJ5 ||| fK110 wJ4 wJ3 ||| fK111 wJ3 wJ2 ||| fK113 wJ1 wJ0)) from by
  dsimp [fK101,fK103,fK104,fK106,fK108,fK110,fK111,fK113,fK96,fK98,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK115 : Nat := (show Entry (keep (fK98 wJ17 wJ16 ||| fK99 wJ16 wJ15 ||| fK101 wJ14 wJ13 ||| fK103 wJ12 wJ11 ||| fK104 wJ11 wJ10 ||| fK106 wJ9 wJ8 ||| fK108 wJ7 wJ6 ||| fK110 wJ5 wJ4 ||| fK111 wJ4 wJ3 ||| fK113 wJ2 wJ1 ||| fK115 wJ0 0)) from by
  dsimp [fK101,fK103,fK104,fK106,fK108,fK110,fK111,fK113,fK115,fK98,fK99,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK116 : Nat := (show Entry (keep (fK98 wJ18 wJ17 ||| fK99 wJ17 wJ16 ||| fK101 wJ15 wJ14 ||| fK103 wJ13 wJ12 ||| fK104 wJ12 wJ11 ||| fK106 wJ10 wJ9 ||| fK108 wJ8 wJ7 ||| fK110 wJ6 wJ5 ||| fK111 wJ5 wJ4 ||| fK113 wJ3 wJ2 ||| fK115 wJ1 wJ0)) from by
  dsimp [fK101,fK103,fK104,fK106,fK108,fK110,fK111,fK113,fK115,fK98,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK117 : Nat := (show Entry (keep (fK99 wJ18 wJ17 ||| fK101 wJ16 wJ15 ||| fK103 wJ14 wJ13 ||| fK104 wJ13 wJ12 ||| fK106 wJ11 wJ10 ||| fK108 wJ9 wJ8 ||| fK110 wJ7 wJ6 ||| fK111 wJ6 wJ5 ||| fK113 wJ4 wJ3 ||| fK115 wJ2 wJ1 ||| fK117 wJ0 0)) from by
  dsimp [fK101,fK103,fK104,fK106,fK108,fK110,fK111,fK113,fK115,fK117,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK118 : Nat := (show Entry (keep (fK99 0 wJ18 ||| fK101 wJ17 wJ16 ||| fK103 wJ15 wJ14 ||| fK104 wJ14 wJ13 ||| fK106 wJ12 wJ11 ||| fK108 wJ10 wJ9 ||| fK110 wJ8 wJ7 ||| fK111 wJ7 wJ6 ||| fK113 wJ5 wJ4 ||| fK115 wJ3 wJ2 ||| fK117 wJ1 wJ0)) from by
  dsimp [fK101,fK103,fK104,fK106,fK108,fK110,fK111,fK113,fK115,fK117,fK99,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK119 : Nat := (show Entry (keep (fK101 wJ18 wJ17 ||| fK103 wJ16 wJ15 ||| fK104 wJ15 wJ14 ||| fK106 wJ13 wJ12 ||| fK108 wJ11 wJ10 ||| fK110 wJ9 wJ8 ||| fK111 wJ8 wJ7 ||| fK113 wJ6 wJ5 ||| fK115 wJ4 wJ3 ||| fK117 wJ2 wJ1 ||| fK119 wJ0 0)) from by
  dsimp [fK101,fK103,fK104,fK106,fK108,fK110,fK111,fK113,fK115,fK117,fK119,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK120 : Nat := (show Entry (keep (fK103 wJ17 wJ16 ||| fK104 wJ16 wJ15 ||| fK106 wJ14 wJ13 ||| fK108 wJ12 wJ11 ||| fK110 wJ10 wJ9 ||| fK111 wJ9 wJ8 ||| fK113 wJ7 wJ6 ||| fK115 wJ5 wJ4 ||| fK117 wJ3 wJ2 ||| fK119 wJ1 wJ0)) from by
  dsimp [fK103,fK104,fK106,fK108,fK110,fK111,fK113,fK115,fK117,fK119,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK121 : Nat := (show Entry (keep (fK103 wJ18 wJ17 ||| fK104 wJ17 wJ16 ||| fK106 wJ15 wJ14 ||| fK108 wJ13 wJ12 ||| fK110 wJ11 wJ10 ||| fK111 wJ10 wJ9 ||| fK113 wJ8 wJ7 ||| fK115 wJ6 wJ5 ||| fK117 wJ4 wJ3 ||| fK119 wJ2 wJ1 ||| fK121 wJ0 0)) from by
  dsimp [fK103,fK104,fK106,fK108,fK110,fK111,fK113,fK115,fK117,fK119,fK121,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK122 : Nat := (show Entry (keep (fK104 wJ18 wJ17 ||| fK106 wJ16 wJ15 ||| fK108 wJ14 wJ13 ||| fK110 wJ12 wJ11 ||| fK111 wJ11 wJ10 ||| fK113 wJ9 wJ8 ||| fK115 wJ7 wJ6 ||| fK117 wJ5 wJ4 ||| fK119 wJ3 wJ2 ||| fK121 wJ1 wJ0)) from by
  dsimp [fK104,fK106,fK108,fK110,fK111,fK113,fK115,fK117,fK119,fK121,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK123 : Nat := (show Entry (keep (fK104 0 wJ18 ||| fK106 wJ17 wJ16 ||| fK108 wJ15 wJ14 ||| fK110 wJ13 wJ12 ||| fK111 wJ12 wJ11 ||| fK113 wJ10 wJ9 ||| fK115 wJ8 wJ7 ||| fK117 wJ6 wJ5 ||| fK119 wJ4 wJ3 ||| fK121 wJ2 wJ1 ||| fK123 wJ0 0)) from by
  dsimp [fK104,fK106,fK108,fK110,fK111,fK113,fK115,fK117,fK119,fK121,fK123,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK124 : Nat := (show Entry (keep (fK106 wJ18 wJ17 ||| fK108 wJ16 wJ15 ||| fK110 wJ14 wJ13 ||| fK111 wJ13 wJ12 ||| fK113 wJ11 wJ10 ||| fK115 wJ9 wJ8 ||| fK117 wJ7 wJ6 ||| fK119 wJ5 wJ4 ||| fK121 wJ3 wJ2 ||| fK123 wJ1 wJ0)) from by
  dsimp [fK106,fK108,fK110,fK111,fK113,fK115,fK117,fK119,fK121,fK123,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK125 : Nat := (show Entry (keep (fK106 0 wJ18 ||| fK108 wJ17 wJ16 ||| fK110 wJ15 wJ14 ||| fK111 wJ14 wJ13 ||| fK113 wJ12 wJ11 ||| fK115 wJ10 wJ9 ||| fK117 wJ8 wJ7 ||| fK119 wJ6 wJ5 ||| fK121 wJ4 wJ3 ||| fK123 wJ2 wJ1 ||| fK125 wJ0 0)) from by
  dsimp [fK106,fK108,fK110,fK111,fK113,fK115,fK117,fK119,fK121,fK123,fK125,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK126 : Nat := (show Entry (keep (fK108 wJ18 wJ17 ||| fK110 wJ16 wJ15 ||| fK111 wJ15 wJ14 ||| fK113 wJ13 wJ12 ||| fK115 wJ11 wJ10 ||| fK117 wJ9 wJ8 ||| fK119 wJ7 wJ6 ||| fK121 wJ5 wJ4 ||| fK123 wJ3 wJ2 ||| fK125 wJ1 wJ0)) from by
  dsimp [fK108,fK110,fK111,fK113,fK115,fK117,fK119,fK121,fK123,fK125,wJ18,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wK127 : Nat := (show Entry (keep (fK110 wJ17 wJ16 ||| fK111 wJ16 wJ15 ||| fK113 wJ14 wJ13 ||| fK115 wJ12 wJ11 ||| fK117 wJ10 wJ9 ||| fK119 wJ8 wJ7 ||| fK121 wJ6 wJ5 ||| fK123 wJ4 wJ3 ||| fK125 wJ2 wJ1 ||| fK127 wJ0 0)) from by
  dsimp [fK110,fK111,fK113,fK115,fK117,fK119,fK121,fK123,fK125,fK127,wJ17,wJ16,wJ15,wJ14,wJ13,wJ12,wJ11,wJ10,wJ9,wJ8,wJ7,wJ6,wJ5,wJ4,wJ3,wJ2,wJ1,wJ0,id,save,keep]
  exact save _).val
def rK : List Nat := [wK0,wK1,wK2,wK3,wK4,wK5,wK6,wK7,wK8,wK9,wK10,wK11,wK12,wK13,wK14,wK15,wK16,wK17,wK18,wK19,wK20,wK21,wK22,wK23,wK24,wK25,wK26,wK27,wK28,wK29,wK30,wK31,wK32,wK33,wK34,wK35,wK36,wK37,wK38,wK39,wK40,wK41,wK42,wK43,wK44,wK45,wK46,wK47,wK48,wK49,wK50,wK51,wK52,wK53,wK54,wK55,wK56,wK57,wK58,wK59,wK60,wK61,wK62,wK63,wK64,wK65,wK66,wK67,wK68,wK69,wK70,wK71,wK72,wK73,wK74,wK75,wK76,wK77,wK78,wK79,wK80,wK81,wK82,wK83,wK84,wK85,wK86,wK87,wK88,wK89,wK90,wK91,wK92,wK93,wK94,wK95,wK96,wK97,wK98,wK99,wK100,wK101,wK102,wK103,wK104,wK105,wK106,wK107,wK108,wK109,wK110,wK111,wK112,wK113,wK114,wK115,wK116,wK117,wK118,wK119,wK120,wK121,wK122,wK123,wK124,wK125,wK126,wK127]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tK : Segment 33554432 rJ m0 rK 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hK : Holds 33554432 128 [m0,m4,m7,m10,m13,m11,m9,m12,m8,m16] rK := stage _ _ (by decide) _ _ _ _ hJ tK
#print axioms hK
def fL0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 64) ||| (a <<< 4096) ||| (a <<< 262144) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554368) ||| (b >>> 33550336) ||| (b >>> 33292288) ||| (b >>> 16777216)
def wL0 : Nat := (show Entry (keep (fL0 wK0 0)) from by
  dsimp [fL0,wK0,id,save,keep]
  exact save _).val
def wL1 : Nat := (show Entry (keep (fL0 wK1 wK0)) from by
  dsimp [fL0,wK1,wK0,id,save,keep]
  exact save _).val
def wL2 : Nat := (show Entry (keep (fL0 wK2 wK1)) from by
  dsimp [fL0,wK2,wK1,id,save,keep]
  exact save _).val
def wL3 : Nat := (show Entry (keep (fL0 wK3 wK2)) from by
  dsimp [fL0,wK3,wK2,id,save,keep]
  exact save _).val
def wL4 : Nat := (show Entry (keep (fL0 wK4 wK3)) from by
  dsimp [fL0,wK4,wK3,id,save,keep]
  exact save _).val
def wL5 : Nat := (show Entry (keep (fL0 wK5 wK4)) from by
  dsimp [fL0,wK5,wK4,id,save,keep]
  exact save _).val
def wL6 : Nat := (show Entry (keep (fL0 wK6 wK5)) from by
  dsimp [fL0,wK6,wK5,id,save,keep]
  exact save _).val
def wL7 : Nat := (show Entry (keep (fL0 wK7 wK6)) from by
  dsimp [fL0,wK7,wK6,id,save,keep]
  exact save _).val
def wL8 : Nat := (show Entry (keep (fL0 wK8 wK7)) from by
  dsimp [fL0,wK8,wK7,id,save,keep]
  exact save _).val
def wL9 : Nat := (show Entry (keep (fL0 wK9 wK8)) from by
  dsimp [fL0,wK9,wK8,id,save,keep]
  exact save _).val
def wL10 : Nat := (show Entry (keep (fL0 wK10 wK9)) from by
  dsimp [fL0,wK10,wK9,id,save,keep]
  exact save _).val
def wL11 : Nat := (show Entry (keep (fL0 wK11 wK10)) from by
  dsimp [fL0,wK11,wK10,id,save,keep]
  exact save _).val
def wL12 : Nat := (show Entry (keep (fL0 wK12 wK11)) from by
  dsimp [fL0,wK12,wK11,id,save,keep]
  exact save _).val
def wL13 : Nat := (show Entry (keep (fL0 wK13 wK12)) from by
  dsimp [fL0,wK13,wK12,id,save,keep]
  exact save _).val
def wL14 : Nat := (show Entry (keep (fL0 wK14 wK13)) from by
  dsimp [fL0,wK14,wK13,id,save,keep]
  exact save _).val
def wL15 : Nat := (show Entry (keep (fL0 wK15 wK14)) from by
  dsimp [fL0,wK15,wK14,id,save,keep]
  exact save _).val
def wL16 : Nat := (show Entry (keep (fL0 wK16 wK15)) from by
  dsimp [fL0,wK16,wK15,id,save,keep]
  exact save _).val
def wL17 : Nat := (show Entry (keep (fL0 wK17 wK16)) from by
  dsimp [fL0,wK17,wK16,id,save,keep]
  exact save _).val
def wL18 : Nat := (show Entry (keep (fL0 wK18 wK17)) from by
  dsimp [fL0,wK18,wK17,id,save,keep]
  exact save _).val
def wL19 : Nat := (show Entry (keep (fL0 wK19 wK18)) from by
  dsimp [fL0,wK19,wK18,id,save,keep]
  exact save _).val
def wL20 : Nat := (show Entry (keep (fL0 wK20 wK19)) from by
  dsimp [fL0,wK20,wK19,id,save,keep]
  exact save _).val
def wL21 : Nat := (show Entry (keep (fL0 wK21 wK20)) from by
  dsimp [fL0,wK21,wK20,id,save,keep]
  exact save _).val
def wL22 : Nat := (show Entry (keep (fL0 wK22 wK21)) from by
  dsimp [fL0,wK22,wK21,id,save,keep]
  exact save _).val
def wL23 : Nat := (show Entry (keep (fL0 wK23 wK22)) from by
  dsimp [fL0,wK23,wK22,id,save,keep]
  exact save _).val
def wL24 : Nat := (show Entry (keep (fL0 wK24 wK23)) from by
  dsimp [fL0,wK24,wK23,id,save,keep]
  exact save _).val
def wL25 : Nat := (show Entry (keep (fL0 wK25 wK24)) from by
  dsimp [fL0,wK25,wK24,id,save,keep]
  exact save _).val
def wL26 : Nat := (show Entry (keep (fL0 wK26 wK25)) from by
  dsimp [fL0,wK26,wK25,id,save,keep]
  exact save _).val
def wL27 : Nat := (show Entry (keep (fL0 wK27 wK26)) from by
  dsimp [fL0,wK27,wK26,id,save,keep]
  exact save _).val
def wL28 : Nat := (show Entry (keep (fL0 wK28 wK27)) from by
  dsimp [fL0,wK28,wK27,id,save,keep]
  exact save _).val
def wL29 : Nat := (show Entry (keep (fL0 wK29 wK28)) from by
  dsimp [fL0,wK29,wK28,id,save,keep]
  exact save _).val
def wL30 : Nat := (show Entry (keep (fL0 wK30 wK29)) from by
  dsimp [fL0,wK30,wK29,id,save,keep]
  exact save _).val
def wL31 : Nat := (show Entry (keep (fL0 wK31 wK30)) from by
  dsimp [fL0,wK31,wK30,id,save,keep]
  exact save _).val
def wL32 : Nat := (show Entry (keep (fL0 wK32 wK31 ||| wK0)) from by
  dsimp [fL0,wK32,wK31,wK0,id,save,keep]
  exact save _).val
def wL33 : Nat := (show Entry (keep (fL0 wK33 wK32 ||| wK1)) from by
  dsimp [fL0,wK33,wK32,wK1,id,save,keep]
  exact save _).val
def wL34 : Nat := (show Entry (keep (fL0 wK34 wK33 ||| wK2)) from by
  dsimp [fL0,wK34,wK33,wK2,id,save,keep]
  exact save _).val
def wL35 : Nat := (show Entry (keep (fL0 wK35 wK34 ||| wK3)) from by
  dsimp [fL0,wK35,wK34,wK3,id,save,keep]
  exact save _).val
def wL36 : Nat := (show Entry (keep (fL0 wK36 wK35 ||| wK4)) from by
  dsimp [fL0,wK36,wK35,wK4,id,save,keep]
  exact save _).val
def wL37 : Nat := (show Entry (keep (fL0 wK37 wK36 ||| wK5)) from by
  dsimp [fL0,wK37,wK36,wK5,id,save,keep]
  exact save _).val
def wL38 : Nat := (show Entry (keep (fL0 wK38 wK37 ||| wK6)) from by
  dsimp [fL0,wK38,wK37,wK6,id,save,keep]
  exact save _).val
def wL39 : Nat := (show Entry (keep (fL0 wK39 wK38 ||| wK7)) from by
  dsimp [fL0,wK39,wK38,wK7,id,save,keep]
  exact save _).val
def wL40 : Nat := (show Entry (keep (fL0 wK40 wK39 ||| wK8)) from by
  dsimp [fL0,wK40,wK39,wK8,id,save,keep]
  exact save _).val
def wL41 : Nat := (show Entry (keep (fL0 wK41 wK40 ||| wK9)) from by
  dsimp [fL0,wK41,wK40,wK9,id,save,keep]
  exact save _).val
def wL42 : Nat := (show Entry (keep (fL0 wK42 wK41 ||| wK10)) from by
  dsimp [fL0,wK42,wK41,wK10,id,save,keep]
  exact save _).val
def wL43 : Nat := (show Entry (keep (fL0 wK43 wK42 ||| wK11)) from by
  dsimp [fL0,wK43,wK42,wK11,id,save,keep]
  exact save _).val
def wL44 : Nat := (show Entry (keep (fL0 wK44 wK43 ||| wK12)) from by
  dsimp [fL0,wK44,wK43,wK12,id,save,keep]
  exact save _).val
def wL45 : Nat := (show Entry (keep (fL0 wK45 wK44 ||| wK13)) from by
  dsimp [fL0,wK45,wK44,wK13,id,save,keep]
  exact save _).val
def wL46 : Nat := (show Entry (keep (fL0 wK46 wK45 ||| wK14)) from by
  dsimp [fL0,wK46,wK45,wK14,id,save,keep]
  exact save _).val
def wL47 : Nat := (show Entry (keep (fL0 wK47 wK46 ||| wK15)) from by
  dsimp [fL0,wK47,wK46,wK15,id,save,keep]
  exact save _).val
def wL48 : Nat := (show Entry (keep (fL0 wK48 wK47 ||| wK16)) from by
  dsimp [fL0,wK48,wK47,wK16,id,save,keep]
  exact save _).val
def wL49 : Nat := (show Entry (keep (fL0 wK49 wK48 ||| wK17)) from by
  dsimp [fL0,wK49,wK48,wK17,id,save,keep]
  exact save _).val
def wL50 : Nat := (show Entry (keep (fL0 wK50 wK49 ||| wK18)) from by
  dsimp [fL0,wK50,wK49,wK18,id,save,keep]
  exact save _).val
def wL51 : Nat := (show Entry (keep (fL0 wK51 wK50 ||| wK19)) from by
  dsimp [fL0,wK51,wK50,wK19,id,save,keep]
  exact save _).val
def wL52 : Nat := (show Entry (keep (fL0 wK52 wK51 ||| wK20)) from by
  dsimp [fL0,wK52,wK51,wK20,id,save,keep]
  exact save _).val
def wL53 : Nat := (show Entry (keep (fL0 wK53 wK52 ||| wK21)) from by
  dsimp [fL0,wK53,wK52,wK21,id,save,keep]
  exact save _).val
def wL54 : Nat := (show Entry (keep (fL0 wK54 wK53 ||| wK22)) from by
  dsimp [fL0,wK54,wK53,wK22,id,save,keep]
  exact save _).val
def wL55 : Nat := (show Entry (keep (fL0 wK55 wK54 ||| wK23)) from by
  dsimp [fL0,wK55,wK54,wK23,id,save,keep]
  exact save _).val
def wL56 : Nat := (show Entry (keep (fL0 wK56 wK55 ||| wK24)) from by
  dsimp [fL0,wK56,wK55,wK24,id,save,keep]
  exact save _).val
def wL57 : Nat := (show Entry (keep (fL0 wK57 wK56 ||| wK25)) from by
  dsimp [fL0,wK57,wK56,wK25,id,save,keep]
  exact save _).val
def wL58 : Nat := (show Entry (keep (fL0 wK58 wK57 ||| wK26)) from by
  dsimp [fL0,wK58,wK57,wK26,id,save,keep]
  exact save _).val
def wL59 : Nat := (show Entry (keep (fL0 wK59 wK58 ||| wK27)) from by
  dsimp [fL0,wK59,wK58,wK27,id,save,keep]
  exact save _).val
def wL60 : Nat := (show Entry (keep (fL0 wK60 wK59 ||| wK28)) from by
  dsimp [fL0,wK60,wK59,wK28,id,save,keep]
  exact save _).val
def wL61 : Nat := (show Entry (keep (fL0 wK61 wK60 ||| wK29)) from by
  dsimp [fL0,wK61,wK60,wK29,id,save,keep]
  exact save _).val
def wL62 : Nat := (show Entry (keep (fL0 wK62 wK61 ||| wK30)) from by
  dsimp [fL0,wK62,wK61,wK30,id,save,keep]
  exact save _).val
def wL63 : Nat := (show Entry (keep (fL0 wK63 wK62 ||| wK31)) from by
  dsimp [fL0,wK63,wK62,wK31,id,save,keep]
  exact save _).val
def wL64 : Nat := (show Entry (keep (fL0 wK64 wK63 ||| wK32)) from by
  dsimp [fL0,wK64,wK63,wK32,id,save,keep]
  exact save _).val
def wL65 : Nat := (show Entry (keep (fL0 wK65 wK64 ||| wK33)) from by
  dsimp [fL0,wK65,wK64,wK33,id,save,keep]
  exact save _).val
def wL66 : Nat := (show Entry (keep (fL0 wK66 wK65 ||| wK34)) from by
  dsimp [fL0,wK66,wK65,wK34,id,save,keep]
  exact save _).val
def wL67 : Nat := (show Entry (keep (fL0 wK67 wK66 ||| wK35)) from by
  dsimp [fL0,wK67,wK66,wK35,id,save,keep]
  exact save _).val
def wL68 : Nat := (show Entry (keep (fL0 wK68 wK67 ||| wK36)) from by
  dsimp [fL0,wK68,wK67,wK36,id,save,keep]
  exact save _).val
def wL69 : Nat := (show Entry (keep (fL0 wK69 wK68 ||| wK37)) from by
  dsimp [fL0,wK69,wK68,wK37,id,save,keep]
  exact save _).val
def wL70 : Nat := (show Entry (keep (fL0 wK70 wK69 ||| wK38)) from by
  dsimp [fL0,wK70,wK69,wK38,id,save,keep]
  exact save _).val
def wL71 : Nat := (show Entry (keep (fL0 wK71 wK70 ||| wK39)) from by
  dsimp [fL0,wK71,wK70,wK39,id,save,keep]
  exact save _).val
def wL72 : Nat := (show Entry (keep (fL0 wK72 wK71 ||| wK40)) from by
  dsimp [fL0,wK72,wK71,wK40,id,save,keep]
  exact save _).val
def wL73 : Nat := (show Entry (keep (fL0 wK73 wK72 ||| wK41)) from by
  dsimp [fL0,wK73,wK72,wK41,id,save,keep]
  exact save _).val
def wL74 : Nat := (show Entry (keep (fL0 wK74 wK73 ||| wK42)) from by
  dsimp [fL0,wK74,wK73,wK42,id,save,keep]
  exact save _).val
def wL75 : Nat := (show Entry (keep (fL0 wK75 wK74 ||| wK43)) from by
  dsimp [fL0,wK75,wK74,wK43,id,save,keep]
  exact save _).val
def wL76 : Nat := (show Entry (keep (fL0 wK76 wK75 ||| wK44)) from by
  dsimp [fL0,wK76,wK75,wK44,id,save,keep]
  exact save _).val
def wL77 : Nat := (show Entry (keep (fL0 wK77 wK76 ||| wK45)) from by
  dsimp [fL0,wK77,wK76,wK45,id,save,keep]
  exact save _).val
def wL78 : Nat := (show Entry (keep (fL0 wK78 wK77 ||| wK46)) from by
  dsimp [fL0,wK78,wK77,wK46,id,save,keep]
  exact save _).val
def wL79 : Nat := (show Entry (keep (fL0 wK79 wK78 ||| wK47)) from by
  dsimp [fL0,wK79,wK78,wK47,id,save,keep]
  exact save _).val
def wL80 : Nat := (show Entry (keep (fL0 wK80 wK79 ||| wK48)) from by
  dsimp [fL0,wK80,wK79,wK48,id,save,keep]
  exact save _).val
def wL81 : Nat := (show Entry (keep (fL0 wK81 wK80 ||| wK49)) from by
  dsimp [fL0,wK81,wK80,wK49,id,save,keep]
  exact save _).val
def wL82 : Nat := (show Entry (keep (fL0 wK82 wK81 ||| wK50)) from by
  dsimp [fL0,wK82,wK81,wK50,id,save,keep]
  exact save _).val
def wL83 : Nat := (show Entry (keep (fL0 wK83 wK82 ||| wK51)) from by
  dsimp [fL0,wK83,wK82,wK51,id,save,keep]
  exact save _).val
def wL84 : Nat := (show Entry (keep (fL0 wK84 wK83 ||| wK52)) from by
  dsimp [fL0,wK84,wK83,wK52,id,save,keep]
  exact save _).val
def wL85 : Nat := (show Entry (keep (fL0 wK85 wK84 ||| wK53)) from by
  dsimp [fL0,wK85,wK84,wK53,id,save,keep]
  exact save _).val
def wL86 : Nat := (show Entry (keep (fL0 wK86 wK85 ||| wK54)) from by
  dsimp [fL0,wK86,wK85,wK54,id,save,keep]
  exact save _).val
def wL87 : Nat := (show Entry (keep (fL0 wK87 wK86 ||| wK55)) from by
  dsimp [fL0,wK87,wK86,wK55,id,save,keep]
  exact save _).val
def wL88 : Nat := (show Entry (keep (fL0 wK88 wK87 ||| wK56)) from by
  dsimp [fL0,wK88,wK87,wK56,id,save,keep]
  exact save _).val
def wL89 : Nat := (show Entry (keep (fL0 wK89 wK88 ||| wK57)) from by
  dsimp [fL0,wK89,wK88,wK57,id,save,keep]
  exact save _).val
def wL90 : Nat := (show Entry (keep (fL0 wK90 wK89 ||| wK58)) from by
  dsimp [fL0,wK90,wK89,wK58,id,save,keep]
  exact save _).val
def wL91 : Nat := (show Entry (keep (fL0 wK91 wK90 ||| wK59)) from by
  dsimp [fL0,wK91,wK90,wK59,id,save,keep]
  exact save _).val
def wL92 : Nat := (show Entry (keep (fL0 wK92 wK91 ||| wK60)) from by
  dsimp [fL0,wK92,wK91,wK60,id,save,keep]
  exact save _).val
def wL93 : Nat := (show Entry (keep (fL0 wK93 wK92 ||| wK61)) from by
  dsimp [fL0,wK93,wK92,wK61,id,save,keep]
  exact save _).val
def wL94 : Nat := (show Entry (keep (fL0 wK94 wK93 ||| wK62)) from by
  dsimp [fL0,wK94,wK93,wK62,id,save,keep]
  exact save _).val
def wL95 : Nat := (show Entry (keep (fL0 wK95 wK94 ||| wK63)) from by
  dsimp [fL0,wK95,wK94,wK63,id,save,keep]
  exact save _).val
def wL96 : Nat := (show Entry (keep (fL0 wK96 wK95 ||| wK64)) from by
  dsimp [fL0,wK96,wK95,wK64,id,save,keep]
  exact save _).val
def wL97 : Nat := (show Entry (keep (fL0 wK97 wK96 ||| wK65)) from by
  dsimp [fL0,wK97,wK96,wK65,id,save,keep]
  exact save _).val
def wL98 : Nat := (show Entry (keep (fL0 wK98 wK97 ||| wK66)) from by
  dsimp [fL0,wK98,wK97,wK66,id,save,keep]
  exact save _).val
def wL99 : Nat := (show Entry (keep (fL0 wK99 wK98 ||| wK67)) from by
  dsimp [fL0,wK99,wK98,wK67,id,save,keep]
  exact save _).val
def wL100 : Nat := (show Entry (keep (fL0 wK100 wK99 ||| wK68)) from by
  dsimp [fL0,wK100,wK99,wK68,id,save,keep]
  exact save _).val
def wL101 : Nat := (show Entry (keep (fL0 wK101 wK100 ||| wK69)) from by
  dsimp [fL0,wK101,wK100,wK69,id,save,keep]
  exact save _).val
def wL102 : Nat := (show Entry (keep (fL0 wK102 wK101 ||| wK70)) from by
  dsimp [fL0,wK102,wK101,wK70,id,save,keep]
  exact save _).val
def wL103 : Nat := (show Entry (keep (fL0 wK103 wK102 ||| wK71)) from by
  dsimp [fL0,wK103,wK102,wK71,id,save,keep]
  exact save _).val
def wL104 : Nat := (show Entry (keep (fL0 wK104 wK103 ||| wK72)) from by
  dsimp [fL0,wK104,wK103,wK72,id,save,keep]
  exact save _).val
def wL105 : Nat := (show Entry (keep (fL0 wK105 wK104 ||| wK73)) from by
  dsimp [fL0,wK105,wK104,wK73,id,save,keep]
  exact save _).val
def wL106 : Nat := (show Entry (keep (fL0 wK106 wK105 ||| wK74)) from by
  dsimp [fL0,wK106,wK105,wK74,id,save,keep]
  exact save _).val
def wL107 : Nat := (show Entry (keep (fL0 wK107 wK106 ||| wK75)) from by
  dsimp [fL0,wK107,wK106,wK75,id,save,keep]
  exact save _).val
def wL108 : Nat := (show Entry (keep (fL0 wK108 wK107 ||| wK76)) from by
  dsimp [fL0,wK108,wK107,wK76,id,save,keep]
  exact save _).val
def wL109 : Nat := (show Entry (keep (fL0 wK109 wK108 ||| wK77)) from by
  dsimp [fL0,wK109,wK108,wK77,id,save,keep]
  exact save _).val
def wL110 : Nat := (show Entry (keep (fL0 wK110 wK109 ||| wK78)) from by
  dsimp [fL0,wK110,wK109,wK78,id,save,keep]
  exact save _).val
def wL111 : Nat := (show Entry (keep (fL0 wK111 wK110 ||| wK79)) from by
  dsimp [fL0,wK111,wK110,wK79,id,save,keep]
  exact save _).val
def wL112 : Nat := (show Entry (keep (fL0 wK112 wK111 ||| wK80)) from by
  dsimp [fL0,wK112,wK111,wK80,id,save,keep]
  exact save _).val
def wL113 : Nat := (show Entry (keep (fL0 wK113 wK112 ||| wK81)) from by
  dsimp [fL0,wK113,wK112,wK81,id,save,keep]
  exact save _).val
def wL114 : Nat := (show Entry (keep (fL0 wK114 wK113 ||| wK82)) from by
  dsimp [fL0,wK114,wK113,wK82,id,save,keep]
  exact save _).val
def wL115 : Nat := (show Entry (keep (fL0 wK115 wK114 ||| wK83)) from by
  dsimp [fL0,wK115,wK114,wK83,id,save,keep]
  exact save _).val
def wL116 : Nat := (show Entry (keep (fL0 wK116 wK115 ||| wK84)) from by
  dsimp [fL0,wK116,wK115,wK84,id,save,keep]
  exact save _).val
def wL117 : Nat := (show Entry (keep (fL0 wK117 wK116 ||| wK85)) from by
  dsimp [fL0,wK117,wK116,wK85,id,save,keep]
  exact save _).val
def wL118 : Nat := (show Entry (keep (fL0 wK118 wK117 ||| wK86)) from by
  dsimp [fL0,wK118,wK117,wK86,id,save,keep]
  exact save _).val
def wL119 : Nat := (show Entry (keep (fL0 wK119 wK118 ||| wK87)) from by
  dsimp [fL0,wK119,wK118,wK87,id,save,keep]
  exact save _).val
def wL120 : Nat := (show Entry (keep (fL0 wK120 wK119 ||| wK88)) from by
  dsimp [fL0,wK120,wK119,wK88,id,save,keep]
  exact save _).val
def wL121 : Nat := (show Entry (keep (fL0 wK121 wK120 ||| wK89)) from by
  dsimp [fL0,wK121,wK120,wK89,id,save,keep]
  exact save _).val
def wL122 : Nat := (show Entry (keep (fL0 wK122 wK121 ||| wK90)) from by
  dsimp [fL0,wK122,wK121,wK90,id,save,keep]
  exact save _).val
def wL123 : Nat := (show Entry (keep (fL0 wK123 wK122 ||| wK91)) from by
  dsimp [fL0,wK123,wK122,wK91,id,save,keep]
  exact save _).val
def wL124 : Nat := (show Entry (keep (fL0 wK124 wK123 ||| wK92)) from by
  dsimp [fL0,wK124,wK123,wK92,id,save,keep]
  exact save _).val
def wL125 : Nat := (show Entry (keep (fL0 wK125 wK124 ||| wK93)) from by
  dsimp [fL0,wK125,wK124,wK93,id,save,keep]
  exact save _).val
def wL126 : Nat := (show Entry (keep (fL0 wK126 wK125 ||| wK94)) from by
  dsimp [fL0,wK126,wK125,wK94,id,save,keep]
  exact save _).val
def wL127 : Nat := (show Entry (keep (fL0 wK127 wK126 ||| wK95)) from by
  dsimp [fL0,wK127,wK126,wK95,id,save,keep]
  exact save _).val
def rL : List Nat := [wL0,wL1,wL2,wL3,wL4,wL5,wL6,wL7,wL8,wL9,wL10,wL11,wL12,wL13,wL14,wL15,wL16,wL17,wL18,wL19,wL20,wL21,wL22,wL23,wL24,wL25,wL26,wL27,wL28,wL29,wL30,wL31,wL32,wL33,wL34,wL35,wL36,wL37,wL38,wL39,wL40,wL41,wL42,wL43,wL44,wL45,wL46,wL47,wL48,wL49,wL50,wL51,wL52,wL53,wL54,wL55,wL56,wL57,wL58,wL59,wL60,wL61,wL62,wL63,wL64,wL65,wL66,wL67,wL68,wL69,wL70,wL71,wL72,wL73,wL74,wL75,wL76,wL77,wL78,wL79,wL80,wL81,wL82,wL83,wL84,wL85,wL86,wL87,wL88,wL89,wL90,wL91,wL92,wL93,wL94,wL95,wL96,wL97,wL98,wL99,wL100,wL101,wL102,wL103,wL104,wL105,wL106,wL107,wL108,wL109,wL110,wL111,wL112,wL113,wL114,wL115,wL116,wL117,wL118,wL119,wL120,wL121,wL122,wL123,wL124,wL125,wL126,wL127]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tL : Segment 33554432 rK m6 rL 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hL : Holds 33554432 128 [m6,m0,m4,m7,m10,m13,m11,m9,m12,m8,m16] rL := stage _ _ (by decide) _ _ _ _ hK tL
#print axioms hL
def fM0 (a b : Nat) := a ||| (a <<< 2) ||| (a <<< 64) ||| (a <<< 2048) ||| (a <<< 65536) ||| (a <<< 2097152) ||| (b >>> 33554430) ||| (b >>> 33554368) ||| (b >>> 33552384) ||| (b >>> 33488896) ||| (b >>> 31457280)
def wM0 : Nat := (show Entry (keep (fM0 wL0 0)) from by
  dsimp [fM0,wL0,id,save,keep]
  exact save _).val
def wM1 : Nat := (show Entry (keep (fM0 wL1 wL0)) from by
  dsimp [fM0,wL1,wL0,id,save,keep]
  exact save _).val
def wM2 : Nat := (show Entry (keep (fM0 wL2 wL1 ||| wL0)) from by
  dsimp [fM0,wL2,wL1,wL0,id,save,keep]
  exact save _).val
def wM3 : Nat := (show Entry (keep (fM0 wL3 wL2 ||| wL1)) from by
  dsimp [fM0,wL3,wL2,wL1,id,save,keep]
  exact save _).val
def wM4 : Nat := (show Entry (keep (fM0 wL4 wL3 ||| wL2)) from by
  dsimp [fM0,wL4,wL3,wL2,id,save,keep]
  exact save _).val
def wM5 : Nat := (show Entry (keep (fM0 wL5 wL4 ||| wL3)) from by
  dsimp [fM0,wL5,wL4,wL3,id,save,keep]
  exact save _).val
def wM6 : Nat := (show Entry (keep (fM0 wL6 wL5 ||| wL4)) from by
  dsimp [fM0,wL6,wL5,wL4,id,save,keep]
  exact save _).val
def wM7 : Nat := (show Entry (keep (fM0 wL7 wL6 ||| wL5)) from by
  dsimp [fM0,wL7,wL6,wL5,id,save,keep]
  exact save _).val
def wM8 : Nat := (show Entry (keep (fM0 wL8 wL7 ||| wL6)) from by
  dsimp [fM0,wL8,wL7,wL6,id,save,keep]
  exact save _).val
def wM9 : Nat := (show Entry (keep (fM0 wL9 wL8 ||| wL7)) from by
  dsimp [fM0,wL9,wL8,wL7,id,save,keep]
  exact save _).val
def wM10 : Nat := (show Entry (keep (fM0 wL10 wL9 ||| wL8)) from by
  dsimp [fM0,wL10,wL9,wL8,id,save,keep]
  exact save _).val
def wM11 : Nat := (show Entry (keep (fM0 wL11 wL10 ||| wL9)) from by
  dsimp [fM0,wL11,wL10,wL9,id,save,keep]
  exact save _).val
def wM12 : Nat := (show Entry (keep (fM0 wL12 wL11 ||| wL10)) from by
  dsimp [fM0,wL12,wL11,wL10,id,save,keep]
  exact save _).val
def wM13 : Nat := (show Entry (keep (fM0 wL13 wL12 ||| wL11)) from by
  dsimp [fM0,wL13,wL12,wL11,id,save,keep]
  exact save _).val
def wM14 : Nat := (show Entry (keep (fM0 wL14 wL13 ||| wL12)) from by
  dsimp [fM0,wL14,wL13,wL12,id,save,keep]
  exact save _).val
def wM15 : Nat := (show Entry (keep (fM0 wL15 wL14 ||| wL13)) from by
  dsimp [fM0,wL15,wL14,wL13,id,save,keep]
  exact save _).val
def wM16 : Nat := (show Entry (keep (fM0 wL16 wL15 ||| wL14)) from by
  dsimp [fM0,wL16,wL15,wL14,id,save,keep]
  exact save _).val
def wM17 : Nat := (show Entry (keep (fM0 wL17 wL16 ||| wL15)) from by
  dsimp [fM0,wL17,wL16,wL15,id,save,keep]
  exact save _).val
def wM18 : Nat := (show Entry (keep (fM0 wL18 wL17 ||| wL16)) from by
  dsimp [fM0,wL18,wL17,wL16,id,save,keep]
  exact save _).val
def wM19 : Nat := (show Entry (keep (fM0 wL19 wL18 ||| wL17)) from by
  dsimp [fM0,wL19,wL18,wL17,id,save,keep]
  exact save _).val
def wM20 : Nat := (show Entry (keep (fM0 wL20 wL19 ||| wL18)) from by
  dsimp [fM0,wL20,wL19,wL18,id,save,keep]
  exact save _).val
def wM21 : Nat := (show Entry (keep (fM0 wL21 wL20 ||| wL19)) from by
  dsimp [fM0,wL21,wL20,wL19,id,save,keep]
  exact save _).val
def wM22 : Nat := (show Entry (keep (fM0 wL22 wL21 ||| wL20)) from by
  dsimp [fM0,wL22,wL21,wL20,id,save,keep]
  exact save _).val
def wM23 : Nat := (show Entry (keep (fM0 wL23 wL22 ||| wL21)) from by
  dsimp [fM0,wL23,wL22,wL21,id,save,keep]
  exact save _).val
def wM24 : Nat := (show Entry (keep (fM0 wL24 wL23 ||| wL22)) from by
  dsimp [fM0,wL24,wL23,wL22,id,save,keep]
  exact save _).val
def wM25 : Nat := (show Entry (keep (fM0 wL25 wL24 ||| wL23)) from by
  dsimp [fM0,wL25,wL24,wL23,id,save,keep]
  exact save _).val
def wM26 : Nat := (show Entry (keep (fM0 wL26 wL25 ||| wL24)) from by
  dsimp [fM0,wL26,wL25,wL24,id,save,keep]
  exact save _).val
def wM27 : Nat := (show Entry (keep (fM0 wL27 wL26 ||| wL25)) from by
  dsimp [fM0,wL27,wL26,wL25,id,save,keep]
  exact save _).val
def wM28 : Nat := (show Entry (keep (fM0 wL28 wL27 ||| wL26)) from by
  dsimp [fM0,wL28,wL27,wL26,id,save,keep]
  exact save _).val
def wM29 : Nat := (show Entry (keep (fM0 wL29 wL28 ||| wL27)) from by
  dsimp [fM0,wL29,wL28,wL27,id,save,keep]
  exact save _).val
def wM30 : Nat := (show Entry (keep (fM0 wL30 wL29 ||| wL28)) from by
  dsimp [fM0,wL30,wL29,wL28,id,save,keep]
  exact save _).val
def wM31 : Nat := (show Entry (keep (fM0 wL31 wL30 ||| wL29)) from by
  dsimp [fM0,wL31,wL30,wL29,id,save,keep]
  exact save _).val
def wM32 : Nat := (show Entry (keep (fM0 wL32 wL31 ||| wL30)) from by
  dsimp [fM0,wL32,wL31,wL30,id,save,keep]
  exact save _).val
def wM33 : Nat := (show Entry (keep (fM0 wL33 wL32 ||| wL31)) from by
  dsimp [fM0,wL33,wL32,wL31,id,save,keep]
  exact save _).val
def wM34 : Nat := (show Entry (keep (fM0 wL34 wL33 ||| wL32)) from by
  dsimp [fM0,wL34,wL33,wL32,id,save,keep]
  exact save _).val
def wM35 : Nat := (show Entry (keep (fM0 wL35 wL34 ||| wL33)) from by
  dsimp [fM0,wL35,wL34,wL33,id,save,keep]
  exact save _).val
def wM36 : Nat := (show Entry (keep (fM0 wL36 wL35 ||| wL34)) from by
  dsimp [fM0,wL36,wL35,wL34,id,save,keep]
  exact save _).val
def wM37 : Nat := (show Entry (keep (fM0 wL37 wL36 ||| wL35)) from by
  dsimp [fM0,wL37,wL36,wL35,id,save,keep]
  exact save _).val
def wM38 : Nat := (show Entry (keep (fM0 wL38 wL37 ||| wL36)) from by
  dsimp [fM0,wL38,wL37,wL36,id,save,keep]
  exact save _).val
def wM39 : Nat := (show Entry (keep (fM0 wL39 wL38 ||| wL37)) from by
  dsimp [fM0,wL39,wL38,wL37,id,save,keep]
  exact save _).val
def wM40 : Nat := (show Entry (keep (fM0 wL40 wL39 ||| wL38)) from by
  dsimp [fM0,wL40,wL39,wL38,id,save,keep]
  exact save _).val
def wM41 : Nat := (show Entry (keep (fM0 wL41 wL40 ||| wL39)) from by
  dsimp [fM0,wL41,wL40,wL39,id,save,keep]
  exact save _).val
def wM42 : Nat := (show Entry (keep (fM0 wL42 wL41 ||| wL40)) from by
  dsimp [fM0,wL42,wL41,wL40,id,save,keep]
  exact save _).val
def wM43 : Nat := (show Entry (keep (fM0 wL43 wL42 ||| wL41)) from by
  dsimp [fM0,wL43,wL42,wL41,id,save,keep]
  exact save _).val
def wM44 : Nat := (show Entry (keep (fM0 wL44 wL43 ||| wL42)) from by
  dsimp [fM0,wL44,wL43,wL42,id,save,keep]
  exact save _).val
def wM45 : Nat := (show Entry (keep (fM0 wL45 wL44 ||| wL43)) from by
  dsimp [fM0,wL45,wL44,wL43,id,save,keep]
  exact save _).val
def wM46 : Nat := (show Entry (keep (fM0 wL46 wL45 ||| wL44)) from by
  dsimp [fM0,wL46,wL45,wL44,id,save,keep]
  exact save _).val
def wM47 : Nat := (show Entry (keep (fM0 wL47 wL46 ||| wL45)) from by
  dsimp [fM0,wL47,wL46,wL45,id,save,keep]
  exact save _).val
def wM48 : Nat := (show Entry (keep (fM0 wL48 wL47 ||| wL46)) from by
  dsimp [fM0,wL48,wL47,wL46,id,save,keep]
  exact save _).val
def wM49 : Nat := (show Entry (keep (fM0 wL49 wL48 ||| wL47)) from by
  dsimp [fM0,wL49,wL48,wL47,id,save,keep]
  exact save _).val
def wM50 : Nat := (show Entry (keep (fM0 wL50 wL49 ||| wL48)) from by
  dsimp [fM0,wL50,wL49,wL48,id,save,keep]
  exact save _).val
def wM51 : Nat := (show Entry (keep (fM0 wL51 wL50 ||| wL49)) from by
  dsimp [fM0,wL51,wL50,wL49,id,save,keep]
  exact save _).val
def wM52 : Nat := (show Entry (keep (fM0 wL52 wL51 ||| wL50)) from by
  dsimp [fM0,wL52,wL51,wL50,id,save,keep]
  exact save _).val
def wM53 : Nat := (show Entry (keep (fM0 wL53 wL52 ||| wL51)) from by
  dsimp [fM0,wL53,wL52,wL51,id,save,keep]
  exact save _).val
def wM54 : Nat := (show Entry (keep (fM0 wL54 wL53 ||| wL52)) from by
  dsimp [fM0,wL54,wL53,wL52,id,save,keep]
  exact save _).val
def wM55 : Nat := (show Entry (keep (fM0 wL55 wL54 ||| wL53)) from by
  dsimp [fM0,wL55,wL54,wL53,id,save,keep]
  exact save _).val
def wM56 : Nat := (show Entry (keep (fM0 wL56 wL55 ||| wL54)) from by
  dsimp [fM0,wL56,wL55,wL54,id,save,keep]
  exact save _).val
def wM57 : Nat := (show Entry (keep (fM0 wL57 wL56 ||| wL55)) from by
  dsimp [fM0,wL57,wL56,wL55,id,save,keep]
  exact save _).val
def wM58 : Nat := (show Entry (keep (fM0 wL58 wL57 ||| wL56)) from by
  dsimp [fM0,wL58,wL57,wL56,id,save,keep]
  exact save _).val
def wM59 : Nat := (show Entry (keep (fM0 wL59 wL58 ||| wL57)) from by
  dsimp [fM0,wL59,wL58,wL57,id,save,keep]
  exact save _).val
def wM60 : Nat := (show Entry (keep (fM0 wL60 wL59 ||| wL58)) from by
  dsimp [fM0,wL60,wL59,wL58,id,save,keep]
  exact save _).val
def wM61 : Nat := (show Entry (keep (fM0 wL61 wL60 ||| wL59)) from by
  dsimp [fM0,wL61,wL60,wL59,id,save,keep]
  exact save _).val
def wM62 : Nat := (show Entry (keep (fM0 wL62 wL61 ||| wL60)) from by
  dsimp [fM0,wL62,wL61,wL60,id,save,keep]
  exact save _).val
def wM63 : Nat := (show Entry (keep (fM0 wL63 wL62 ||| wL61)) from by
  dsimp [fM0,wL63,wL62,wL61,id,save,keep]
  exact save _).val
def wM64 : Nat := (show Entry (keep (fM0 wL64 wL63 ||| wL62 ||| wL0)) from by
  dsimp [fM0,wL64,wL63,wL62,wL0,id,save,keep]
  exact save _).val
def wM65 : Nat := (show Entry (keep (fM0 wL65 wL64 ||| wL63 ||| wL1)) from by
  dsimp [fM0,wL65,wL64,wL63,wL1,id,save,keep]
  exact save _).val
def wM66 : Nat := (show Entry (keep (fM0 wL66 wL65 ||| wL64 ||| wL2)) from by
  dsimp [fM0,wL66,wL65,wL64,wL2,id,save,keep]
  exact save _).val
def wM67 : Nat := (show Entry (keep (fM0 wL67 wL66 ||| wL65 ||| wL3)) from by
  dsimp [fM0,wL67,wL66,wL65,wL3,id,save,keep]
  exact save _).val
def wM68 : Nat := (show Entry (keep (fM0 wL68 wL67 ||| wL66 ||| wL4)) from by
  dsimp [fM0,wL68,wL67,wL66,wL4,id,save,keep]
  exact save _).val
def wM69 : Nat := (show Entry (keep (fM0 wL69 wL68 ||| wL67 ||| wL5)) from by
  dsimp [fM0,wL69,wL68,wL67,wL5,id,save,keep]
  exact save _).val
def wM70 : Nat := (show Entry (keep (fM0 wL70 wL69 ||| wL68 ||| wL6)) from by
  dsimp [fM0,wL70,wL69,wL68,wL6,id,save,keep]
  exact save _).val
def wM71 : Nat := (show Entry (keep (fM0 wL71 wL70 ||| wL69 ||| wL7)) from by
  dsimp [fM0,wL71,wL70,wL69,wL7,id,save,keep]
  exact save _).val
def wM72 : Nat := (show Entry (keep (fM0 wL72 wL71 ||| wL70 ||| wL8)) from by
  dsimp [fM0,wL72,wL71,wL70,wL8,id,save,keep]
  exact save _).val
def wM73 : Nat := (show Entry (keep (fM0 wL73 wL72 ||| wL71 ||| wL9)) from by
  dsimp [fM0,wL73,wL72,wL71,wL9,id,save,keep]
  exact save _).val
def wM74 : Nat := (show Entry (keep (fM0 wL74 wL73 ||| wL72 ||| wL10)) from by
  dsimp [fM0,wL74,wL73,wL72,wL10,id,save,keep]
  exact save _).val
def wM75 : Nat := (show Entry (keep (fM0 wL75 wL74 ||| wL73 ||| wL11)) from by
  dsimp [fM0,wL75,wL74,wL73,wL11,id,save,keep]
  exact save _).val
def wM76 : Nat := (show Entry (keep (fM0 wL76 wL75 ||| wL74 ||| wL12)) from by
  dsimp [fM0,wL76,wL75,wL74,wL12,id,save,keep]
  exact save _).val
def wM77 : Nat := (show Entry (keep (fM0 wL77 wL76 ||| wL75 ||| wL13)) from by
  dsimp [fM0,wL77,wL76,wL75,wL13,id,save,keep]
  exact save _).val
def wM78 : Nat := (show Entry (keep (fM0 wL78 wL77 ||| wL76 ||| wL14)) from by
  dsimp [fM0,wL78,wL77,wL76,wL14,id,save,keep]
  exact save _).val
def wM79 : Nat := (show Entry (keep (fM0 wL79 wL78 ||| wL77 ||| wL15)) from by
  dsimp [fM0,wL79,wL78,wL77,wL15,id,save,keep]
  exact save _).val
def wM80 : Nat := (show Entry (keep (fM0 wL80 wL79 ||| wL78 ||| wL16)) from by
  dsimp [fM0,wL80,wL79,wL78,wL16,id,save,keep]
  exact save _).val
def wM81 : Nat := (show Entry (keep (fM0 wL81 wL80 ||| wL79 ||| wL17)) from by
  dsimp [fM0,wL81,wL80,wL79,wL17,id,save,keep]
  exact save _).val
def wM82 : Nat := (show Entry (keep (fM0 wL82 wL81 ||| wL80 ||| wL18)) from by
  dsimp [fM0,wL82,wL81,wL80,wL18,id,save,keep]
  exact save _).val
def wM83 : Nat := (show Entry (keep (fM0 wL83 wL82 ||| wL81 ||| wL19)) from by
  dsimp [fM0,wL83,wL82,wL81,wL19,id,save,keep]
  exact save _).val
def wM84 : Nat := (show Entry (keep (fM0 wL84 wL83 ||| wL82 ||| wL20)) from by
  dsimp [fM0,wL84,wL83,wL82,wL20,id,save,keep]
  exact save _).val
def wM85 : Nat := (show Entry (keep (fM0 wL85 wL84 ||| wL83 ||| wL21)) from by
  dsimp [fM0,wL85,wL84,wL83,wL21,id,save,keep]
  exact save _).val
def wM86 : Nat := (show Entry (keep (fM0 wL86 wL85 ||| wL84 ||| wL22)) from by
  dsimp [fM0,wL86,wL85,wL84,wL22,id,save,keep]
  exact save _).val
def wM87 : Nat := (show Entry (keep (fM0 wL87 wL86 ||| wL85 ||| wL23)) from by
  dsimp [fM0,wL87,wL86,wL85,wL23,id,save,keep]
  exact save _).val
def wM88 : Nat := (show Entry (keep (fM0 wL88 wL87 ||| wL86 ||| wL24)) from by
  dsimp [fM0,wL88,wL87,wL86,wL24,id,save,keep]
  exact save _).val
def wM89 : Nat := (show Entry (keep (fM0 wL89 wL88 ||| wL87 ||| wL25)) from by
  dsimp [fM0,wL89,wL88,wL87,wL25,id,save,keep]
  exact save _).val
def wM90 : Nat := (show Entry (keep (fM0 wL90 wL89 ||| wL88 ||| wL26)) from by
  dsimp [fM0,wL90,wL89,wL88,wL26,id,save,keep]
  exact save _).val
def wM91 : Nat := (show Entry (keep (fM0 wL91 wL90 ||| wL89 ||| wL27)) from by
  dsimp [fM0,wL91,wL90,wL89,wL27,id,save,keep]
  exact save _).val
def wM92 : Nat := (show Entry (keep (fM0 wL92 wL91 ||| wL90 ||| wL28)) from by
  dsimp [fM0,wL92,wL91,wL90,wL28,id,save,keep]
  exact save _).val
def wM93 : Nat := (show Entry (keep (fM0 wL93 wL92 ||| wL91 ||| wL29)) from by
  dsimp [fM0,wL93,wL92,wL91,wL29,id,save,keep]
  exact save _).val
def wM94 : Nat := (show Entry (keep (fM0 wL94 wL93 ||| wL92 ||| wL30)) from by
  dsimp [fM0,wL94,wL93,wL92,wL30,id,save,keep]
  exact save _).val
def wM95 : Nat := (show Entry (keep (fM0 wL95 wL94 ||| wL93 ||| wL31)) from by
  dsimp [fM0,wL95,wL94,wL93,wL31,id,save,keep]
  exact save _).val
def wM96 : Nat := (show Entry (keep (fM0 wL96 wL95 ||| wL94 ||| wL32)) from by
  dsimp [fM0,wL96,wL95,wL94,wL32,id,save,keep]
  exact save _).val
def wM97 : Nat := (show Entry (keep (fM0 wL97 wL96 ||| wL95 ||| wL33)) from by
  dsimp [fM0,wL97,wL96,wL95,wL33,id,save,keep]
  exact save _).val
def wM98 : Nat := (show Entry (keep (fM0 wL98 wL97 ||| wL96 ||| wL34)) from by
  dsimp [fM0,wL98,wL97,wL96,wL34,id,save,keep]
  exact save _).val
def wM99 : Nat := (show Entry (keep (fM0 wL99 wL98 ||| wL97 ||| wL35)) from by
  dsimp [fM0,wL99,wL98,wL97,wL35,id,save,keep]
  exact save _).val
def wM100 : Nat := (show Entry (keep (fM0 wL100 wL99 ||| wL98 ||| wL36)) from by
  dsimp [fM0,wL100,wL99,wL98,wL36,id,save,keep]
  exact save _).val
def wM101 : Nat := (show Entry (keep (fM0 wL101 wL100 ||| wL99 ||| wL37)) from by
  dsimp [fM0,wL101,wL100,wL99,wL37,id,save,keep]
  exact save _).val
def wM102 : Nat := (show Entry (keep (fM0 wL102 wL101 ||| wL100 ||| wL38)) from by
  dsimp [fM0,wL102,wL101,wL100,wL38,id,save,keep]
  exact save _).val
def wM103 : Nat := (show Entry (keep (fM0 wL103 wL102 ||| wL101 ||| wL39)) from by
  dsimp [fM0,wL103,wL102,wL101,wL39,id,save,keep]
  exact save _).val
def wM104 : Nat := (show Entry (keep (fM0 wL104 wL103 ||| wL102 ||| wL40)) from by
  dsimp [fM0,wL104,wL103,wL102,wL40,id,save,keep]
  exact save _).val
def wM105 : Nat := (show Entry (keep (fM0 wL105 wL104 ||| wL103 ||| wL41)) from by
  dsimp [fM0,wL105,wL104,wL103,wL41,id,save,keep]
  exact save _).val
def wM106 : Nat := (show Entry (keep (fM0 wL106 wL105 ||| wL104 ||| wL42)) from by
  dsimp [fM0,wL106,wL105,wL104,wL42,id,save,keep]
  exact save _).val
def wM107 : Nat := (show Entry (keep (fM0 wL107 wL106 ||| wL105 ||| wL43)) from by
  dsimp [fM0,wL107,wL106,wL105,wL43,id,save,keep]
  exact save _).val
def wM108 : Nat := (show Entry (keep (fM0 wL108 wL107 ||| wL106 ||| wL44)) from by
  dsimp [fM0,wL108,wL107,wL106,wL44,id,save,keep]
  exact save _).val
def wM109 : Nat := (show Entry (keep (fM0 wL109 wL108 ||| wL107 ||| wL45)) from by
  dsimp [fM0,wL109,wL108,wL107,wL45,id,save,keep]
  exact save _).val
def wM110 : Nat := (show Entry (keep (fM0 wL110 wL109 ||| wL108 ||| wL46)) from by
  dsimp [fM0,wL110,wL109,wL108,wL46,id,save,keep]
  exact save _).val
def wM111 : Nat := (show Entry (keep (fM0 wL111 wL110 ||| wL109 ||| wL47)) from by
  dsimp [fM0,wL111,wL110,wL109,wL47,id,save,keep]
  exact save _).val
def wM112 : Nat := (show Entry (keep (fM0 wL112 wL111 ||| wL110 ||| wL48)) from by
  dsimp [fM0,wL112,wL111,wL110,wL48,id,save,keep]
  exact save _).val
def wM113 : Nat := (show Entry (keep (fM0 wL113 wL112 ||| wL111 ||| wL49)) from by
  dsimp [fM0,wL113,wL112,wL111,wL49,id,save,keep]
  exact save _).val
def wM114 : Nat := (show Entry (keep (fM0 wL114 wL113 ||| wL112 ||| wL50)) from by
  dsimp [fM0,wL114,wL113,wL112,wL50,id,save,keep]
  exact save _).val
def wM115 : Nat := (show Entry (keep (fM0 wL115 wL114 ||| wL113 ||| wL51)) from by
  dsimp [fM0,wL115,wL114,wL113,wL51,id,save,keep]
  exact save _).val
def wM116 : Nat := (show Entry (keep (fM0 wL116 wL115 ||| wL114 ||| wL52)) from by
  dsimp [fM0,wL116,wL115,wL114,wL52,id,save,keep]
  exact save _).val
def wM117 : Nat := (show Entry (keep (fM0 wL117 wL116 ||| wL115 ||| wL53)) from by
  dsimp [fM0,wL117,wL116,wL115,wL53,id,save,keep]
  exact save _).val
def wM118 : Nat := (show Entry (keep (fM0 wL118 wL117 ||| wL116 ||| wL54)) from by
  dsimp [fM0,wL118,wL117,wL116,wL54,id,save,keep]
  exact save _).val
def wM119 : Nat := (show Entry (keep (fM0 wL119 wL118 ||| wL117 ||| wL55)) from by
  dsimp [fM0,wL119,wL118,wL117,wL55,id,save,keep]
  exact save _).val
def wM120 : Nat := (show Entry (keep (fM0 wL120 wL119 ||| wL118 ||| wL56)) from by
  dsimp [fM0,wL120,wL119,wL118,wL56,id,save,keep]
  exact save _).val
def wM121 : Nat := (show Entry (keep (fM0 wL121 wL120 ||| wL119 ||| wL57)) from by
  dsimp [fM0,wL121,wL120,wL119,wL57,id,save,keep]
  exact save _).val
def wM122 : Nat := (show Entry (keep (fM0 wL122 wL121 ||| wL120 ||| wL58)) from by
  dsimp [fM0,wL122,wL121,wL120,wL58,id,save,keep]
  exact save _).val
def wM123 : Nat := (show Entry (keep (fM0 wL123 wL122 ||| wL121 ||| wL59)) from by
  dsimp [fM0,wL123,wL122,wL121,wL59,id,save,keep]
  exact save _).val
def wM124 : Nat := (show Entry (keep (fM0 wL124 wL123 ||| wL122 ||| wL60)) from by
  dsimp [fM0,wL124,wL123,wL122,wL60,id,save,keep]
  exact save _).val
def wM125 : Nat := (show Entry (keep (fM0 wL125 wL124 ||| wL123 ||| wL61)) from by
  dsimp [fM0,wL125,wL124,wL123,wL61,id,save,keep]
  exact save _).val
def wM126 : Nat := (show Entry (keep (fM0 wL126 wL125 ||| wL124 ||| wL62)) from by
  dsimp [fM0,wL126,wL125,wL124,wL62,id,save,keep]
  exact save _).val
def wM127 : Nat := (show Entry (keep (fM0 wL127 wL126 ||| wL125 ||| wL63)) from by
  dsimp [fM0,wL127,wL126,wL125,wL63,id,save,keep]
  exact save _).val
def rM : List Nat := [wM0,wM1,wM2,wM3,wM4,wM5,wM6,wM7,wM8,wM9,wM10,wM11,wM12,wM13,wM14,wM15,wM16,wM17,wM18,wM19,wM20,wM21,wM22,wM23,wM24,wM25,wM26,wM27,wM28,wM29,wM30,wM31,wM32,wM33,wM34,wM35,wM36,wM37,wM38,wM39,wM40,wM41,wM42,wM43,wM44,wM45,wM46,wM47,wM48,wM49,wM50,wM51,wM52,wM53,wM54,wM55,wM56,wM57,wM58,wM59,wM60,wM61,wM62,wM63,wM64,wM65,wM66,wM67,wM68,wM69,wM70,wM71,wM72,wM73,wM74,wM75,wM76,wM77,wM78,wM79,wM80,wM81,wM82,wM83,wM84,wM85,wM86,wM87,wM88,wM89,wM90,wM91,wM92,wM93,wM94,wM95,wM96,wM97,wM98,wM99,wM100,wM101,wM102,wM103,wM104,wM105,wM106,wM107,wM108,wM109,wM110,wM111,wM112,wM113,wM114,wM115,wM116,wM117,wM118,wM119,wM120,wM121,wM122,wM123,wM124,wM125,wM126,wM127]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tM : Segment 33554432 rL m5 rM 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hM : Holds 33554432 128 [m5,m6,m0,m4,m7,m10,m13,m11,m9,m12,m8,m16] rM := stage _ _ (by decide) _ _ _ _ hL tM
#print axioms hM
def fN0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 8) ||| (a <<< 64) ||| (a <<< 512) ||| (a <<< 4096) ||| (a <<< 32768) ||| (a <<< 262144) ||| (a <<< 2097152) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554424) ||| (b >>> 33554368) ||| (b >>> 33553920) ||| (b >>> 33550336) ||| (b >>> 33521664) ||| (b >>> 33292288) ||| (b >>> 31457280) ||| (b >>> 16777216)
def wN0 : Nat := (show Entry (keep (fN0 wM0 0)) from by
  dsimp [fN0,wM0,id,save,keep]
  exact save _).val
def wN1 : Nat := (show Entry (keep (fN0 wM1 wM0)) from by
  dsimp [fN0,wM1,wM0,id,save,keep]
  exact save _).val
def wN2 : Nat := (show Entry (keep (fN0 wM2 wM1)) from by
  dsimp [fN0,wM2,wM1,id,save,keep]
  exact save _).val
def wN3 : Nat := (show Entry (keep (fN0 wM3 wM2)) from by
  dsimp [fN0,wM3,wM2,id,save,keep]
  exact save _).val
def wN4 : Nat := (show Entry (keep (fN0 wM4 wM3 ||| wM0)) from by
  dsimp [fN0,wM4,wM3,wM0,id,save,keep]
  exact save _).val
def wN5 : Nat := (show Entry (keep (fN0 wM5 wM4 ||| wM1)) from by
  dsimp [fN0,wM5,wM4,wM1,id,save,keep]
  exact save _).val
def wN6 : Nat := (show Entry (keep (fN0 wM6 wM5 ||| wM2)) from by
  dsimp [fN0,wM6,wM5,wM2,id,save,keep]
  exact save _).val
def wN7 : Nat := (show Entry (keep (fN0 wM7 wM6 ||| wM3)) from by
  dsimp [fN0,wM7,wM6,wM3,id,save,keep]
  exact save _).val
def wN8 : Nat := (show Entry (keep (fN0 wM8 wM7 ||| wM4)) from by
  dsimp [fN0,wM8,wM7,wM4,id,save,keep]
  exact save _).val
def wN9 : Nat := (show Entry (keep (fN0 wM9 wM8 ||| wM5)) from by
  dsimp [fN0,wM9,wM8,wM5,id,save,keep]
  exact save _).val
def wN10 : Nat := (show Entry (keep (fN0 wM10 wM9 ||| wM6)) from by
  dsimp [fN0,wM10,wM9,wM6,id,save,keep]
  exact save _).val
def wN11 : Nat := (show Entry (keep (fN0 wM11 wM10 ||| wM7)) from by
  dsimp [fN0,wM11,wM10,wM7,id,save,keep]
  exact save _).val
def wN12 : Nat := (show Entry (keep (fN0 wM12 wM11 ||| wM8)) from by
  dsimp [fN0,wM12,wM11,wM8,id,save,keep]
  exact save _).val
def wN13 : Nat := (show Entry (keep (fN0 wM13 wM12 ||| wM9)) from by
  dsimp [fN0,wM13,wM12,wM9,id,save,keep]
  exact save _).val
def wN14 : Nat := (show Entry (keep (fN0 wM14 wM13 ||| wM10)) from by
  dsimp [fN0,wM14,wM13,wM10,id,save,keep]
  exact save _).val
def wN15 : Nat := (show Entry (keep (fN0 wM15 wM14 ||| wM11)) from by
  dsimp [fN0,wM15,wM14,wM11,id,save,keep]
  exact save _).val
def wN16 : Nat := (show Entry (keep (fN0 wM16 wM15 ||| wM12)) from by
  dsimp [fN0,wM16,wM15,wM12,id,save,keep]
  exact save _).val
def wN17 : Nat := (show Entry (keep (fN0 wM17 wM16 ||| wM13)) from by
  dsimp [fN0,wM17,wM16,wM13,id,save,keep]
  exact save _).val
def wN18 : Nat := (show Entry (keep (fN0 wM18 wM17 ||| wM14)) from by
  dsimp [fN0,wM18,wM17,wM14,id,save,keep]
  exact save _).val
def wN19 : Nat := (show Entry (keep (fN0 wM19 wM18 ||| wM15)) from by
  dsimp [fN0,wM19,wM18,wM15,id,save,keep]
  exact save _).val
def wN20 : Nat := (show Entry (keep (fN0 wM20 wM19 ||| wM16)) from by
  dsimp [fN0,wM20,wM19,wM16,id,save,keep]
  exact save _).val
def wN21 : Nat := (show Entry (keep (fN0 wM21 wM20 ||| wM17)) from by
  dsimp [fN0,wM21,wM20,wM17,id,save,keep]
  exact save _).val
def wN22 : Nat := (show Entry (keep (fN0 wM22 wM21 ||| wM18)) from by
  dsimp [fN0,wM22,wM21,wM18,id,save,keep]
  exact save _).val
def wN23 : Nat := (show Entry (keep (fN0 wM23 wM22 ||| wM19)) from by
  dsimp [fN0,wM23,wM22,wM19,id,save,keep]
  exact save _).val
def wN24 : Nat := (show Entry (keep (fN0 wM24 wM23 ||| wM20)) from by
  dsimp [fN0,wM24,wM23,wM20,id,save,keep]
  exact save _).val
def wN25 : Nat := (show Entry (keep (fN0 wM25 wM24 ||| wM21)) from by
  dsimp [fN0,wM25,wM24,wM21,id,save,keep]
  exact save _).val
def wN26 : Nat := (show Entry (keep (fN0 wM26 wM25 ||| wM22)) from by
  dsimp [fN0,wM26,wM25,wM22,id,save,keep]
  exact save _).val
def wN27 : Nat := (show Entry (keep (fN0 wM27 wM26 ||| wM23)) from by
  dsimp [fN0,wM27,wM26,wM23,id,save,keep]
  exact save _).val
def wN28 : Nat := (show Entry (keep (fN0 wM28 wM27 ||| wM24)) from by
  dsimp [fN0,wM28,wM27,wM24,id,save,keep]
  exact save _).val
def wN29 : Nat := (show Entry (keep (fN0 wM29 wM28 ||| wM25)) from by
  dsimp [fN0,wM29,wM28,wM25,id,save,keep]
  exact save _).val
def wN30 : Nat := (show Entry (keep (fN0 wM30 wM29 ||| wM26)) from by
  dsimp [fN0,wM30,wM29,wM26,id,save,keep]
  exact save _).val
def wN31 : Nat := (show Entry (keep (fN0 wM31 wM30 ||| wM27)) from by
  dsimp [fN0,wM31,wM30,wM27,id,save,keep]
  exact save _).val
def wN32 : Nat := (show Entry (keep (fN0 wM32 wM31 ||| wM28 ||| wM0)) from by
  dsimp [fN0,wM32,wM31,wM28,wM0,id,save,keep]
  exact save _).val
def wN33 : Nat := (show Entry (keep (fN0 wM33 wM32 ||| wM29 ||| wM1)) from by
  dsimp [fN0,wM33,wM32,wM29,wM1,id,save,keep]
  exact save _).val
def wN34 : Nat := (show Entry (keep (fN0 wM34 wM33 ||| wM30 ||| wM2)) from by
  dsimp [fN0,wM34,wM33,wM30,wM2,id,save,keep]
  exact save _).val
def wN35 : Nat := (show Entry (keep (fN0 wM35 wM34 ||| wM31 ||| wM3)) from by
  dsimp [fN0,wM35,wM34,wM31,wM3,id,save,keep]
  exact save _).val
def wN36 : Nat := (show Entry (keep (fN0 wM36 wM35 ||| wM32 ||| wM4)) from by
  dsimp [fN0,wM36,wM35,wM32,wM4,id,save,keep]
  exact save _).val
def wN37 : Nat := (show Entry (keep (fN0 wM37 wM36 ||| wM33 ||| wM5)) from by
  dsimp [fN0,wM37,wM36,wM33,wM5,id,save,keep]
  exact save _).val
def wN38 : Nat := (show Entry (keep (fN0 wM38 wM37 ||| wM34 ||| wM6)) from by
  dsimp [fN0,wM38,wM37,wM34,wM6,id,save,keep]
  exact save _).val
def wN39 : Nat := (show Entry (keep (fN0 wM39 wM38 ||| wM35 ||| wM7)) from by
  dsimp [fN0,wM39,wM38,wM35,wM7,id,save,keep]
  exact save _).val
def wN40 : Nat := (show Entry (keep (fN0 wM40 wM39 ||| wM36 ||| wM8)) from by
  dsimp [fN0,wM40,wM39,wM36,wM8,id,save,keep]
  exact save _).val
def wN41 : Nat := (show Entry (keep (fN0 wM41 wM40 ||| wM37 ||| wM9)) from by
  dsimp [fN0,wM41,wM40,wM37,wM9,id,save,keep]
  exact save _).val
def wN42 : Nat := (show Entry (keep (fN0 wM42 wM41 ||| wM38 ||| wM10)) from by
  dsimp [fN0,wM42,wM41,wM38,wM10,id,save,keep]
  exact save _).val
def wN43 : Nat := (show Entry (keep (fN0 wM43 wM42 ||| wM39 ||| wM11)) from by
  dsimp [fN0,wM43,wM42,wM39,wM11,id,save,keep]
  exact save _).val
def wN44 : Nat := (show Entry (keep (fN0 wM44 wM43 ||| wM40 ||| wM12)) from by
  dsimp [fN0,wM44,wM43,wM40,wM12,id,save,keep]
  exact save _).val
def wN45 : Nat := (show Entry (keep (fN0 wM45 wM44 ||| wM41 ||| wM13)) from by
  dsimp [fN0,wM45,wM44,wM41,wM13,id,save,keep]
  exact save _).val
def wN46 : Nat := (show Entry (keep (fN0 wM46 wM45 ||| wM42 ||| wM14)) from by
  dsimp [fN0,wM46,wM45,wM42,wM14,id,save,keep]
  exact save _).val
def wN47 : Nat := (show Entry (keep (fN0 wM47 wM46 ||| wM43 ||| wM15)) from by
  dsimp [fN0,wM47,wM46,wM43,wM15,id,save,keep]
  exact save _).val
def wN48 : Nat := (show Entry (keep (fN0 wM48 wM47 ||| wM44 ||| wM16)) from by
  dsimp [fN0,wM48,wM47,wM44,wM16,id,save,keep]
  exact save _).val
def wN49 : Nat := (show Entry (keep (fN0 wM49 wM48 ||| wM45 ||| wM17)) from by
  dsimp [fN0,wM49,wM48,wM45,wM17,id,save,keep]
  exact save _).val
def wN50 : Nat := (show Entry (keep (fN0 wM50 wM49 ||| wM46 ||| wM18)) from by
  dsimp [fN0,wM50,wM49,wM46,wM18,id,save,keep]
  exact save _).val
def wN51 : Nat := (show Entry (keep (fN0 wM51 wM50 ||| wM47 ||| wM19)) from by
  dsimp [fN0,wM51,wM50,wM47,wM19,id,save,keep]
  exact save _).val
def wN52 : Nat := (show Entry (keep (fN0 wM52 wM51 ||| wM48 ||| wM20)) from by
  dsimp [fN0,wM52,wM51,wM48,wM20,id,save,keep]
  exact save _).val
def wN53 : Nat := (show Entry (keep (fN0 wM53 wM52 ||| wM49 ||| wM21)) from by
  dsimp [fN0,wM53,wM52,wM49,wM21,id,save,keep]
  exact save _).val
def wN54 : Nat := (show Entry (keep (fN0 wM54 wM53 ||| wM50 ||| wM22)) from by
  dsimp [fN0,wM54,wM53,wM50,wM22,id,save,keep]
  exact save _).val
def wN55 : Nat := (show Entry (keep (fN0 wM55 wM54 ||| wM51 ||| wM23)) from by
  dsimp [fN0,wM55,wM54,wM51,wM23,id,save,keep]
  exact save _).val
def wN56 : Nat := (show Entry (keep (fN0 wM56 wM55 ||| wM52 ||| wM24)) from by
  dsimp [fN0,wM56,wM55,wM52,wM24,id,save,keep]
  exact save _).val
def wN57 : Nat := (show Entry (keep (fN0 wM57 wM56 ||| wM53 ||| wM25)) from by
  dsimp [fN0,wM57,wM56,wM53,wM25,id,save,keep]
  exact save _).val
def wN58 : Nat := (show Entry (keep (fN0 wM58 wM57 ||| wM54 ||| wM26)) from by
  dsimp [fN0,wM58,wM57,wM54,wM26,id,save,keep]
  exact save _).val
def wN59 : Nat := (show Entry (keep (fN0 wM59 wM58 ||| wM55 ||| wM27)) from by
  dsimp [fN0,wM59,wM58,wM55,wM27,id,save,keep]
  exact save _).val
def wN60 : Nat := (show Entry (keep (fN0 wM60 wM59 ||| wM56 ||| wM28)) from by
  dsimp [fN0,wM60,wM59,wM56,wM28,id,save,keep]
  exact save _).val
def wN61 : Nat := (show Entry (keep (fN0 wM61 wM60 ||| wM57 ||| wM29)) from by
  dsimp [fN0,wM61,wM60,wM57,wM29,id,save,keep]
  exact save _).val
def wN62 : Nat := (show Entry (keep (fN0 wM62 wM61 ||| wM58 ||| wM30)) from by
  dsimp [fN0,wM62,wM61,wM58,wM30,id,save,keep]
  exact save _).val
def wN63 : Nat := (show Entry (keep (fN0 wM63 wM62 ||| wM59 ||| wM31)) from by
  dsimp [fN0,wM63,wM62,wM59,wM31,id,save,keep]
  exact save _).val
def wN64 : Nat := (show Entry (keep (fN0 wM64 wM63 ||| wM60 ||| wM32)) from by
  dsimp [fN0,wM64,wM63,wM60,wM32,id,save,keep]
  exact save _).val
def wN65 : Nat := (show Entry (keep (fN0 wM65 wM64 ||| wM61 ||| wM33)) from by
  dsimp [fN0,wM65,wM64,wM61,wM33,id,save,keep]
  exact save _).val
def wN66 : Nat := (show Entry (keep (fN0 wM66 wM65 ||| wM62 ||| wM34)) from by
  dsimp [fN0,wM66,wM65,wM62,wM34,id,save,keep]
  exact save _).val
def wN67 : Nat := (show Entry (keep (fN0 wM67 wM66 ||| wM63 ||| wM35)) from by
  dsimp [fN0,wM67,wM66,wM63,wM35,id,save,keep]
  exact save _).val
def wN68 : Nat := (show Entry (keep (fN0 wM68 wM67 ||| wM64 ||| wM36)) from by
  dsimp [fN0,wM68,wM67,wM64,wM36,id,save,keep]
  exact save _).val
def wN69 : Nat := (show Entry (keep (fN0 wM69 wM68 ||| wM65 ||| wM37)) from by
  dsimp [fN0,wM69,wM68,wM65,wM37,id,save,keep]
  exact save _).val
def wN70 : Nat := (show Entry (keep (fN0 wM70 wM69 ||| wM66 ||| wM38)) from by
  dsimp [fN0,wM70,wM69,wM66,wM38,id,save,keep]
  exact save _).val
def wN71 : Nat := (show Entry (keep (fN0 wM71 wM70 ||| wM67 ||| wM39)) from by
  dsimp [fN0,wM71,wM70,wM67,wM39,id,save,keep]
  exact save _).val
def wN72 : Nat := (show Entry (keep (fN0 wM72 wM71 ||| wM68 ||| wM40)) from by
  dsimp [fN0,wM72,wM71,wM68,wM40,id,save,keep]
  exact save _).val
def wN73 : Nat := (show Entry (keep (fN0 wM73 wM72 ||| wM69 ||| wM41)) from by
  dsimp [fN0,wM73,wM72,wM69,wM41,id,save,keep]
  exact save _).val
def wN74 : Nat := (show Entry (keep (fN0 wM74 wM73 ||| wM70 ||| wM42)) from by
  dsimp [fN0,wM74,wM73,wM70,wM42,id,save,keep]
  exact save _).val
def wN75 : Nat := (show Entry (keep (fN0 wM75 wM74 ||| wM71 ||| wM43)) from by
  dsimp [fN0,wM75,wM74,wM71,wM43,id,save,keep]
  exact save _).val
def wN76 : Nat := (show Entry (keep (fN0 wM76 wM75 ||| wM72 ||| wM44)) from by
  dsimp [fN0,wM76,wM75,wM72,wM44,id,save,keep]
  exact save _).val
def wN77 : Nat := (show Entry (keep (fN0 wM77 wM76 ||| wM73 ||| wM45)) from by
  dsimp [fN0,wM77,wM76,wM73,wM45,id,save,keep]
  exact save _).val
def wN78 : Nat := (show Entry (keep (fN0 wM78 wM77 ||| wM74 ||| wM46)) from by
  dsimp [fN0,wM78,wM77,wM74,wM46,id,save,keep]
  exact save _).val
def wN79 : Nat := (show Entry (keep (fN0 wM79 wM78 ||| wM75 ||| wM47)) from by
  dsimp [fN0,wM79,wM78,wM75,wM47,id,save,keep]
  exact save _).val
def wN80 : Nat := (show Entry (keep (fN0 wM80 wM79 ||| wM76 ||| wM48)) from by
  dsimp [fN0,wM80,wM79,wM76,wM48,id,save,keep]
  exact save _).val
def wN81 : Nat := (show Entry (keep (fN0 wM81 wM80 ||| wM77 ||| wM49)) from by
  dsimp [fN0,wM81,wM80,wM77,wM49,id,save,keep]
  exact save _).val
def wN82 : Nat := (show Entry (keep (fN0 wM82 wM81 ||| wM78 ||| wM50)) from by
  dsimp [fN0,wM82,wM81,wM78,wM50,id,save,keep]
  exact save _).val
def wN83 : Nat := (show Entry (keep (fN0 wM83 wM82 ||| wM79 ||| wM51)) from by
  dsimp [fN0,wM83,wM82,wM79,wM51,id,save,keep]
  exact save _).val
def wN84 : Nat := (show Entry (keep (fN0 wM84 wM83 ||| wM80 ||| wM52)) from by
  dsimp [fN0,wM84,wM83,wM80,wM52,id,save,keep]
  exact save _).val
def wN85 : Nat := (show Entry (keep (fN0 wM85 wM84 ||| wM81 ||| wM53)) from by
  dsimp [fN0,wM85,wM84,wM81,wM53,id,save,keep]
  exact save _).val
def wN86 : Nat := (show Entry (keep (fN0 wM86 wM85 ||| wM82 ||| wM54)) from by
  dsimp [fN0,wM86,wM85,wM82,wM54,id,save,keep]
  exact save _).val
def wN87 : Nat := (show Entry (keep (fN0 wM87 wM86 ||| wM83 ||| wM55)) from by
  dsimp [fN0,wM87,wM86,wM83,wM55,id,save,keep]
  exact save _).val
def wN88 : Nat := (show Entry (keep (fN0 wM88 wM87 ||| wM84 ||| wM56)) from by
  dsimp [fN0,wM88,wM87,wM84,wM56,id,save,keep]
  exact save _).val
def wN89 : Nat := (show Entry (keep (fN0 wM89 wM88 ||| wM85 ||| wM57)) from by
  dsimp [fN0,wM89,wM88,wM85,wM57,id,save,keep]
  exact save _).val
def wN90 : Nat := (show Entry (keep (fN0 wM90 wM89 ||| wM86 ||| wM58)) from by
  dsimp [fN0,wM90,wM89,wM86,wM58,id,save,keep]
  exact save _).val
def wN91 : Nat := (show Entry (keep (fN0 wM91 wM90 ||| wM87 ||| wM59)) from by
  dsimp [fN0,wM91,wM90,wM87,wM59,id,save,keep]
  exact save _).val
def wN92 : Nat := (show Entry (keep (fN0 wM92 wM91 ||| wM88 ||| wM60)) from by
  dsimp [fN0,wM92,wM91,wM88,wM60,id,save,keep]
  exact save _).val
def wN93 : Nat := (show Entry (keep (fN0 wM93 wM92 ||| wM89 ||| wM61)) from by
  dsimp [fN0,wM93,wM92,wM89,wM61,id,save,keep]
  exact save _).val
def wN94 : Nat := (show Entry (keep (fN0 wM94 wM93 ||| wM90 ||| wM62)) from by
  dsimp [fN0,wM94,wM93,wM90,wM62,id,save,keep]
  exact save _).val
def wN95 : Nat := (show Entry (keep (fN0 wM95 wM94 ||| wM91 ||| wM63)) from by
  dsimp [fN0,wM95,wM94,wM91,wM63,id,save,keep]
  exact save _).val
def wN96 : Nat := (show Entry (keep (fN0 wM96 wM95 ||| wM92 ||| wM64)) from by
  dsimp [fN0,wM96,wM95,wM92,wM64,id,save,keep]
  exact save _).val
def wN97 : Nat := (show Entry (keep (fN0 wM97 wM96 ||| wM93 ||| wM65)) from by
  dsimp [fN0,wM97,wM96,wM93,wM65,id,save,keep]
  exact save _).val
def wN98 : Nat := (show Entry (keep (fN0 wM98 wM97 ||| wM94 ||| wM66)) from by
  dsimp [fN0,wM98,wM97,wM94,wM66,id,save,keep]
  exact save _).val
def wN99 : Nat := (show Entry (keep (fN0 wM99 wM98 ||| wM95 ||| wM67)) from by
  dsimp [fN0,wM99,wM98,wM95,wM67,id,save,keep]
  exact save _).val
def wN100 : Nat := (show Entry (keep (fN0 wM100 wM99 ||| wM96 ||| wM68)) from by
  dsimp [fN0,wM100,wM99,wM96,wM68,id,save,keep]
  exact save _).val
def wN101 : Nat := (show Entry (keep (fN0 wM101 wM100 ||| wM97 ||| wM69)) from by
  dsimp [fN0,wM101,wM100,wM97,wM69,id,save,keep]
  exact save _).val
def wN102 : Nat := (show Entry (keep (fN0 wM102 wM101 ||| wM98 ||| wM70)) from by
  dsimp [fN0,wM102,wM101,wM98,wM70,id,save,keep]
  exact save _).val
def wN103 : Nat := (show Entry (keep (fN0 wM103 wM102 ||| wM99 ||| wM71)) from by
  dsimp [fN0,wM103,wM102,wM99,wM71,id,save,keep]
  exact save _).val
def wN104 : Nat := (show Entry (keep (fN0 wM104 wM103 ||| wM100 ||| wM72)) from by
  dsimp [fN0,wM104,wM103,wM100,wM72,id,save,keep]
  exact save _).val
def wN105 : Nat := (show Entry (keep (fN0 wM105 wM104 ||| wM101 ||| wM73)) from by
  dsimp [fN0,wM105,wM104,wM101,wM73,id,save,keep]
  exact save _).val
def wN106 : Nat := (show Entry (keep (fN0 wM106 wM105 ||| wM102 ||| wM74)) from by
  dsimp [fN0,wM106,wM105,wM102,wM74,id,save,keep]
  exact save _).val
def wN107 : Nat := (show Entry (keep (fN0 wM107 wM106 ||| wM103 ||| wM75)) from by
  dsimp [fN0,wM107,wM106,wM103,wM75,id,save,keep]
  exact save _).val
def wN108 : Nat := (show Entry (keep (fN0 wM108 wM107 ||| wM104 ||| wM76)) from by
  dsimp [fN0,wM108,wM107,wM104,wM76,id,save,keep]
  exact save _).val
def wN109 : Nat := (show Entry (keep (fN0 wM109 wM108 ||| wM105 ||| wM77)) from by
  dsimp [fN0,wM109,wM108,wM105,wM77,id,save,keep]
  exact save _).val
def wN110 : Nat := (show Entry (keep (fN0 wM110 wM109 ||| wM106 ||| wM78)) from by
  dsimp [fN0,wM110,wM109,wM106,wM78,id,save,keep]
  exact save _).val
def wN111 : Nat := (show Entry (keep (fN0 wM111 wM110 ||| wM107 ||| wM79)) from by
  dsimp [fN0,wM111,wM110,wM107,wM79,id,save,keep]
  exact save _).val
def wN112 : Nat := (show Entry (keep (fN0 wM112 wM111 ||| wM108 ||| wM80)) from by
  dsimp [fN0,wM112,wM111,wM108,wM80,id,save,keep]
  exact save _).val
def wN113 : Nat := (show Entry (keep (fN0 wM113 wM112 ||| wM109 ||| wM81)) from by
  dsimp [fN0,wM113,wM112,wM109,wM81,id,save,keep]
  exact save _).val
def wN114 : Nat := (show Entry (keep (fN0 wM114 wM113 ||| wM110 ||| wM82)) from by
  dsimp [fN0,wM114,wM113,wM110,wM82,id,save,keep]
  exact save _).val
def wN115 : Nat := (show Entry (keep (fN0 wM115 wM114 ||| wM111 ||| wM83)) from by
  dsimp [fN0,wM115,wM114,wM111,wM83,id,save,keep]
  exact save _).val
def wN116 : Nat := (show Entry (keep (fN0 wM116 wM115 ||| wM112 ||| wM84)) from by
  dsimp [fN0,wM116,wM115,wM112,wM84,id,save,keep]
  exact save _).val
def wN117 : Nat := (show Entry (keep (fN0 wM117 wM116 ||| wM113 ||| wM85)) from by
  dsimp [fN0,wM117,wM116,wM113,wM85,id,save,keep]
  exact save _).val
def wN118 : Nat := (show Entry (keep (fN0 wM118 wM117 ||| wM114 ||| wM86)) from by
  dsimp [fN0,wM118,wM117,wM114,wM86,id,save,keep]
  exact save _).val
def wN119 : Nat := (show Entry (keep (fN0 wM119 wM118 ||| wM115 ||| wM87)) from by
  dsimp [fN0,wM119,wM118,wM115,wM87,id,save,keep]
  exact save _).val
def wN120 : Nat := (show Entry (keep (fN0 wM120 wM119 ||| wM116 ||| wM88)) from by
  dsimp [fN0,wM120,wM119,wM116,wM88,id,save,keep]
  exact save _).val
def wN121 : Nat := (show Entry (keep (fN0 wM121 wM120 ||| wM117 ||| wM89)) from by
  dsimp [fN0,wM121,wM120,wM117,wM89,id,save,keep]
  exact save _).val
def wN122 : Nat := (show Entry (keep (fN0 wM122 wM121 ||| wM118 ||| wM90)) from by
  dsimp [fN0,wM122,wM121,wM118,wM90,id,save,keep]
  exact save _).val
def wN123 : Nat := (show Entry (keep (fN0 wM123 wM122 ||| wM119 ||| wM91)) from by
  dsimp [fN0,wM123,wM122,wM119,wM91,id,save,keep]
  exact save _).val
def wN124 : Nat := (show Entry (keep (fN0 wM124 wM123 ||| wM120 ||| wM92)) from by
  dsimp [fN0,wM124,wM123,wM120,wM92,id,save,keep]
  exact save _).val
def wN125 : Nat := (show Entry (keep (fN0 wM125 wM124 ||| wM121 ||| wM93)) from by
  dsimp [fN0,wM125,wM124,wM121,wM93,id,save,keep]
  exact save _).val
def wN126 : Nat := (show Entry (keep (fN0 wM126 wM125 ||| wM122 ||| wM94)) from by
  dsimp [fN0,wM126,wM125,wM122,wM94,id,save,keep]
  exact save _).val
def wN127 : Nat := (show Entry (keep (fN0 wM127 wM126 ||| wM123 ||| wM95)) from by
  dsimp [fN0,wM127,wM126,wM123,wM95,id,save,keep]
  exact save _).val
def rN : List Nat := [wN0,wN1,wN2,wN3,wN4,wN5,wN6,wN7,wN8,wN9,wN10,wN11,wN12,wN13,wN14,wN15,wN16,wN17,wN18,wN19,wN20,wN21,wN22,wN23,wN24,wN25,wN26,wN27,wN28,wN29,wN30,wN31,wN32,wN33,wN34,wN35,wN36,wN37,wN38,wN39,wN40,wN41,wN42,wN43,wN44,wN45,wN46,wN47,wN48,wN49,wN50,wN51,wN52,wN53,wN54,wN55,wN56,wN57,wN58,wN59,wN60,wN61,wN62,wN63,wN64,wN65,wN66,wN67,wN68,wN69,wN70,wN71,wN72,wN73,wN74,wN75,wN76,wN77,wN78,wN79,wN80,wN81,wN82,wN83,wN84,wN85,wN86,wN87,wN88,wN89,wN90,wN91,wN92,wN93,wN94,wN95,wN96,wN97,wN98,wN99,wN100,wN101,wN102,wN103,wN104,wN105,wN106,wN107,wN108,wN109,wN110,wN111,wN112,wN113,wN114,wN115,wN116,wN117,wN118,wN119,wN120,wN121,wN122,wN123,wN124,wN125,wN126,wN127]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tN : Segment 33554432 rM m3 rN 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hN : Holds 33554432 128 [m3,m5,m6,m0,m4,m7,m10,m13,m11,m9,m12,m8,m16] rN := stage _ _ (by decide) _ _ _ _ hM tN
#print axioms hN
def fO0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 4) ||| (a <<< 16) ||| (a <<< 64) ||| (a <<< 256) ||| (a <<< 1024) ||| (a <<< 4096) ||| (a <<< 16384) ||| (a <<< 65536) ||| (a <<< 262144) ||| (a <<< 1048576) ||| (a <<< 4194304) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554428) ||| (b >>> 33554416) ||| (b >>> 33554368) ||| (b >>> 33554176) ||| (b >>> 33553408) ||| (b >>> 33550336) ||| (b >>> 33538048) ||| (b >>> 33488896) ||| (b >>> 33292288) ||| (b >>> 32505856) ||| (b >>> 29360128) ||| (b >>> 16777216)
def wO0 : Nat := (show Entry (keep (fO0 wN0 0)) from by
  dsimp [fO0,wN0,id,save,keep]
  exact save _).val
def wO1 : Nat := (show Entry (keep (fO0 wN1 wN0)) from by
  dsimp [fO0,wN1,wN0,id,save,keep]
  exact save _).val
def wO2 : Nat := (show Entry (keep (fO0 wN2 wN1 ||| wN0)) from by
  dsimp [fO0,wN2,wN1,wN0,id,save,keep]
  exact save _).val
def wO3 : Nat := (show Entry (keep (fO0 wN3 wN2 ||| wN1)) from by
  dsimp [fO0,wN3,wN2,wN1,id,save,keep]
  exact save _).val
def wO4 : Nat := (show Entry (keep (fO0 wN4 wN3 ||| wN2)) from by
  dsimp [fO0,wN4,wN3,wN2,id,save,keep]
  exact save _).val
def wO5 : Nat := (show Entry (keep (fO0 wN5 wN4 ||| wN3)) from by
  dsimp [fO0,wN5,wN4,wN3,id,save,keep]
  exact save _).val
def wO6 : Nat := (show Entry (keep (fO0 wN6 wN5 ||| wN4)) from by
  dsimp [fO0,wN6,wN5,wN4,id,save,keep]
  exact save _).val
def wO7 : Nat := (show Entry (keep (fO0 wN7 wN6 ||| wN5)) from by
  dsimp [fO0,wN7,wN6,wN5,id,save,keep]
  exact save _).val
def wO8 : Nat := (show Entry (keep (fO0 wN8 wN7 ||| wN6 ||| wN0)) from by
  dsimp [fO0,wN8,wN7,wN6,wN0,id,save,keep]
  exact save _).val
def wO9 : Nat := (show Entry (keep (fO0 wN9 wN8 ||| wN7 ||| wN1)) from by
  dsimp [fO0,wN9,wN8,wN7,wN1,id,save,keep]
  exact save _).val
def wO10 : Nat := (show Entry (keep (fO0 wN10 wN9 ||| wN8 ||| wN2)) from by
  dsimp [fO0,wN10,wN9,wN8,wN2,id,save,keep]
  exact save _).val
def wO11 : Nat := (show Entry (keep (fO0 wN11 wN10 ||| wN9 ||| wN3)) from by
  dsimp [fO0,wN11,wN10,wN9,wN3,id,save,keep]
  exact save _).val
def wO12 : Nat := (show Entry (keep (fO0 wN12 wN11 ||| wN10 ||| wN4)) from by
  dsimp [fO0,wN12,wN11,wN10,wN4,id,save,keep]
  exact save _).val
def wO13 : Nat := (show Entry (keep (fO0 wN13 wN12 ||| wN11 ||| wN5)) from by
  dsimp [fO0,wN13,wN12,wN11,wN5,id,save,keep]
  exact save _).val
def wO14 : Nat := (show Entry (keep (fO0 wN14 wN13 ||| wN12 ||| wN6)) from by
  dsimp [fO0,wN14,wN13,wN12,wN6,id,save,keep]
  exact save _).val
def wO15 : Nat := (show Entry (keep (fO0 wN15 wN14 ||| wN13 ||| wN7)) from by
  dsimp [fO0,wN15,wN14,wN13,wN7,id,save,keep]
  exact save _).val
def wO16 : Nat := (show Entry (keep (fO0 wN16 wN15 ||| wN14 ||| wN8)) from by
  dsimp [fO0,wN16,wN15,wN14,wN8,id,save,keep]
  exact save _).val
def wO17 : Nat := (show Entry (keep (fO0 wN17 wN16 ||| wN15 ||| wN9)) from by
  dsimp [fO0,wN17,wN16,wN15,wN9,id,save,keep]
  exact save _).val
def wO18 : Nat := (show Entry (keep (fO0 wN18 wN17 ||| wN16 ||| wN10)) from by
  dsimp [fO0,wN18,wN17,wN16,wN10,id,save,keep]
  exact save _).val
def wO19 : Nat := (show Entry (keep (fO0 wN19 wN18 ||| wN17 ||| wN11)) from by
  dsimp [fO0,wN19,wN18,wN17,wN11,id,save,keep]
  exact save _).val
def wO20 : Nat := (show Entry (keep (fO0 wN20 wN19 ||| wN18 ||| wN12)) from by
  dsimp [fO0,wN20,wN19,wN18,wN12,id,save,keep]
  exact save _).val
def wO21 : Nat := (show Entry (keep (fO0 wN21 wN20 ||| wN19 ||| wN13)) from by
  dsimp [fO0,wN21,wN20,wN19,wN13,id,save,keep]
  exact save _).val
def wO22 : Nat := (show Entry (keep (fO0 wN22 wN21 ||| wN20 ||| wN14)) from by
  dsimp [fO0,wN22,wN21,wN20,wN14,id,save,keep]
  exact save _).val
def wO23 : Nat := (show Entry (keep (fO0 wN23 wN22 ||| wN21 ||| wN15)) from by
  dsimp [fO0,wN23,wN22,wN21,wN15,id,save,keep]
  exact save _).val
def wO24 : Nat := (show Entry (keep (fO0 wN24 wN23 ||| wN22 ||| wN16)) from by
  dsimp [fO0,wN24,wN23,wN22,wN16,id,save,keep]
  exact save _).val
def wO25 : Nat := (show Entry (keep (fO0 wN25 wN24 ||| wN23 ||| wN17)) from by
  dsimp [fO0,wN25,wN24,wN23,wN17,id,save,keep]
  exact save _).val
def wO26 : Nat := (show Entry (keep (fO0 wN26 wN25 ||| wN24 ||| wN18)) from by
  dsimp [fO0,wN26,wN25,wN24,wN18,id,save,keep]
  exact save _).val
def wO27 : Nat := (show Entry (keep (fO0 wN27 wN26 ||| wN25 ||| wN19)) from by
  dsimp [fO0,wN27,wN26,wN25,wN19,id,save,keep]
  exact save _).val
def wO28 : Nat := (show Entry (keep (fO0 wN28 wN27 ||| wN26 ||| wN20)) from by
  dsimp [fO0,wN28,wN27,wN26,wN20,id,save,keep]
  exact save _).val
def wO29 : Nat := (show Entry (keep (fO0 wN29 wN28 ||| wN27 ||| wN21)) from by
  dsimp [fO0,wN29,wN28,wN27,wN21,id,save,keep]
  exact save _).val
def wO30 : Nat := (show Entry (keep (fO0 wN30 wN29 ||| wN28 ||| wN22)) from by
  dsimp [fO0,wN30,wN29,wN28,wN22,id,save,keep]
  exact save _).val
def wO31 : Nat := (show Entry (keep (fO0 wN31 wN30 ||| wN29 ||| wN23)) from by
  dsimp [fO0,wN31,wN30,wN29,wN23,id,save,keep]
  exact save _).val
def wO32 : Nat := (show Entry (keep (fO0 wN32 wN31 ||| wN30 ||| wN24 ||| wN0)) from by
  dsimp [fO0,wN32,wN31,wN30,wN24,wN0,id,save,keep]
  exact save _).val
def wO33 : Nat := (show Entry (keep (fO0 wN33 wN32 ||| wN31 ||| wN25 ||| wN1)) from by
  dsimp [fO0,wN33,wN32,wN31,wN25,wN1,id,save,keep]
  exact save _).val
def wO34 : Nat := (show Entry (keep (fO0 wN34 wN33 ||| wN32 ||| wN26 ||| wN2)) from by
  dsimp [fO0,wN34,wN33,wN32,wN26,wN2,id,save,keep]
  exact save _).val
def wO35 : Nat := (show Entry (keep (fO0 wN35 wN34 ||| wN33 ||| wN27 ||| wN3)) from by
  dsimp [fO0,wN35,wN34,wN33,wN27,wN3,id,save,keep]
  exact save _).val
def wO36 : Nat := (show Entry (keep (fO0 wN36 wN35 ||| wN34 ||| wN28 ||| wN4)) from by
  dsimp [fO0,wN36,wN35,wN34,wN28,wN4,id,save,keep]
  exact save _).val
def wO37 : Nat := (show Entry (keep (fO0 wN37 wN36 ||| wN35 ||| wN29 ||| wN5)) from by
  dsimp [fO0,wN37,wN36,wN35,wN29,wN5,id,save,keep]
  exact save _).val
def wO38 : Nat := (show Entry (keep (fO0 wN38 wN37 ||| wN36 ||| wN30 ||| wN6)) from by
  dsimp [fO0,wN38,wN37,wN36,wN30,wN6,id,save,keep]
  exact save _).val
def wO39 : Nat := (show Entry (keep (fO0 wN39 wN38 ||| wN37 ||| wN31 ||| wN7)) from by
  dsimp [fO0,wN39,wN38,wN37,wN31,wN7,id,save,keep]
  exact save _).val
def wO40 : Nat := (show Entry (keep (fO0 wN40 wN39 ||| wN38 ||| wN32 ||| wN8)) from by
  dsimp [fO0,wN40,wN39,wN38,wN32,wN8,id,save,keep]
  exact save _).val
def wO41 : Nat := (show Entry (keep (fO0 wN41 wN40 ||| wN39 ||| wN33 ||| wN9)) from by
  dsimp [fO0,wN41,wN40,wN39,wN33,wN9,id,save,keep]
  exact save _).val
def wO42 : Nat := (show Entry (keep (fO0 wN42 wN41 ||| wN40 ||| wN34 ||| wN10)) from by
  dsimp [fO0,wN42,wN41,wN40,wN34,wN10,id,save,keep]
  exact save _).val
def wO43 : Nat := (show Entry (keep (fO0 wN43 wN42 ||| wN41 ||| wN35 ||| wN11)) from by
  dsimp [fO0,wN43,wN42,wN41,wN35,wN11,id,save,keep]
  exact save _).val
def wO44 : Nat := (show Entry (keep (fO0 wN44 wN43 ||| wN42 ||| wN36 ||| wN12)) from by
  dsimp [fO0,wN44,wN43,wN42,wN36,wN12,id,save,keep]
  exact save _).val
def wO45 : Nat := (show Entry (keep (fO0 wN45 wN44 ||| wN43 ||| wN37 ||| wN13)) from by
  dsimp [fO0,wN45,wN44,wN43,wN37,wN13,id,save,keep]
  exact save _).val
def wO46 : Nat := (show Entry (keep (fO0 wN46 wN45 ||| wN44 ||| wN38 ||| wN14)) from by
  dsimp [fO0,wN46,wN45,wN44,wN38,wN14,id,save,keep]
  exact save _).val
def wO47 : Nat := (show Entry (keep (fO0 wN47 wN46 ||| wN45 ||| wN39 ||| wN15)) from by
  dsimp [fO0,wN47,wN46,wN45,wN39,wN15,id,save,keep]
  exact save _).val
def wO48 : Nat := (show Entry (keep (fO0 wN48 wN47 ||| wN46 ||| wN40 ||| wN16)) from by
  dsimp [fO0,wN48,wN47,wN46,wN40,wN16,id,save,keep]
  exact save _).val
def wO49 : Nat := (show Entry (keep (fO0 wN49 wN48 ||| wN47 ||| wN41 ||| wN17)) from by
  dsimp [fO0,wN49,wN48,wN47,wN41,wN17,id,save,keep]
  exact save _).val
def wO50 : Nat := (show Entry (keep (fO0 wN50 wN49 ||| wN48 ||| wN42 ||| wN18)) from by
  dsimp [fO0,wN50,wN49,wN48,wN42,wN18,id,save,keep]
  exact save _).val
def wO51 : Nat := (show Entry (keep (fO0 wN51 wN50 ||| wN49 ||| wN43 ||| wN19)) from by
  dsimp [fO0,wN51,wN50,wN49,wN43,wN19,id,save,keep]
  exact save _).val
def wO52 : Nat := (show Entry (keep (fO0 wN52 wN51 ||| wN50 ||| wN44 ||| wN20)) from by
  dsimp [fO0,wN52,wN51,wN50,wN44,wN20,id,save,keep]
  exact save _).val
def wO53 : Nat := (show Entry (keep (fO0 wN53 wN52 ||| wN51 ||| wN45 ||| wN21)) from by
  dsimp [fO0,wN53,wN52,wN51,wN45,wN21,id,save,keep]
  exact save _).val
def wO54 : Nat := (show Entry (keep (fO0 wN54 wN53 ||| wN52 ||| wN46 ||| wN22)) from by
  dsimp [fO0,wN54,wN53,wN52,wN46,wN22,id,save,keep]
  exact save _).val
def wO55 : Nat := (show Entry (keep (fO0 wN55 wN54 ||| wN53 ||| wN47 ||| wN23)) from by
  dsimp [fO0,wN55,wN54,wN53,wN47,wN23,id,save,keep]
  exact save _).val
def wO56 : Nat := (show Entry (keep (fO0 wN56 wN55 ||| wN54 ||| wN48 ||| wN24)) from by
  dsimp [fO0,wN56,wN55,wN54,wN48,wN24,id,save,keep]
  exact save _).val
def wO57 : Nat := (show Entry (keep (fO0 wN57 wN56 ||| wN55 ||| wN49 ||| wN25)) from by
  dsimp [fO0,wN57,wN56,wN55,wN49,wN25,id,save,keep]
  exact save _).val
def wO58 : Nat := (show Entry (keep (fO0 wN58 wN57 ||| wN56 ||| wN50 ||| wN26)) from by
  dsimp [fO0,wN58,wN57,wN56,wN50,wN26,id,save,keep]
  exact save _).val
def wO59 : Nat := (show Entry (keep (fO0 wN59 wN58 ||| wN57 ||| wN51 ||| wN27)) from by
  dsimp [fO0,wN59,wN58,wN57,wN51,wN27,id,save,keep]
  exact save _).val
def wO60 : Nat := (show Entry (keep (fO0 wN60 wN59 ||| wN58 ||| wN52 ||| wN28)) from by
  dsimp [fO0,wN60,wN59,wN58,wN52,wN28,id,save,keep]
  exact save _).val
def wO61 : Nat := (show Entry (keep (fO0 wN61 wN60 ||| wN59 ||| wN53 ||| wN29)) from by
  dsimp [fO0,wN61,wN60,wN59,wN53,wN29,id,save,keep]
  exact save _).val
def wO62 : Nat := (show Entry (keep (fO0 wN62 wN61 ||| wN60 ||| wN54 ||| wN30)) from by
  dsimp [fO0,wN62,wN61,wN60,wN54,wN30,id,save,keep]
  exact save _).val
def wO63 : Nat := (show Entry (keep (fO0 wN63 wN62 ||| wN61 ||| wN55 ||| wN31)) from by
  dsimp [fO0,wN63,wN62,wN61,wN55,wN31,id,save,keep]
  exact save _).val
def wO64 : Nat := (show Entry (keep (fO0 wN64 wN63 ||| wN62 ||| wN56 ||| wN32)) from by
  dsimp [fO0,wN64,wN63,wN62,wN56,wN32,id,save,keep]
  exact save _).val
def wO65 : Nat := (show Entry (keep (fO0 wN65 wN64 ||| wN63 ||| wN57 ||| wN33)) from by
  dsimp [fO0,wN65,wN64,wN63,wN57,wN33,id,save,keep]
  exact save _).val
def wO66 : Nat := (show Entry (keep (fO0 wN66 wN65 ||| wN64 ||| wN58 ||| wN34)) from by
  dsimp [fO0,wN66,wN65,wN64,wN58,wN34,id,save,keep]
  exact save _).val
def wO67 : Nat := (show Entry (keep (fO0 wN67 wN66 ||| wN65 ||| wN59 ||| wN35)) from by
  dsimp [fO0,wN67,wN66,wN65,wN59,wN35,id,save,keep]
  exact save _).val
def wO68 : Nat := (show Entry (keep (fO0 wN68 wN67 ||| wN66 ||| wN60 ||| wN36)) from by
  dsimp [fO0,wN68,wN67,wN66,wN60,wN36,id,save,keep]
  exact save _).val
def wO69 : Nat := (show Entry (keep (fO0 wN69 wN68 ||| wN67 ||| wN61 ||| wN37)) from by
  dsimp [fO0,wN69,wN68,wN67,wN61,wN37,id,save,keep]
  exact save _).val
def wO70 : Nat := (show Entry (keep (fO0 wN70 wN69 ||| wN68 ||| wN62 ||| wN38)) from by
  dsimp [fO0,wN70,wN69,wN68,wN62,wN38,id,save,keep]
  exact save _).val
def wO71 : Nat := (show Entry (keep (fO0 wN71 wN70 ||| wN69 ||| wN63 ||| wN39)) from by
  dsimp [fO0,wN71,wN70,wN69,wN63,wN39,id,save,keep]
  exact save _).val
def wO72 : Nat := (show Entry (keep (fO0 wN72 wN71 ||| wN70 ||| wN64 ||| wN40)) from by
  dsimp [fO0,wN72,wN71,wN70,wN64,wN40,id,save,keep]
  exact save _).val
def wO73 : Nat := (show Entry (keep (fO0 wN73 wN72 ||| wN71 ||| wN65 ||| wN41)) from by
  dsimp [fO0,wN73,wN72,wN71,wN65,wN41,id,save,keep]
  exact save _).val
def wO74 : Nat := (show Entry (keep (fO0 wN74 wN73 ||| wN72 ||| wN66 ||| wN42)) from by
  dsimp [fO0,wN74,wN73,wN72,wN66,wN42,id,save,keep]
  exact save _).val
def wO75 : Nat := (show Entry (keep (fO0 wN75 wN74 ||| wN73 ||| wN67 ||| wN43)) from by
  dsimp [fO0,wN75,wN74,wN73,wN67,wN43,id,save,keep]
  exact save _).val
def wO76 : Nat := (show Entry (keep (fO0 wN76 wN75 ||| wN74 ||| wN68 ||| wN44)) from by
  dsimp [fO0,wN76,wN75,wN74,wN68,wN44,id,save,keep]
  exact save _).val
def wO77 : Nat := (show Entry (keep (fO0 wN77 wN76 ||| wN75 ||| wN69 ||| wN45)) from by
  dsimp [fO0,wN77,wN76,wN75,wN69,wN45,id,save,keep]
  exact save _).val
def wO78 : Nat := (show Entry (keep (fO0 wN78 wN77 ||| wN76 ||| wN70 ||| wN46)) from by
  dsimp [fO0,wN78,wN77,wN76,wN70,wN46,id,save,keep]
  exact save _).val
def wO79 : Nat := (show Entry (keep (fO0 wN79 wN78 ||| wN77 ||| wN71 ||| wN47)) from by
  dsimp [fO0,wN79,wN78,wN77,wN71,wN47,id,save,keep]
  exact save _).val
def wO80 : Nat := (show Entry (keep (fO0 wN80 wN79 ||| wN78 ||| wN72 ||| wN48)) from by
  dsimp [fO0,wN80,wN79,wN78,wN72,wN48,id,save,keep]
  exact save _).val
def wO81 : Nat := (show Entry (keep (fO0 wN81 wN80 ||| wN79 ||| wN73 ||| wN49)) from by
  dsimp [fO0,wN81,wN80,wN79,wN73,wN49,id,save,keep]
  exact save _).val
def wO82 : Nat := (show Entry (keep (fO0 wN82 wN81 ||| wN80 ||| wN74 ||| wN50)) from by
  dsimp [fO0,wN82,wN81,wN80,wN74,wN50,id,save,keep]
  exact save _).val
def wO83 : Nat := (show Entry (keep (fO0 wN83 wN82 ||| wN81 ||| wN75 ||| wN51)) from by
  dsimp [fO0,wN83,wN82,wN81,wN75,wN51,id,save,keep]
  exact save _).val
def wO84 : Nat := (show Entry (keep (fO0 wN84 wN83 ||| wN82 ||| wN76 ||| wN52)) from by
  dsimp [fO0,wN84,wN83,wN82,wN76,wN52,id,save,keep]
  exact save _).val
def wO85 : Nat := (show Entry (keep (fO0 wN85 wN84 ||| wN83 ||| wN77 ||| wN53)) from by
  dsimp [fO0,wN85,wN84,wN83,wN77,wN53,id,save,keep]
  exact save _).val
def wO86 : Nat := (show Entry (keep (fO0 wN86 wN85 ||| wN84 ||| wN78 ||| wN54)) from by
  dsimp [fO0,wN86,wN85,wN84,wN78,wN54,id,save,keep]
  exact save _).val
def wO87 : Nat := (show Entry (keep (fO0 wN87 wN86 ||| wN85 ||| wN79 ||| wN55)) from by
  dsimp [fO0,wN87,wN86,wN85,wN79,wN55,id,save,keep]
  exact save _).val
def wO88 : Nat := (show Entry (keep (fO0 wN88 wN87 ||| wN86 ||| wN80 ||| wN56)) from by
  dsimp [fO0,wN88,wN87,wN86,wN80,wN56,id,save,keep]
  exact save _).val
def wO89 : Nat := (show Entry (keep (fO0 wN89 wN88 ||| wN87 ||| wN81 ||| wN57)) from by
  dsimp [fO0,wN89,wN88,wN87,wN81,wN57,id,save,keep]
  exact save _).val
def wO90 : Nat := (show Entry (keep (fO0 wN90 wN89 ||| wN88 ||| wN82 ||| wN58)) from by
  dsimp [fO0,wN90,wN89,wN88,wN82,wN58,id,save,keep]
  exact save _).val
def wO91 : Nat := (show Entry (keep (fO0 wN91 wN90 ||| wN89 ||| wN83 ||| wN59)) from by
  dsimp [fO0,wN91,wN90,wN89,wN83,wN59,id,save,keep]
  exact save _).val
def wO92 : Nat := (show Entry (keep (fO0 wN92 wN91 ||| wN90 ||| wN84 ||| wN60)) from by
  dsimp [fO0,wN92,wN91,wN90,wN84,wN60,id,save,keep]
  exact save _).val
def wO93 : Nat := (show Entry (keep (fO0 wN93 wN92 ||| wN91 ||| wN85 ||| wN61)) from by
  dsimp [fO0,wN93,wN92,wN91,wN85,wN61,id,save,keep]
  exact save _).val
def wO94 : Nat := (show Entry (keep (fO0 wN94 wN93 ||| wN92 ||| wN86 ||| wN62)) from by
  dsimp [fO0,wN94,wN93,wN92,wN86,wN62,id,save,keep]
  exact save _).val
def wO95 : Nat := (show Entry (keep (fO0 wN95 wN94 ||| wN93 ||| wN87 ||| wN63)) from by
  dsimp [fO0,wN95,wN94,wN93,wN87,wN63,id,save,keep]
  exact save _).val
def wO96 : Nat := (show Entry (keep (fO0 wN96 wN95 ||| wN94 ||| wN88 ||| wN64)) from by
  dsimp [fO0,wN96,wN95,wN94,wN88,wN64,id,save,keep]
  exact save _).val
def wO97 : Nat := (show Entry (keep (fO0 wN97 wN96 ||| wN95 ||| wN89 ||| wN65)) from by
  dsimp [fO0,wN97,wN96,wN95,wN89,wN65,id,save,keep]
  exact save _).val
def wO98 : Nat := (show Entry (keep (fO0 wN98 wN97 ||| wN96 ||| wN90 ||| wN66)) from by
  dsimp [fO0,wN98,wN97,wN96,wN90,wN66,id,save,keep]
  exact save _).val
def wO99 : Nat := (show Entry (keep (fO0 wN99 wN98 ||| wN97 ||| wN91 ||| wN67)) from by
  dsimp [fO0,wN99,wN98,wN97,wN91,wN67,id,save,keep]
  exact save _).val
def wO100 : Nat := (show Entry (keep (fO0 wN100 wN99 ||| wN98 ||| wN92 ||| wN68)) from by
  dsimp [fO0,wN100,wN99,wN98,wN92,wN68,id,save,keep]
  exact save _).val
def wO101 : Nat := (show Entry (keep (fO0 wN101 wN100 ||| wN99 ||| wN93 ||| wN69)) from by
  dsimp [fO0,wN101,wN100,wN99,wN93,wN69,id,save,keep]
  exact save _).val
def wO102 : Nat := (show Entry (keep (fO0 wN102 wN101 ||| wN100 ||| wN94 ||| wN70)) from by
  dsimp [fO0,wN102,wN101,wN100,wN94,wN70,id,save,keep]
  exact save _).val
def wO103 : Nat := (show Entry (keep (fO0 wN103 wN102 ||| wN101 ||| wN95 ||| wN71)) from by
  dsimp [fO0,wN103,wN102,wN101,wN95,wN71,id,save,keep]
  exact save _).val
def wO104 : Nat := (show Entry (keep (fO0 wN104 wN103 ||| wN102 ||| wN96 ||| wN72)) from by
  dsimp [fO0,wN104,wN103,wN102,wN96,wN72,id,save,keep]
  exact save _).val
def wO105 : Nat := (show Entry (keep (fO0 wN105 wN104 ||| wN103 ||| wN97 ||| wN73)) from by
  dsimp [fO0,wN105,wN104,wN103,wN97,wN73,id,save,keep]
  exact save _).val
def wO106 : Nat := (show Entry (keep (fO0 wN106 wN105 ||| wN104 ||| wN98 ||| wN74)) from by
  dsimp [fO0,wN106,wN105,wN104,wN98,wN74,id,save,keep]
  exact save _).val
def wO107 : Nat := (show Entry (keep (fO0 wN107 wN106 ||| wN105 ||| wN99 ||| wN75)) from by
  dsimp [fO0,wN107,wN106,wN105,wN99,wN75,id,save,keep]
  exact save _).val
def wO108 : Nat := (show Entry (keep (fO0 wN108 wN107 ||| wN106 ||| wN100 ||| wN76)) from by
  dsimp [fO0,wN108,wN107,wN106,wN100,wN76,id,save,keep]
  exact save _).val
def wO109 : Nat := (show Entry (keep (fO0 wN109 wN108 ||| wN107 ||| wN101 ||| wN77)) from by
  dsimp [fO0,wN109,wN108,wN107,wN101,wN77,id,save,keep]
  exact save _).val
def wO110 : Nat := (show Entry (keep (fO0 wN110 wN109 ||| wN108 ||| wN102 ||| wN78)) from by
  dsimp [fO0,wN110,wN109,wN108,wN102,wN78,id,save,keep]
  exact save _).val
def wO111 : Nat := (show Entry (keep (fO0 wN111 wN110 ||| wN109 ||| wN103 ||| wN79)) from by
  dsimp [fO0,wN111,wN110,wN109,wN103,wN79,id,save,keep]
  exact save _).val
def wO112 : Nat := (show Entry (keep (fO0 wN112 wN111 ||| wN110 ||| wN104 ||| wN80)) from by
  dsimp [fO0,wN112,wN111,wN110,wN104,wN80,id,save,keep]
  exact save _).val
def wO113 : Nat := (show Entry (keep (fO0 wN113 wN112 ||| wN111 ||| wN105 ||| wN81)) from by
  dsimp [fO0,wN113,wN112,wN111,wN105,wN81,id,save,keep]
  exact save _).val
def wO114 : Nat := (show Entry (keep (fO0 wN114 wN113 ||| wN112 ||| wN106 ||| wN82)) from by
  dsimp [fO0,wN114,wN113,wN112,wN106,wN82,id,save,keep]
  exact save _).val
def wO115 : Nat := (show Entry (keep (fO0 wN115 wN114 ||| wN113 ||| wN107 ||| wN83)) from by
  dsimp [fO0,wN115,wN114,wN113,wN107,wN83,id,save,keep]
  exact save _).val
def wO116 : Nat := (show Entry (keep (fO0 wN116 wN115 ||| wN114 ||| wN108 ||| wN84)) from by
  dsimp [fO0,wN116,wN115,wN114,wN108,wN84,id,save,keep]
  exact save _).val
def wO117 : Nat := (show Entry (keep (fO0 wN117 wN116 ||| wN115 ||| wN109 ||| wN85)) from by
  dsimp [fO0,wN117,wN116,wN115,wN109,wN85,id,save,keep]
  exact save _).val
def wO118 : Nat := (show Entry (keep (fO0 wN118 wN117 ||| wN116 ||| wN110 ||| wN86)) from by
  dsimp [fO0,wN118,wN117,wN116,wN110,wN86,id,save,keep]
  exact save _).val
def wO119 : Nat := (show Entry (keep (fO0 wN119 wN118 ||| wN117 ||| wN111 ||| wN87)) from by
  dsimp [fO0,wN119,wN118,wN117,wN111,wN87,id,save,keep]
  exact save _).val
def wO120 : Nat := (show Entry (keep (fO0 wN120 wN119 ||| wN118 ||| wN112 ||| wN88)) from by
  dsimp [fO0,wN120,wN119,wN118,wN112,wN88,id,save,keep]
  exact save _).val
def wO121 : Nat := (show Entry (keep (fO0 wN121 wN120 ||| wN119 ||| wN113 ||| wN89)) from by
  dsimp [fO0,wN121,wN120,wN119,wN113,wN89,id,save,keep]
  exact save _).val
def wO122 : Nat := (show Entry (keep (fO0 wN122 wN121 ||| wN120 ||| wN114 ||| wN90)) from by
  dsimp [fO0,wN122,wN121,wN120,wN114,wN90,id,save,keep]
  exact save _).val
def wO123 : Nat := (show Entry (keep (fO0 wN123 wN122 ||| wN121 ||| wN115 ||| wN91)) from by
  dsimp [fO0,wN123,wN122,wN121,wN115,wN91,id,save,keep]
  exact save _).val
def wO124 : Nat := (show Entry (keep (fO0 wN124 wN123 ||| wN122 ||| wN116 ||| wN92)) from by
  dsimp [fO0,wN124,wN123,wN122,wN116,wN92,id,save,keep]
  exact save _).val
def wO125 : Nat := (show Entry (keep (fO0 wN125 wN124 ||| wN123 ||| wN117 ||| wN93)) from by
  dsimp [fO0,wN125,wN124,wN123,wN117,wN93,id,save,keep]
  exact save _).val
def wO126 : Nat := (show Entry (keep (fO0 wN126 wN125 ||| wN124 ||| wN118 ||| wN94)) from by
  dsimp [fO0,wN126,wN125,wN124,wN118,wN94,id,save,keep]
  exact save _).val
def wO127 : Nat := (show Entry (keep (fO0 wN127 wN126 ||| wN125 ||| wN119 ||| wN95)) from by
  dsimp [fO0,wN127,wN126,wN125,wN119,wN95,id,save,keep]
  exact save _).val
def rO : List Nat := [wO0,wO1,wO2,wO3,wO4,wO5,wO6,wO7,wO8,wO9,wO10,wO11,wO12,wO13,wO14,wO15,wO16,wO17,wO18,wO19,wO20,wO21,wO22,wO23,wO24,wO25,wO26,wO27,wO28,wO29,wO30,wO31,wO32,wO33,wO34,wO35,wO36,wO37,wO38,wO39,wO40,wO41,wO42,wO43,wO44,wO45,wO46,wO47,wO48,wO49,wO50,wO51,wO52,wO53,wO54,wO55,wO56,wO57,wO58,wO59,wO60,wO61,wO62,wO63,wO64,wO65,wO66,wO67,wO68,wO69,wO70,wO71,wO72,wO73,wO74,wO75,wO76,wO77,wO78,wO79,wO80,wO81,wO82,wO83,wO84,wO85,wO86,wO87,wO88,wO89,wO90,wO91,wO92,wO93,wO94,wO95,wO96,wO97,wO98,wO99,wO100,wO101,wO102,wO103,wO104,wO105,wO106,wO107,wO108,wO109,wO110,wO111,wO112,wO113,wO114,wO115,wO116,wO117,wO118,wO119,wO120,wO121,wO122,wO123,wO124,wO125,wO126,wO127]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tO : Segment 33554432 rN m2 rO 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hO : Holds 33554432 128 [m2,m3,m5,m6,m0,m4,m7,m10,m13,m11,m9,m12,m8,m16] rO := stage _ _ (by decide) _ _ _ _ hN tO
#print axioms hO
def fP0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 4) ||| (a <<< 8) ||| (a <<< 16) ||| (a <<< 32) ||| (a <<< 64) ||| (a <<< 128) ||| (a <<< 256) ||| (a <<< 512) ||| (a <<< 1024) ||| (a <<< 2048) ||| (a <<< 4096) ||| (a <<< 8192) ||| (a <<< 16384) ||| (a <<< 32768) ||| (a <<< 65536) ||| (a <<< 131072) ||| (a <<< 262144) ||| (a <<< 524288) ||| (a <<< 1048576) ||| (a <<< 2097152) ||| (a <<< 4194304) ||| (a <<< 8388608) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554430) ||| (b >>> 33554428) ||| (b >>> 33554424) ||| (b >>> 33554416) ||| (b >>> 33554400) ||| (b >>> 33554368) ||| (b >>> 33554304) ||| (b >>> 33554176) ||| (b >>> 33553920) ||| (b >>> 33553408) ||| (b >>> 33552384) ||| (b >>> 33550336) ||| (b >>> 33546240) ||| (b >>> 33538048) ||| (b >>> 33521664) ||| (b >>> 33488896) ||| (b >>> 33423360) ||| (b >>> 33292288) ||| (b >>> 33030144) ||| (b >>> 32505856) ||| (b >>> 31457280) ||| (b >>> 29360128) ||| (b >>> 25165824) ||| (b >>> 16777216)
def wP0 : Nat := (show Entry (keep (fP0 wO0 0)) from by
  dsimp [fP0,wO0,id,save,keep]
  exact save _).val
def wP1 : Nat := (show Entry (keep (fP0 wO1 wO0 ||| wO0)) from by
  dsimp [fP0,wO1,wO0,id,save,keep]
  exact save _).val
def wP2 : Nat := (show Entry (keep (fP0 wO2 wO1 ||| wO1 ||| wO0)) from by
  dsimp [fP0,wO2,wO1,wO0,id,save,keep]
  exact save _).val
def wP3 : Nat := (show Entry (keep (fP0 wO3 wO2 ||| wO2 ||| wO1)) from by
  dsimp [fP0,wO3,wO2,wO1,id,save,keep]
  exact save _).val
def wP4 : Nat := (show Entry (keep (fP0 wO4 wO3 ||| wO3 ||| wO2 ||| wO0)) from by
  dsimp [fP0,wO4,wO3,wO2,wO0,id,save,keep]
  exact save _).val
def wP5 : Nat := (show Entry (keep (fP0 wO5 wO4 ||| wO4 ||| wO3 ||| wO1)) from by
  dsimp [fP0,wO5,wO4,wO3,wO1,id,save,keep]
  exact save _).val
def wP6 : Nat := (show Entry (keep (fP0 wO6 wO5 ||| wO5 ||| wO4 ||| wO2)) from by
  dsimp [fP0,wO6,wO5,wO4,wO2,id,save,keep]
  exact save _).val
def wP7 : Nat := (show Entry (keep (fP0 wO7 wO6 ||| wO6 ||| wO5 ||| wO3)) from by
  dsimp [fP0,wO7,wO6,wO5,wO3,id,save,keep]
  exact save _).val
def wP8 : Nat := (show Entry (keep (fP0 wO8 wO7 ||| wO7 ||| wO6 ||| wO4 ||| wO0)) from by
  dsimp [fP0,wO8,wO7,wO6,wO4,wO0,id,save,keep]
  exact save _).val
def wP9 : Nat := (show Entry (keep (fP0 wO9 wO8 ||| wO8 ||| wO7 ||| wO5 ||| wO1)) from by
  dsimp [fP0,wO9,wO8,wO7,wO5,wO1,id,save,keep]
  exact save _).val
def wP10 : Nat := (show Entry (keep (fP0 wO10 wO9 ||| wO9 ||| wO8 ||| wO6 ||| wO2)) from by
  dsimp [fP0,wO10,wO9,wO8,wO6,wO2,id,save,keep]
  exact save _).val
def wP11 : Nat := (show Entry (keep (fP0 wO11 wO10 ||| wO10 ||| wO9 ||| wO7 ||| wO3)) from by
  dsimp [fP0,wO11,wO10,wO9,wO7,wO3,id,save,keep]
  exact save _).val
def wP12 : Nat := (show Entry (keep (fP0 wO12 wO11 ||| wO11 ||| wO10 ||| wO8 ||| wO4)) from by
  dsimp [fP0,wO12,wO11,wO10,wO8,wO4,id,save,keep]
  exact save _).val
def wP13 : Nat := (show Entry (keep (fP0 wO13 wO12 ||| wO12 ||| wO11 ||| wO9 ||| wO5)) from by
  dsimp [fP0,wO13,wO12,wO11,wO9,wO5,id,save,keep]
  exact save _).val
def wP14 : Nat := (show Entry (keep (fP0 wO14 wO13 ||| wO13 ||| wO12 ||| wO10 ||| wO6)) from by
  dsimp [fP0,wO14,wO13,wO12,wO10,wO6,id,save,keep]
  exact save _).val
def wP15 : Nat := (show Entry (keep (fP0 wO15 wO14 ||| wO14 ||| wO13 ||| wO11 ||| wO7)) from by
  dsimp [fP0,wO15,wO14,wO13,wO11,wO7,id,save,keep]
  exact save _).val
def wP16 : Nat := (show Entry (keep (fP0 wO16 wO15 ||| wO15 ||| wO14 ||| wO12 ||| wO8 ||| wO0)) from by
  dsimp [fP0,wO16,wO15,wO14,wO12,wO8,wO0,id,save,keep]
  exact save _).val
def wP17 : Nat := (show Entry (keep (fP0 wO17 wO16 ||| wO16 ||| wO15 ||| wO13 ||| wO9 ||| wO1)) from by
  dsimp [fP0,wO17,wO16,wO15,wO13,wO9,wO1,id,save,keep]
  exact save _).val
def wP18 : Nat := (show Entry (keep (fP0 wO18 wO17 ||| wO17 ||| wO16 ||| wO14 ||| wO10 ||| wO2)) from by
  dsimp [fP0,wO18,wO17,wO16,wO14,wO10,wO2,id,save,keep]
  exact save _).val
def wP19 : Nat := (show Entry (keep (fP0 wO19 wO18 ||| wO18 ||| wO17 ||| wO15 ||| wO11 ||| wO3)) from by
  dsimp [fP0,wO19,wO18,wO17,wO15,wO11,wO3,id,save,keep]
  exact save _).val
def wP20 : Nat := (show Entry (keep (fP0 wO20 wO19 ||| wO19 ||| wO18 ||| wO16 ||| wO12 ||| wO4)) from by
  dsimp [fP0,wO20,wO19,wO18,wO16,wO12,wO4,id,save,keep]
  exact save _).val
def wP21 : Nat := (show Entry (keep (fP0 wO21 wO20 ||| wO20 ||| wO19 ||| wO17 ||| wO13 ||| wO5)) from by
  dsimp [fP0,wO21,wO20,wO19,wO17,wO13,wO5,id,save,keep]
  exact save _).val
def wP22 : Nat := (show Entry (keep (fP0 wO22 wO21 ||| wO21 ||| wO20 ||| wO18 ||| wO14 ||| wO6)) from by
  dsimp [fP0,wO22,wO21,wO20,wO18,wO14,wO6,id,save,keep]
  exact save _).val
def wP23 : Nat := (show Entry (keep (fP0 wO23 wO22 ||| wO22 ||| wO21 ||| wO19 ||| wO15 ||| wO7)) from by
  dsimp [fP0,wO23,wO22,wO21,wO19,wO15,wO7,id,save,keep]
  exact save _).val
def wP24 : Nat := (show Entry (keep (fP0 wO24 wO23 ||| wO23 ||| wO22 ||| wO20 ||| wO16 ||| wO8)) from by
  dsimp [fP0,wO24,wO23,wO22,wO20,wO16,wO8,id,save,keep]
  exact save _).val
def wP25 : Nat := (show Entry (keep (fP0 wO25 wO24 ||| wO24 ||| wO23 ||| wO21 ||| wO17 ||| wO9)) from by
  dsimp [fP0,wO25,wO24,wO23,wO21,wO17,wO9,id,save,keep]
  exact save _).val
def wP26 : Nat := (show Entry (keep (fP0 wO26 wO25 ||| wO25 ||| wO24 ||| wO22 ||| wO18 ||| wO10)) from by
  dsimp [fP0,wO26,wO25,wO24,wO22,wO18,wO10,id,save,keep]
  exact save _).val
def wP27 : Nat := (show Entry (keep (fP0 wO27 wO26 ||| wO26 ||| wO25 ||| wO23 ||| wO19 ||| wO11)) from by
  dsimp [fP0,wO27,wO26,wO25,wO23,wO19,wO11,id,save,keep]
  exact save _).val
def wP28 : Nat := (show Entry (keep (fP0 wO28 wO27 ||| wO27 ||| wO26 ||| wO24 ||| wO20 ||| wO12)) from by
  dsimp [fP0,wO28,wO27,wO26,wO24,wO20,wO12,id,save,keep]
  exact save _).val
def wP29 : Nat := (show Entry (keep (fP0 wO29 wO28 ||| wO28 ||| wO27 ||| wO25 ||| wO21 ||| wO13)) from by
  dsimp [fP0,wO29,wO28,wO27,wO25,wO21,wO13,id,save,keep]
  exact save _).val
def wP30 : Nat := (show Entry (keep (fP0 wO30 wO29 ||| wO29 ||| wO28 ||| wO26 ||| wO22 ||| wO14)) from by
  dsimp [fP0,wO30,wO29,wO28,wO26,wO22,wO14,id,save,keep]
  exact save _).val
def wP31 : Nat := (show Entry (keep (fP0 wO31 wO30 ||| wO30 ||| wO29 ||| wO27 ||| wO23 ||| wO15)) from by
  dsimp [fP0,wO31,wO30,wO29,wO27,wO23,wO15,id,save,keep]
  exact save _).val
def wP32 : Nat := (show Entry (keep (fP0 wO32 wO31 ||| wO31 ||| wO30 ||| wO28 ||| wO24 ||| wO16 ||| wO0)) from by
  dsimp [fP0,wO32,wO31,wO30,wO28,wO24,wO16,wO0,id,save,keep]
  exact save _).val
def wP33 : Nat := (show Entry (keep (fP0 wO33 wO32 ||| wO32 ||| wO31 ||| wO29 ||| wO25 ||| wO17 ||| wO1)) from by
  dsimp [fP0,wO33,wO32,wO31,wO29,wO25,wO17,wO1,id,save,keep]
  exact save _).val
def wP34 : Nat := (show Entry (keep (fP0 wO34 wO33 ||| wO33 ||| wO32 ||| wO30 ||| wO26 ||| wO18 ||| wO2)) from by
  dsimp [fP0,wO34,wO33,wO32,wO30,wO26,wO18,wO2,id,save,keep]
  exact save _).val
def wP35 : Nat := (show Entry (keep (fP0 wO35 wO34 ||| wO34 ||| wO33 ||| wO31 ||| wO27 ||| wO19 ||| wO3)) from by
  dsimp [fP0,wO35,wO34,wO33,wO31,wO27,wO19,wO3,id,save,keep]
  exact save _).val
def wP36 : Nat := (show Entry (keep (fP0 wO36 wO35 ||| wO35 ||| wO34 ||| wO32 ||| wO28 ||| wO20 ||| wO4)) from by
  dsimp [fP0,wO36,wO35,wO34,wO32,wO28,wO20,wO4,id,save,keep]
  exact save _).val
def wP37 : Nat := (show Entry (keep (fP0 wO37 wO36 ||| wO36 ||| wO35 ||| wO33 ||| wO29 ||| wO21 ||| wO5)) from by
  dsimp [fP0,wO37,wO36,wO35,wO33,wO29,wO21,wO5,id,save,keep]
  exact save _).val
def wP38 : Nat := (show Entry (keep (fP0 wO38 wO37 ||| wO37 ||| wO36 ||| wO34 ||| wO30 ||| wO22 ||| wO6)) from by
  dsimp [fP0,wO38,wO37,wO36,wO34,wO30,wO22,wO6,id,save,keep]
  exact save _).val
def wP39 : Nat := (show Entry (keep (fP0 wO39 wO38 ||| wO38 ||| wO37 ||| wO35 ||| wO31 ||| wO23 ||| wO7)) from by
  dsimp [fP0,wO39,wO38,wO37,wO35,wO31,wO23,wO7,id,save,keep]
  exact save _).val
def wP40 : Nat := (show Entry (keep (fP0 wO40 wO39 ||| wO39 ||| wO38 ||| wO36 ||| wO32 ||| wO24 ||| wO8)) from by
  dsimp [fP0,wO40,wO39,wO38,wO36,wO32,wO24,wO8,id,save,keep]
  exact save _).val
def wP41 : Nat := (show Entry (keep (fP0 wO41 wO40 ||| wO40 ||| wO39 ||| wO37 ||| wO33 ||| wO25 ||| wO9)) from by
  dsimp [fP0,wO41,wO40,wO39,wO37,wO33,wO25,wO9,id,save,keep]
  exact save _).val
def wP42 : Nat := (show Entry (keep (fP0 wO42 wO41 ||| wO41 ||| wO40 ||| wO38 ||| wO34 ||| wO26 ||| wO10)) from by
  dsimp [fP0,wO42,wO41,wO40,wO38,wO34,wO26,wO10,id,save,keep]
  exact save _).val
def wP43 : Nat := (show Entry (keep (fP0 wO43 wO42 ||| wO42 ||| wO41 ||| wO39 ||| wO35 ||| wO27 ||| wO11)) from by
  dsimp [fP0,wO43,wO42,wO41,wO39,wO35,wO27,wO11,id,save,keep]
  exact save _).val
def wP44 : Nat := (show Entry (keep (fP0 wO44 wO43 ||| wO43 ||| wO42 ||| wO40 ||| wO36 ||| wO28 ||| wO12)) from by
  dsimp [fP0,wO44,wO43,wO42,wO40,wO36,wO28,wO12,id,save,keep]
  exact save _).val
def wP45 : Nat := (show Entry (keep (fP0 wO45 wO44 ||| wO44 ||| wO43 ||| wO41 ||| wO37 ||| wO29 ||| wO13)) from by
  dsimp [fP0,wO45,wO44,wO43,wO41,wO37,wO29,wO13,id,save,keep]
  exact save _).val
def wP46 : Nat := (show Entry (keep (fP0 wO46 wO45 ||| wO45 ||| wO44 ||| wO42 ||| wO38 ||| wO30 ||| wO14)) from by
  dsimp [fP0,wO46,wO45,wO44,wO42,wO38,wO30,wO14,id,save,keep]
  exact save _).val
def wP47 : Nat := (show Entry (keep (fP0 wO47 wO46 ||| wO46 ||| wO45 ||| wO43 ||| wO39 ||| wO31 ||| wO15)) from by
  dsimp [fP0,wO47,wO46,wO45,wO43,wO39,wO31,wO15,id,save,keep]
  exact save _).val
def wP48 : Nat := (show Entry (keep (fP0 wO48 wO47 ||| wO47 ||| wO46 ||| wO44 ||| wO40 ||| wO32 ||| wO16)) from by
  dsimp [fP0,wO48,wO47,wO46,wO44,wO40,wO32,wO16,id,save,keep]
  exact save _).val
def wP49 : Nat := (show Entry (keep (fP0 wO49 wO48 ||| wO48 ||| wO47 ||| wO45 ||| wO41 ||| wO33 ||| wO17)) from by
  dsimp [fP0,wO49,wO48,wO47,wO45,wO41,wO33,wO17,id,save,keep]
  exact save _).val
def wP50 : Nat := (show Entry (keep (fP0 wO50 wO49 ||| wO49 ||| wO48 ||| wO46 ||| wO42 ||| wO34 ||| wO18)) from by
  dsimp [fP0,wO50,wO49,wO48,wO46,wO42,wO34,wO18,id,save,keep]
  exact save _).val
def wP51 : Nat := (show Entry (keep (fP0 wO51 wO50 ||| wO50 ||| wO49 ||| wO47 ||| wO43 ||| wO35 ||| wO19)) from by
  dsimp [fP0,wO51,wO50,wO49,wO47,wO43,wO35,wO19,id,save,keep]
  exact save _).val
def wP52 : Nat := (show Entry (keep (fP0 wO52 wO51 ||| wO51 ||| wO50 ||| wO48 ||| wO44 ||| wO36 ||| wO20)) from by
  dsimp [fP0,wO52,wO51,wO50,wO48,wO44,wO36,wO20,id,save,keep]
  exact save _).val
def wP53 : Nat := (show Entry (keep (fP0 wO53 wO52 ||| wO52 ||| wO51 ||| wO49 ||| wO45 ||| wO37 ||| wO21)) from by
  dsimp [fP0,wO53,wO52,wO51,wO49,wO45,wO37,wO21,id,save,keep]
  exact save _).val
def wP54 : Nat := (show Entry (keep (fP0 wO54 wO53 ||| wO53 ||| wO52 ||| wO50 ||| wO46 ||| wO38 ||| wO22)) from by
  dsimp [fP0,wO54,wO53,wO52,wO50,wO46,wO38,wO22,id,save,keep]
  exact save _).val
def wP55 : Nat := (show Entry (keep (fP0 wO55 wO54 ||| wO54 ||| wO53 ||| wO51 ||| wO47 ||| wO39 ||| wO23)) from by
  dsimp [fP0,wO55,wO54,wO53,wO51,wO47,wO39,wO23,id,save,keep]
  exact save _).val
def wP56 : Nat := (show Entry (keep (fP0 wO56 wO55 ||| wO55 ||| wO54 ||| wO52 ||| wO48 ||| wO40 ||| wO24)) from by
  dsimp [fP0,wO56,wO55,wO54,wO52,wO48,wO40,wO24,id,save,keep]
  exact save _).val
def wP57 : Nat := (show Entry (keep (fP0 wO57 wO56 ||| wO56 ||| wO55 ||| wO53 ||| wO49 ||| wO41 ||| wO25)) from by
  dsimp [fP0,wO57,wO56,wO55,wO53,wO49,wO41,wO25,id,save,keep]
  exact save _).val
def wP58 : Nat := (show Entry (keep (fP0 wO58 wO57 ||| wO57 ||| wO56 ||| wO54 ||| wO50 ||| wO42 ||| wO26)) from by
  dsimp [fP0,wO58,wO57,wO56,wO54,wO50,wO42,wO26,id,save,keep]
  exact save _).val
def wP59 : Nat := (show Entry (keep (fP0 wO59 wO58 ||| wO58 ||| wO57 ||| wO55 ||| wO51 ||| wO43 ||| wO27)) from by
  dsimp [fP0,wO59,wO58,wO57,wO55,wO51,wO43,wO27,id,save,keep]
  exact save _).val
def wP60 : Nat := (show Entry (keep (fP0 wO60 wO59 ||| wO59 ||| wO58 ||| wO56 ||| wO52 ||| wO44 ||| wO28)) from by
  dsimp [fP0,wO60,wO59,wO58,wO56,wO52,wO44,wO28,id,save,keep]
  exact save _).val
def wP61 : Nat := (show Entry (keep (fP0 wO61 wO60 ||| wO60 ||| wO59 ||| wO57 ||| wO53 ||| wO45 ||| wO29)) from by
  dsimp [fP0,wO61,wO60,wO59,wO57,wO53,wO45,wO29,id,save,keep]
  exact save _).val
def wP62 : Nat := (show Entry (keep (fP0 wO62 wO61 ||| wO61 ||| wO60 ||| wO58 ||| wO54 ||| wO46 ||| wO30)) from by
  dsimp [fP0,wO62,wO61,wO60,wO58,wO54,wO46,wO30,id,save,keep]
  exact save _).val
def wP63 : Nat := (show Entry (keep (fP0 wO63 wO62 ||| wO62 ||| wO61 ||| wO59 ||| wO55 ||| wO47 ||| wO31)) from by
  dsimp [fP0,wO63,wO62,wO61,wO59,wO55,wO47,wO31,id,save,keep]
  exact save _).val
def wP64 : Nat := (show Entry (keep (fP0 wO64 wO63 ||| wO63 ||| wO62 ||| wO60 ||| wO56 ||| wO48 ||| wO32 ||| wO0)) from by
  dsimp [fP0,wO64,wO63,wO62,wO60,wO56,wO48,wO32,wO0,id,save,keep]
  exact save _).val
def wP65 : Nat := (show Entry (keep (fP0 wO65 wO64 ||| wO64 ||| wO63 ||| wO61 ||| wO57 ||| wO49 ||| wO33 ||| wO1)) from by
  dsimp [fP0,wO65,wO64,wO63,wO61,wO57,wO49,wO33,wO1,id,save,keep]
  exact save _).val
def wP66 : Nat := (show Entry (keep (fP0 wO66 wO65 ||| wO65 ||| wO64 ||| wO62 ||| wO58 ||| wO50 ||| wO34 ||| wO2)) from by
  dsimp [fP0,wO66,wO65,wO64,wO62,wO58,wO50,wO34,wO2,id,save,keep]
  exact save _).val
def wP67 : Nat := (show Entry (keep (fP0 wO67 wO66 ||| wO66 ||| wO65 ||| wO63 ||| wO59 ||| wO51 ||| wO35 ||| wO3)) from by
  dsimp [fP0,wO67,wO66,wO65,wO63,wO59,wO51,wO35,wO3,id,save,keep]
  exact save _).val
def wP68 : Nat := (show Entry (keep (fP0 wO68 wO67 ||| wO67 ||| wO66 ||| wO64 ||| wO60 ||| wO52 ||| wO36 ||| wO4)) from by
  dsimp [fP0,wO68,wO67,wO66,wO64,wO60,wO52,wO36,wO4,id,save,keep]
  exact save _).val
def wP69 : Nat := (show Entry (keep (fP0 wO69 wO68 ||| wO68 ||| wO67 ||| wO65 ||| wO61 ||| wO53 ||| wO37 ||| wO5)) from by
  dsimp [fP0,wO69,wO68,wO67,wO65,wO61,wO53,wO37,wO5,id,save,keep]
  exact save _).val
def wP70 : Nat := (show Entry (keep (fP0 wO70 wO69 ||| wO69 ||| wO68 ||| wO66 ||| wO62 ||| wO54 ||| wO38 ||| wO6)) from by
  dsimp [fP0,wO70,wO69,wO68,wO66,wO62,wO54,wO38,wO6,id,save,keep]
  exact save _).val
def wP71 : Nat := (show Entry (keep (fP0 wO71 wO70 ||| wO70 ||| wO69 ||| wO67 ||| wO63 ||| wO55 ||| wO39 ||| wO7)) from by
  dsimp [fP0,wO71,wO70,wO69,wO67,wO63,wO55,wO39,wO7,id,save,keep]
  exact save _).val
def wP72 : Nat := (show Entry (keep (fP0 wO72 wO71 ||| wO71 ||| wO70 ||| wO68 ||| wO64 ||| wO56 ||| wO40 ||| wO8)) from by
  dsimp [fP0,wO72,wO71,wO70,wO68,wO64,wO56,wO40,wO8,id,save,keep]
  exact save _).val
def wP73 : Nat := (show Entry (keep (fP0 wO73 wO72 ||| wO72 ||| wO71 ||| wO69 ||| wO65 ||| wO57 ||| wO41 ||| wO9)) from by
  dsimp [fP0,wO73,wO72,wO71,wO69,wO65,wO57,wO41,wO9,id,save,keep]
  exact save _).val
def wP74 : Nat := (show Entry (keep (fP0 wO74 wO73 ||| wO73 ||| wO72 ||| wO70 ||| wO66 ||| wO58 ||| wO42 ||| wO10)) from by
  dsimp [fP0,wO74,wO73,wO72,wO70,wO66,wO58,wO42,wO10,id,save,keep]
  exact save _).val
def wP75 : Nat := (show Entry (keep (fP0 wO75 wO74 ||| wO74 ||| wO73 ||| wO71 ||| wO67 ||| wO59 ||| wO43 ||| wO11)) from by
  dsimp [fP0,wO75,wO74,wO73,wO71,wO67,wO59,wO43,wO11,id,save,keep]
  exact save _).val
def wP76 : Nat := (show Entry (keep (fP0 wO76 wO75 ||| wO75 ||| wO74 ||| wO72 ||| wO68 ||| wO60 ||| wO44 ||| wO12)) from by
  dsimp [fP0,wO76,wO75,wO74,wO72,wO68,wO60,wO44,wO12,id,save,keep]
  exact save _).val
def wP77 : Nat := (show Entry (keep (fP0 wO77 wO76 ||| wO76 ||| wO75 ||| wO73 ||| wO69 ||| wO61 ||| wO45 ||| wO13)) from by
  dsimp [fP0,wO77,wO76,wO75,wO73,wO69,wO61,wO45,wO13,id,save,keep]
  exact save _).val
def wP78 : Nat := (show Entry (keep (fP0 wO78 wO77 ||| wO77 ||| wO76 ||| wO74 ||| wO70 ||| wO62 ||| wO46 ||| wO14)) from by
  dsimp [fP0,wO78,wO77,wO76,wO74,wO70,wO62,wO46,wO14,id,save,keep]
  exact save _).val
def wP79 : Nat := (show Entry (keep (fP0 wO79 wO78 ||| wO78 ||| wO77 ||| wO75 ||| wO71 ||| wO63 ||| wO47 ||| wO15)) from by
  dsimp [fP0,wO79,wO78,wO77,wO75,wO71,wO63,wO47,wO15,id,save,keep]
  exact save _).val
def wP80 : Nat := (show Entry (keep (fP0 wO80 wO79 ||| wO79 ||| wO78 ||| wO76 ||| wO72 ||| wO64 ||| wO48 ||| wO16)) from by
  dsimp [fP0,wO80,wO79,wO78,wO76,wO72,wO64,wO48,wO16,id,save,keep]
  exact save _).val
def wP81 : Nat := (show Entry (keep (fP0 wO81 wO80 ||| wO80 ||| wO79 ||| wO77 ||| wO73 ||| wO65 ||| wO49 ||| wO17)) from by
  dsimp [fP0,wO81,wO80,wO79,wO77,wO73,wO65,wO49,wO17,id,save,keep]
  exact save _).val
def wP82 : Nat := (show Entry (keep (fP0 wO82 wO81 ||| wO81 ||| wO80 ||| wO78 ||| wO74 ||| wO66 ||| wO50 ||| wO18)) from by
  dsimp [fP0,wO82,wO81,wO80,wO78,wO74,wO66,wO50,wO18,id,save,keep]
  exact save _).val
def wP83 : Nat := (show Entry (keep (fP0 wO83 wO82 ||| wO82 ||| wO81 ||| wO79 ||| wO75 ||| wO67 ||| wO51 ||| wO19)) from by
  dsimp [fP0,wO83,wO82,wO81,wO79,wO75,wO67,wO51,wO19,id,save,keep]
  exact save _).val
def wP84 : Nat := (show Entry (keep (fP0 wO84 wO83 ||| wO83 ||| wO82 ||| wO80 ||| wO76 ||| wO68 ||| wO52 ||| wO20)) from by
  dsimp [fP0,wO84,wO83,wO82,wO80,wO76,wO68,wO52,wO20,id,save,keep]
  exact save _).val
def wP85 : Nat := (show Entry (keep (fP0 wO85 wO84 ||| wO84 ||| wO83 ||| wO81 ||| wO77 ||| wO69 ||| wO53 ||| wO21)) from by
  dsimp [fP0,wO85,wO84,wO83,wO81,wO77,wO69,wO53,wO21,id,save,keep]
  exact save _).val
def wP86 : Nat := (show Entry (keep (fP0 wO86 wO85 ||| wO85 ||| wO84 ||| wO82 ||| wO78 ||| wO70 ||| wO54 ||| wO22)) from by
  dsimp [fP0,wO86,wO85,wO84,wO82,wO78,wO70,wO54,wO22,id,save,keep]
  exact save _).val
def wP87 : Nat := (show Entry (keep (fP0 wO87 wO86 ||| wO86 ||| wO85 ||| wO83 ||| wO79 ||| wO71 ||| wO55 ||| wO23)) from by
  dsimp [fP0,wO87,wO86,wO85,wO83,wO79,wO71,wO55,wO23,id,save,keep]
  exact save _).val
def wP88 : Nat := (show Entry (keep (fP0 wO88 wO87 ||| wO87 ||| wO86 ||| wO84 ||| wO80 ||| wO72 ||| wO56 ||| wO24)) from by
  dsimp [fP0,wO88,wO87,wO86,wO84,wO80,wO72,wO56,wO24,id,save,keep]
  exact save _).val
def wP89 : Nat := (show Entry (keep (fP0 wO89 wO88 ||| wO88 ||| wO87 ||| wO85 ||| wO81 ||| wO73 ||| wO57 ||| wO25)) from by
  dsimp [fP0,wO89,wO88,wO87,wO85,wO81,wO73,wO57,wO25,id,save,keep]
  exact save _).val
def wP90 : Nat := (show Entry (keep (fP0 wO90 wO89 ||| wO89 ||| wO88 ||| wO86 ||| wO82 ||| wO74 ||| wO58 ||| wO26)) from by
  dsimp [fP0,wO90,wO89,wO88,wO86,wO82,wO74,wO58,wO26,id,save,keep]
  exact save _).val
def wP91 : Nat := (show Entry (keep (fP0 wO91 wO90 ||| wO90 ||| wO89 ||| wO87 ||| wO83 ||| wO75 ||| wO59 ||| wO27)) from by
  dsimp [fP0,wO91,wO90,wO89,wO87,wO83,wO75,wO59,wO27,id,save,keep]
  exact save _).val
def wP92 : Nat := (show Entry (keep (fP0 wO92 wO91 ||| wO91 ||| wO90 ||| wO88 ||| wO84 ||| wO76 ||| wO60 ||| wO28)) from by
  dsimp [fP0,wO92,wO91,wO90,wO88,wO84,wO76,wO60,wO28,id,save,keep]
  exact save _).val
def wP93 : Nat := (show Entry (keep (fP0 wO93 wO92 ||| wO92 ||| wO91 ||| wO89 ||| wO85 ||| wO77 ||| wO61 ||| wO29)) from by
  dsimp [fP0,wO93,wO92,wO91,wO89,wO85,wO77,wO61,wO29,id,save,keep]
  exact save _).val
def wP94 : Nat := (show Entry (keep (fP0 wO94 wO93 ||| wO93 ||| wO92 ||| wO90 ||| wO86 ||| wO78 ||| wO62 ||| wO30)) from by
  dsimp [fP0,wO94,wO93,wO92,wO90,wO86,wO78,wO62,wO30,id,save,keep]
  exact save _).val
def wP95 : Nat := (show Entry (keep (fP0 wO95 wO94 ||| wO94 ||| wO93 ||| wO91 ||| wO87 ||| wO79 ||| wO63 ||| wO31)) from by
  dsimp [fP0,wO95,wO94,wO93,wO91,wO87,wO79,wO63,wO31,id,save,keep]
  exact save _).val
def wP96 : Nat := (show Entry (keep (fP0 wO96 wO95 ||| wO95 ||| wO94 ||| wO92 ||| wO88 ||| wO80 ||| wO64 ||| wO32)) from by
  dsimp [fP0,wO96,wO95,wO94,wO92,wO88,wO80,wO64,wO32,id,save,keep]
  exact save _).val
def wP97 : Nat := (show Entry (keep (fP0 wO97 wO96 ||| wO96 ||| wO95 ||| wO93 ||| wO89 ||| wO81 ||| wO65 ||| wO33)) from by
  dsimp [fP0,wO97,wO96,wO95,wO93,wO89,wO81,wO65,wO33,id,save,keep]
  exact save _).val
def wP98 : Nat := (show Entry (keep (fP0 wO98 wO97 ||| wO97 ||| wO96 ||| wO94 ||| wO90 ||| wO82 ||| wO66 ||| wO34)) from by
  dsimp [fP0,wO98,wO97,wO96,wO94,wO90,wO82,wO66,wO34,id,save,keep]
  exact save _).val
def wP99 : Nat := (show Entry (keep (fP0 wO99 wO98 ||| wO98 ||| wO97 ||| wO95 ||| wO91 ||| wO83 ||| wO67 ||| wO35)) from by
  dsimp [fP0,wO99,wO98,wO97,wO95,wO91,wO83,wO67,wO35,id,save,keep]
  exact save _).val
def wP100 : Nat := (show Entry (keep (fP0 wO100 wO99 ||| wO99 ||| wO98 ||| wO96 ||| wO92 ||| wO84 ||| wO68 ||| wO36)) from by
  dsimp [fP0,wO100,wO99,wO98,wO96,wO92,wO84,wO68,wO36,id,save,keep]
  exact save _).val
def wP101 : Nat := (show Entry (keep (fP0 wO101 wO100 ||| wO100 ||| wO99 ||| wO97 ||| wO93 ||| wO85 ||| wO69 ||| wO37)) from by
  dsimp [fP0,wO101,wO100,wO99,wO97,wO93,wO85,wO69,wO37,id,save,keep]
  exact save _).val
def wP102 : Nat := (show Entry (keep (fP0 wO102 wO101 ||| wO101 ||| wO100 ||| wO98 ||| wO94 ||| wO86 ||| wO70 ||| wO38)) from by
  dsimp [fP0,wO102,wO101,wO100,wO98,wO94,wO86,wO70,wO38,id,save,keep]
  exact save _).val
def wP103 : Nat := (show Entry (keep (fP0 wO103 wO102 ||| wO102 ||| wO101 ||| wO99 ||| wO95 ||| wO87 ||| wO71 ||| wO39)) from by
  dsimp [fP0,wO103,wO102,wO101,wO99,wO95,wO87,wO71,wO39,id,save,keep]
  exact save _).val
def wP104 : Nat := (show Entry (keep (fP0 wO104 wO103 ||| wO103 ||| wO102 ||| wO100 ||| wO96 ||| wO88 ||| wO72 ||| wO40)) from by
  dsimp [fP0,wO104,wO103,wO102,wO100,wO96,wO88,wO72,wO40,id,save,keep]
  exact save _).val
def wP105 : Nat := (show Entry (keep (fP0 wO105 wO104 ||| wO104 ||| wO103 ||| wO101 ||| wO97 ||| wO89 ||| wO73 ||| wO41)) from by
  dsimp [fP0,wO105,wO104,wO103,wO101,wO97,wO89,wO73,wO41,id,save,keep]
  exact save _).val
def wP106 : Nat := (show Entry (keep (fP0 wO106 wO105 ||| wO105 ||| wO104 ||| wO102 ||| wO98 ||| wO90 ||| wO74 ||| wO42)) from by
  dsimp [fP0,wO106,wO105,wO104,wO102,wO98,wO90,wO74,wO42,id,save,keep]
  exact save _).val
def wP107 : Nat := (show Entry (keep (fP0 wO107 wO106 ||| wO106 ||| wO105 ||| wO103 ||| wO99 ||| wO91 ||| wO75 ||| wO43)) from by
  dsimp [fP0,wO107,wO106,wO105,wO103,wO99,wO91,wO75,wO43,id,save,keep]
  exact save _).val
def wP108 : Nat := (show Entry (keep (fP0 wO108 wO107 ||| wO107 ||| wO106 ||| wO104 ||| wO100 ||| wO92 ||| wO76 ||| wO44)) from by
  dsimp [fP0,wO108,wO107,wO106,wO104,wO100,wO92,wO76,wO44,id,save,keep]
  exact save _).val
def wP109 : Nat := (show Entry (keep (fP0 wO109 wO108 ||| wO108 ||| wO107 ||| wO105 ||| wO101 ||| wO93 ||| wO77 ||| wO45)) from by
  dsimp [fP0,wO109,wO108,wO107,wO105,wO101,wO93,wO77,wO45,id,save,keep]
  exact save _).val
def wP110 : Nat := (show Entry (keep (fP0 wO110 wO109 ||| wO109 ||| wO108 ||| wO106 ||| wO102 ||| wO94 ||| wO78 ||| wO46)) from by
  dsimp [fP0,wO110,wO109,wO108,wO106,wO102,wO94,wO78,wO46,id,save,keep]
  exact save _).val
def wP111 : Nat := (show Entry (keep (fP0 wO111 wO110 ||| wO110 ||| wO109 ||| wO107 ||| wO103 ||| wO95 ||| wO79 ||| wO47)) from by
  dsimp [fP0,wO111,wO110,wO109,wO107,wO103,wO95,wO79,wO47,id,save,keep]
  exact save _).val
def wP112 : Nat := (show Entry (keep (fP0 wO112 wO111 ||| wO111 ||| wO110 ||| wO108 ||| wO104 ||| wO96 ||| wO80 ||| wO48)) from by
  dsimp [fP0,wO112,wO111,wO110,wO108,wO104,wO96,wO80,wO48,id,save,keep]
  exact save _).val
def wP113 : Nat := (show Entry (keep (fP0 wO113 wO112 ||| wO112 ||| wO111 ||| wO109 ||| wO105 ||| wO97 ||| wO81 ||| wO49)) from by
  dsimp [fP0,wO113,wO112,wO111,wO109,wO105,wO97,wO81,wO49,id,save,keep]
  exact save _).val
def wP114 : Nat := (show Entry (keep (fP0 wO114 wO113 ||| wO113 ||| wO112 ||| wO110 ||| wO106 ||| wO98 ||| wO82 ||| wO50)) from by
  dsimp [fP0,wO114,wO113,wO112,wO110,wO106,wO98,wO82,wO50,id,save,keep]
  exact save _).val
def wP115 : Nat := (show Entry (keep (fP0 wO115 wO114 ||| wO114 ||| wO113 ||| wO111 ||| wO107 ||| wO99 ||| wO83 ||| wO51)) from by
  dsimp [fP0,wO115,wO114,wO113,wO111,wO107,wO99,wO83,wO51,id,save,keep]
  exact save _).val
def wP116 : Nat := (show Entry (keep (fP0 wO116 wO115 ||| wO115 ||| wO114 ||| wO112 ||| wO108 ||| wO100 ||| wO84 ||| wO52)) from by
  dsimp [fP0,wO116,wO115,wO114,wO112,wO108,wO100,wO84,wO52,id,save,keep]
  exact save _).val
def wP117 : Nat := (show Entry (keep (fP0 wO117 wO116 ||| wO116 ||| wO115 ||| wO113 ||| wO109 ||| wO101 ||| wO85 ||| wO53)) from by
  dsimp [fP0,wO117,wO116,wO115,wO113,wO109,wO101,wO85,wO53,id,save,keep]
  exact save _).val
def wP118 : Nat := (show Entry (keep (fP0 wO118 wO117 ||| wO117 ||| wO116 ||| wO114 ||| wO110 ||| wO102 ||| wO86 ||| wO54)) from by
  dsimp [fP0,wO118,wO117,wO116,wO114,wO110,wO102,wO86,wO54,id,save,keep]
  exact save _).val
def wP119 : Nat := (show Entry (keep (fP0 wO119 wO118 ||| wO118 ||| wO117 ||| wO115 ||| wO111 ||| wO103 ||| wO87 ||| wO55)) from by
  dsimp [fP0,wO119,wO118,wO117,wO115,wO111,wO103,wO87,wO55,id,save,keep]
  exact save _).val
def wP120 : Nat := (show Entry (keep (fP0 wO120 wO119 ||| wO119 ||| wO118 ||| wO116 ||| wO112 ||| wO104 ||| wO88 ||| wO56)) from by
  dsimp [fP0,wO120,wO119,wO118,wO116,wO112,wO104,wO88,wO56,id,save,keep]
  exact save _).val
def wP121 : Nat := (show Entry (keep (fP0 wO121 wO120 ||| wO120 ||| wO119 ||| wO117 ||| wO113 ||| wO105 ||| wO89 ||| wO57)) from by
  dsimp [fP0,wO121,wO120,wO119,wO117,wO113,wO105,wO89,wO57,id,save,keep]
  exact save _).val
def wP122 : Nat := (show Entry (keep (fP0 wO122 wO121 ||| wO121 ||| wO120 ||| wO118 ||| wO114 ||| wO106 ||| wO90 ||| wO58)) from by
  dsimp [fP0,wO122,wO121,wO120,wO118,wO114,wO106,wO90,wO58,id,save,keep]
  exact save _).val
def wP123 : Nat := (show Entry (keep (fP0 wO123 wO122 ||| wO122 ||| wO121 ||| wO119 ||| wO115 ||| wO107 ||| wO91 ||| wO59)) from by
  dsimp [fP0,wO123,wO122,wO121,wO119,wO115,wO107,wO91,wO59,id,save,keep]
  exact save _).val
def wP124 : Nat := (show Entry (keep (fP0 wO124 wO123 ||| wO123 ||| wO122 ||| wO120 ||| wO116 ||| wO108 ||| wO92 ||| wO60)) from by
  dsimp [fP0,wO124,wO123,wO122,wO120,wO116,wO108,wO92,wO60,id,save,keep]
  exact save _).val
def wP125 : Nat := (show Entry (keep (fP0 wO125 wO124 ||| wO124 ||| wO123 ||| wO121 ||| wO117 ||| wO109 ||| wO93 ||| wO61)) from by
  dsimp [fP0,wO125,wO124,wO123,wO121,wO117,wO109,wO93,wO61,id,save,keep]
  exact save _).val
def wP126 : Nat := (show Entry (keep (fP0 wO126 wO125 ||| wO125 ||| wO124 ||| wO122 ||| wO118 ||| wO110 ||| wO94 ||| wO62)) from by
  dsimp [fP0,wO126,wO125,wO124,wO122,wO118,wO110,wO94,wO62,id,save,keep]
  exact save _).val
def wP127 : Nat := (show Entry (keep (fP0 wO127 wO126 ||| wO126 ||| wO125 ||| wO123 ||| wO119 ||| wO111 ||| wO95 ||| wO63)) from by
  dsimp [fP0,wO127,wO126,wO125,wO123,wO119,wO111,wO95,wO63,id,save,keep]
  exact save _).val
def rP : List Nat := [wP0,wP1,wP2,wP3,wP4,wP5,wP6,wP7,wP8,wP9,wP10,wP11,wP12,wP13,wP14,wP15,wP16,wP17,wP18,wP19,wP20,wP21,wP22,wP23,wP24,wP25,wP26,wP27,wP28,wP29,wP30,wP31,wP32,wP33,wP34,wP35,wP36,wP37,wP38,wP39,wP40,wP41,wP42,wP43,wP44,wP45,wP46,wP47,wP48,wP49,wP50,wP51,wP52,wP53,wP54,wP55,wP56,wP57,wP58,wP59,wP60,wP61,wP62,wP63,wP64,wP65,wP66,wP67,wP68,wP69,wP70,wP71,wP72,wP73,wP74,wP75,wP76,wP77,wP78,wP79,wP80,wP81,wP82,wP83,wP84,wP85,wP86,wP87,wP88,wP89,wP90,wP91,wP92,wP93,wP94,wP95,wP96,wP97,wP98,wP99,wP100,wP101,wP102,wP103,wP104,wP105,wP106,wP107,wP108,wP109,wP110,wP111,wP112,wP113,wP114,wP115,wP116,wP117,wP118,wP119,wP120,wP121,wP122,wP123,wP124,wP125,wP126,wP127]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tP : Segment 33554432 rO m1 rP 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hP : Holds 33554432 128 [m1,m2,m3,m5,m6,m0,m4,m7,m10,m13,m11,m9,m12,m8,m16] rP := stage _ _ (by decide) _ _ _ _ hO tP
#print axioms hP

/- The definitions in the archive that describe a complete congruence check. -/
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

theorem maskBit (w i : Nat) : (mask w).testBit i = decide (i<w) := by
  rw [mask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]



/- To cover each block, repeat the projected candidates and check all other positions against the shared table. -/
def periods : List Nat := [4194304,16777217,16777541]

def tile (p : Nat) : Nat → Nat → Nat
  | 0, v => cut p v
  | k+1, v =>
    let a := tile p k v
    a ||| (a <<< (p*2^k))

theorem tileBit (p k v i : Nat) (_pos : 0<p) :
    (tile p k v).testBit i = true ↔ i<p*2^k ∧ v.testBit (i%p)=true := by
  induction k generalizing i with
  | zero =>
    rw [tile,cut,Nat.testBit_and,maskBit,Bool.and_eq_true,decide_eq_true_eq]
    by_cases h : i<p
    · simp [h,Nat.mod_eq_of_lt h]
    · simp [h]
  | succ k ih =>
    simp only [tile,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,ih,Nat.pow_succ,← Nat.mul_assoc]
    by_cases h : i<p*2^k
    · simp [h,show ¬i≥p*2^k by omega,show i<p*2^k*2 by omega]
    · have e : (i-p*2^k)%p=i%p := by
        calc
          _ = (i-p*2^k+p*2^k)%p := (Nat.add_mul_mod_self_left _ _ _).symm
          _ = _ := by rw [Nat.sub_add_cancel (by omega)]
      simp [e,h,show i≥p*2^k by omega,show (i-p*2^k<p*2^k) ↔ i<p*2^k*2 by omega]

def okAt (v xs : List Nat) (b p bits : Nat) : Bool :=
  let n := if p=4194304 then 4 else 2
  let q := (tile p n bits) >>> (33554432*b%p)
  (cut 33554432 (block 33554432 v xs b ||| mask (4194304-33554432*b) ||| q) == mask 33554432)

def agrees (v xs ms : List Nat) (b : Nat) : Bool :=
  (List.range periods.length).all fun i =>
    okAt v xs b (periods.getD i 0) (ms.getD i 0)

def Rows (v xs ms : List Nat) (b n : Nat) :=
  ∀ j, b≤j → j<b+n → agrees v xs ms j = true

theorem stepRow {v xs ms : List Nat} {b n : Nat} (one : agrees v xs ms b = true)
    (rest : Rows v xs ms (b+1) n) : Rows v xs ms b (n+1) := by
  intro j lo hi
  by_cases e : b=j
  · exact e ▸ one
  exact rest j (by omega) (by omega)

theorem periodSize (j : Nat) (hj : j < periods.length) :
    let p := periods.getD j 0
    0 < p := by
  change j<3 at hj
  have : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases this with h|h|h <;> subst j <;> decide

theorem fromRows {v xs ms : List Nat} {gs menus : List (List Nat)}
    (h : Holds 33554432 128 gs v)
    (move : ∀ n, Reach (xs::gs) n → Reach menus n)
    (rows : Rows v xs ms 0 128) : Several menus menus periods ms := by
  intro j hj x lo hi
  let b := x/33554432
  let i := x%33554432
  let p := periods.getD j 0
  have ib : i<33554432 := Nat.mod_lt _ (by decide)
  have bx : 33554432*b+i=x := Nat.div_add_mod _ _
  have bl : b<128 := by omega
  have hit := List.all_eq_true.mp (rows b (Nat.zero_le _) bl) j (List.mem_range.mpr hj)
  have pos : 0<p := (periodSize j hj)
  change okAt v xs b p (ms.getD j 0) = true at hit
  unfold okAt at hit
  have pass := congrArg (fun t : Nat => t.testBit i) (eq_of_beq hit)
  rw [cut,Nat.testBit_and,maskBit,decide_eq_true ib,Bool.and_true,
    Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true,maskBit,
    decide_eq_false (show ¬ i < 4194304 - 33554432*b by omega)] at pass
  rcases pass with (seenBit|bad)|mark
  · left
    have a := takeSource (by decide) h bl xs (seen seenBit).2
    rw [bx] at a
    exact move _ a
  · contradiction
  · rw [Nat.testBit_shiftRight,tileBit _ _ _ _ pos] at mark
    have f := mark.2
    rw [Nat.mod_add_mod,bx] at f
    exact Or.inr (Or.inr f)

theorem ignored (menus : List (List Nat)) : Several menus menus periods (periods.map mask) := by
  intro j hj x _ _
  right; right
  have m : (periods.map mask).getD j 0 = mask (periods.getD j 0) := by
    simp [List.getD_eq_getElem?_getD,hj]
  rw [m,maskBit,decide_eq_true (Nat.mod_lt _ (periodSize j hj))]


/- Build hints for the missing residues. Only the row checks below determine whether the hints suffice. -/
def turn (p s v : Nat) :=
  ((v <<< s) ||| (v >>> (p-s)) ||| (v >>> (2*p-s))) &&& ((1 <<< p)-1)
def fold8 (v : Nat) : Nat :=
  let a := v ||| (v >>> 16777216)
  let c := a ||| (a >>> 8388608)
  (c ||| (c >>> 4194304)) &&& ((1 <<< 4194304)-1)
def miss0 (a b skip : Nat) := ((1 <<< 33554432)-1) ^^^
  (keep (a ||| (a <<< 64) ||| (a <<< 128) ||| (a <<< 1048576) ||| (a <<< 1048640) ||| (a <<< 2097152) ||| (a <<< 2097216) ||| (a <<< 3145728) ||| (b >>> 33554368) ||| (b >>> 33554304) ||| (b >>> 32505856) ||| (b >>> 32505792) ||| (b >>> 31457280) ||| (b >>> 31457216) ||| (b >>> 30408704)) ||| skip)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x0x0 : Nat := (show Entry (fold8 (miss0 wP0 0 ((1 <<< 4194304)-1)) ||| fold8 (miss0 wP1 wP0 0) ||| fold8 (miss0 wP2 wP1 0) ||| fold8 (miss0 wP3 wP2 0) ||| fold8 (miss0 wP4 wP3 0) ||| fold8 (miss0 wP5 wP4 0) ||| fold8 (miss0 wP6 wP5 0) ||| fold8 (miss0 wP7 wP6 0)) from by
  dsimp [wP0,wP1,wP2,wP3,wP4,wP5,wP6,wP7,miss0,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x0x8 : Nat := (show Entry (fold8 (miss0 wP8 wP7 0) ||| fold8 (miss0 wP9 wP8 0) ||| fold8 (miss0 wP10 wP9 0) ||| fold8 (miss0 wP11 wP10 0) ||| fold8 (miss0 wP12 wP11 0) ||| fold8 (miss0 wP13 wP12 0) ||| fold8 (miss0 wP14 wP13 0) ||| fold8 (miss0 wP15 wP14 0)) from by
  dsimp [wP7,wP8,wP9,wP10,wP11,wP12,wP13,wP14,wP15,miss0,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x0x16 : Nat := (show Entry (fold8 (miss0 wP16 wP15 0) ||| fold8 (miss0 wP17 wP16 0) ||| fold8 (miss0 wP18 wP17 0) ||| fold8 (miss0 wP19 wP18 0) ||| fold8 (miss0 wP20 wP19 0) ||| fold8 (miss0 wP21 wP20 0) ||| fold8 (miss0 wP22 wP21 0) ||| fold8 (miss0 wP23 wP22 0)) from by
  dsimp [wP15,wP16,wP17,wP18,wP19,wP20,wP21,wP22,wP23,miss0,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x0x24 : Nat := (show Entry (fold8 (miss0 wP24 wP23 0) ||| fold8 (miss0 wP25 wP24 0) ||| fold8 (miss0 wP26 wP25 0) ||| fold8 (miss0 wP27 wP26 0) ||| fold8 (miss0 wP28 wP27 0) ||| fold8 (miss0 wP29 wP28 0) ||| fold8 (miss0 wP30 wP29 0) ||| fold8 (miss0 wP31 wP30 0)) from by
  dsimp [wP23,wP24,wP25,wP26,wP27,wP28,wP29,wP30,wP31,miss0,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x0x32 : Nat := (show Entry (fold8 (miss0 wP32 wP31 0) ||| fold8 (miss0 wP33 wP32 0) ||| fold8 (miss0 wP34 wP33 0) ||| fold8 (miss0 wP35 wP34 0) ||| fold8 (miss0 wP36 wP35 0) ||| fold8 (miss0 wP37 wP36 0) ||| fold8 (miss0 wP38 wP37 0) ||| fold8 (miss0 wP39 wP38 0)) from by
  dsimp [wP31,wP32,wP33,wP34,wP35,wP36,wP37,wP38,wP39,miss0,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x0x40 : Nat := (show Entry (fold8 (miss0 wP40 wP39 0) ||| fold8 (miss0 wP41 wP40 0) ||| fold8 (miss0 wP42 wP41 0) ||| fold8 (miss0 wP43 wP42 0) ||| fold8 (miss0 wP44 wP43 0) ||| fold8 (miss0 wP45 wP44 0) ||| fold8 (miss0 wP46 wP45 0) ||| fold8 (miss0 wP47 wP46 0)) from by
  dsimp [wP39,wP40,wP41,wP42,wP43,wP44,wP45,wP46,wP47,miss0,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x0x48 : Nat := (show Entry (fold8 (miss0 wP48 wP47 0) ||| fold8 (miss0 wP49 wP48 0) ||| fold8 (miss0 wP50 wP49 0) ||| fold8 (miss0 wP51 wP50 0) ||| fold8 (miss0 wP52 wP51 0) ||| fold8 (miss0 wP53 wP52 0) ||| fold8 (miss0 wP54 wP53 0) ||| fold8 (miss0 wP55 wP54 0)) from by
  dsimp [wP47,wP48,wP49,wP50,wP51,wP52,wP53,wP54,wP55,miss0,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x0x56 : Nat := (show Entry (fold8 (miss0 wP56 wP55 0) ||| fold8 (miss0 wP57 wP56 0) ||| fold8 (miss0 wP58 wP57 0) ||| fold8 (miss0 wP59 wP58 0) ||| fold8 (miss0 wP60 wP59 0) ||| fold8 (miss0 wP61 wP60 0) ||| fold8 (miss0 wP62 wP61 0) ||| fold8 (miss0 wP63 wP62 0)) from by
  dsimp [wP55,wP56,wP57,wP58,wP59,wP60,wP61,wP62,wP63,miss0,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x0x64 : Nat := (show Entry (fold8 (miss0 wP64 wP63 0) ||| fold8 (miss0 wP65 wP64 0) ||| fold8 (miss0 wP66 wP65 0) ||| fold8 (miss0 wP67 wP66 0) ||| fold8 (miss0 wP68 wP67 0) ||| fold8 (miss0 wP69 wP68 0) ||| fold8 (miss0 wP70 wP69 0) ||| fold8 (miss0 wP71 wP70 0)) from by
  dsimp [wP63,wP64,wP65,wP66,wP67,wP68,wP69,wP70,wP71,miss0,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x0x72 : Nat := (show Entry (fold8 (miss0 wP72 wP71 0) ||| fold8 (miss0 wP73 wP72 0) ||| fold8 (miss0 wP74 wP73 0) ||| fold8 (miss0 wP75 wP74 0) ||| fold8 (miss0 wP76 wP75 0) ||| fold8 (miss0 wP77 wP76 0) ||| fold8 (miss0 wP78 wP77 0) ||| fold8 (miss0 wP79 wP78 0)) from by
  dsimp [wP71,wP72,wP73,wP74,wP75,wP76,wP77,wP78,wP79,miss0,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x0x80 : Nat := (show Entry (fold8 (miss0 wP80 wP79 0) ||| fold8 (miss0 wP81 wP80 0) ||| fold8 (miss0 wP82 wP81 0) ||| fold8 (miss0 wP83 wP82 0) ||| fold8 (miss0 wP84 wP83 0) ||| fold8 (miss0 wP85 wP84 0) ||| fold8 (miss0 wP86 wP85 0) ||| fold8 (miss0 wP87 wP86 0)) from by
  dsimp [wP79,wP80,wP81,wP82,wP83,wP84,wP85,wP86,wP87,miss0,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x0x88 : Nat := (show Entry (fold8 (miss0 wP88 wP87 0) ||| fold8 (miss0 wP89 wP88 0) ||| fold8 (miss0 wP90 wP89 0) ||| fold8 (miss0 wP91 wP90 0) ||| fold8 (miss0 wP92 wP91 0) ||| fold8 (miss0 wP93 wP92 0) ||| fold8 (miss0 wP94 wP93 0) ||| fold8 (miss0 wP95 wP94 0)) from by
  dsimp [wP87,wP88,wP89,wP90,wP91,wP92,wP93,wP94,wP95,miss0,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x0x96 : Nat := (show Entry (fold8 (miss0 wP96 wP95 0) ||| fold8 (miss0 wP97 wP96 0) ||| fold8 (miss0 wP98 wP97 0) ||| fold8 (miss0 wP99 wP98 0) ||| fold8 (miss0 wP100 wP99 0) ||| fold8 (miss0 wP101 wP100 0) ||| fold8 (miss0 wP102 wP101 0) ||| fold8 (miss0 wP103 wP102 0)) from by
  dsimp [wP95,wP96,wP97,wP98,wP99,wP100,wP101,wP102,wP103,miss0,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x0x104 : Nat := (show Entry (fold8 (miss0 wP104 wP103 0) ||| fold8 (miss0 wP105 wP104 0) ||| fold8 (miss0 wP106 wP105 0) ||| fold8 (miss0 wP107 wP106 0) ||| fold8 (miss0 wP108 wP107 0) ||| fold8 (miss0 wP109 wP108 0) ||| fold8 (miss0 wP110 wP109 0) ||| fold8 (miss0 wP111 wP110 0)) from by
  dsimp [wP103,wP104,wP105,wP106,wP107,wP108,wP109,wP110,wP111,miss0,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x0x112 : Nat := (show Entry (fold8 (miss0 wP112 wP111 0) ||| fold8 (miss0 wP113 wP112 0) ||| fold8 (miss0 wP114 wP113 0) ||| fold8 (miss0 wP115 wP114 0) ||| fold8 (miss0 wP116 wP115 0) ||| fold8 (miss0 wP117 wP116 0) ||| fold8 (miss0 wP118 wP117 0) ||| fold8 (miss0 wP119 wP118 0)) from by
  dsimp [wP111,wP112,wP113,wP114,wP115,wP116,wP117,wP118,wP119,miss0,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x0x120 : Nat := (show Entry (fold8 (miss0 wP120 wP119 0) ||| fold8 (miss0 wP121 wP120 0) ||| fold8 (miss0 wP122 wP121 0) ||| fold8 (miss0 wP123 wP122 0) ||| fold8 (miss0 wP124 wP123 0) ||| fold8 (miss0 wP125 wP124 0) ||| fold8 (miss0 wP126 wP125 0) ||| fold8 (miss0 wP127 wP126 0)) from by
  dsimp [wP119,wP120,wP121,wP122,wP123,wP124,wP125,wP126,wP127,miss0,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def v0x0 : Nat := (show Entry (piece0x0x0 ||| piece0x0x8 ||| piece0x0x16 ||| piece0x0x24 ||| piece0x0x32 ||| piece0x0x40 ||| piece0x0x48 ||| piece0x0x56 ||| piece0x0x64 ||| piece0x0x72 ||| piece0x0x80 ||| piece0x0x88 ||| piece0x0x96 ||| piece0x0x104 ||| piece0x0x112 ||| piece0x0x120) from by
  dsimp [piece0x0x0,piece0x0x8,piece0x0x16,piece0x0x24,piece0x0x32,piece0x0x40,piece0x0x48,piece0x0x56,piece0x0x64,piece0x0x72,piece0x0x80,piece0x0x88,piece0x0x96,piece0x0x104,piece0x0x112,piece0x0x120,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x1x0 : Nat := (show Entry (turn 16777217 0 (miss0 wP0 0 ((1 <<< 4194304)-1)) ||| turn 16777217 16777215 (miss0 wP1 wP0 0) ||| turn 16777217 16777213 (miss0 wP2 wP1 0) ||| turn 16777217 16777211 (miss0 wP3 wP2 0) ||| turn 16777217 16777209 (miss0 wP4 wP3 0) ||| turn 16777217 16777207 (miss0 wP5 wP4 0) ||| turn 16777217 16777205 (miss0 wP6 wP5 0) ||| turn 16777217 16777203 (miss0 wP7 wP6 0)) from by
  dsimp [wP0,wP1,wP2,wP3,wP4,wP5,wP6,wP7,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x1x8 : Nat := (show Entry (turn 16777217 16777201 (miss0 wP8 wP7 0) ||| turn 16777217 16777199 (miss0 wP9 wP8 0) ||| turn 16777217 16777197 (miss0 wP10 wP9 0) ||| turn 16777217 16777195 (miss0 wP11 wP10 0) ||| turn 16777217 16777193 (miss0 wP12 wP11 0) ||| turn 16777217 16777191 (miss0 wP13 wP12 0) ||| turn 16777217 16777189 (miss0 wP14 wP13 0) ||| turn 16777217 16777187 (miss0 wP15 wP14 0)) from by
  dsimp [wP7,wP8,wP9,wP10,wP11,wP12,wP13,wP14,wP15,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x1x16 : Nat := (show Entry (turn 16777217 16777185 (miss0 wP16 wP15 0) ||| turn 16777217 16777183 (miss0 wP17 wP16 0) ||| turn 16777217 16777181 (miss0 wP18 wP17 0) ||| turn 16777217 16777179 (miss0 wP19 wP18 0) ||| turn 16777217 16777177 (miss0 wP20 wP19 0) ||| turn 16777217 16777175 (miss0 wP21 wP20 0) ||| turn 16777217 16777173 (miss0 wP22 wP21 0) ||| turn 16777217 16777171 (miss0 wP23 wP22 0)) from by
  dsimp [wP15,wP16,wP17,wP18,wP19,wP20,wP21,wP22,wP23,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x1x24 : Nat := (show Entry (turn 16777217 16777169 (miss0 wP24 wP23 0) ||| turn 16777217 16777167 (miss0 wP25 wP24 0) ||| turn 16777217 16777165 (miss0 wP26 wP25 0) ||| turn 16777217 16777163 (miss0 wP27 wP26 0) ||| turn 16777217 16777161 (miss0 wP28 wP27 0) ||| turn 16777217 16777159 (miss0 wP29 wP28 0) ||| turn 16777217 16777157 (miss0 wP30 wP29 0) ||| turn 16777217 16777155 (miss0 wP31 wP30 0)) from by
  dsimp [wP23,wP24,wP25,wP26,wP27,wP28,wP29,wP30,wP31,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x1x32 : Nat := (show Entry (turn 16777217 16777153 (miss0 wP32 wP31 0) ||| turn 16777217 16777151 (miss0 wP33 wP32 0) ||| turn 16777217 16777149 (miss0 wP34 wP33 0) ||| turn 16777217 16777147 (miss0 wP35 wP34 0) ||| turn 16777217 16777145 (miss0 wP36 wP35 0) ||| turn 16777217 16777143 (miss0 wP37 wP36 0) ||| turn 16777217 16777141 (miss0 wP38 wP37 0) ||| turn 16777217 16777139 (miss0 wP39 wP38 0)) from by
  dsimp [wP31,wP32,wP33,wP34,wP35,wP36,wP37,wP38,wP39,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x1x40 : Nat := (show Entry (turn 16777217 16777137 (miss0 wP40 wP39 0) ||| turn 16777217 16777135 (miss0 wP41 wP40 0) ||| turn 16777217 16777133 (miss0 wP42 wP41 0) ||| turn 16777217 16777131 (miss0 wP43 wP42 0) ||| turn 16777217 16777129 (miss0 wP44 wP43 0) ||| turn 16777217 16777127 (miss0 wP45 wP44 0) ||| turn 16777217 16777125 (miss0 wP46 wP45 0) ||| turn 16777217 16777123 (miss0 wP47 wP46 0)) from by
  dsimp [wP39,wP40,wP41,wP42,wP43,wP44,wP45,wP46,wP47,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x1x48 : Nat := (show Entry (turn 16777217 16777121 (miss0 wP48 wP47 0) ||| turn 16777217 16777119 (miss0 wP49 wP48 0) ||| turn 16777217 16777117 (miss0 wP50 wP49 0) ||| turn 16777217 16777115 (miss0 wP51 wP50 0) ||| turn 16777217 16777113 (miss0 wP52 wP51 0) ||| turn 16777217 16777111 (miss0 wP53 wP52 0) ||| turn 16777217 16777109 (miss0 wP54 wP53 0) ||| turn 16777217 16777107 (miss0 wP55 wP54 0)) from by
  dsimp [wP47,wP48,wP49,wP50,wP51,wP52,wP53,wP54,wP55,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x1x56 : Nat := (show Entry (turn 16777217 16777105 (miss0 wP56 wP55 0) ||| turn 16777217 16777103 (miss0 wP57 wP56 0) ||| turn 16777217 16777101 (miss0 wP58 wP57 0) ||| turn 16777217 16777099 (miss0 wP59 wP58 0) ||| turn 16777217 16777097 (miss0 wP60 wP59 0) ||| turn 16777217 16777095 (miss0 wP61 wP60 0) ||| turn 16777217 16777093 (miss0 wP62 wP61 0) ||| turn 16777217 16777091 (miss0 wP63 wP62 0)) from by
  dsimp [wP55,wP56,wP57,wP58,wP59,wP60,wP61,wP62,wP63,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x1x64 : Nat := (show Entry (turn 16777217 16777089 (miss0 wP64 wP63 0) ||| turn 16777217 16777087 (miss0 wP65 wP64 0) ||| turn 16777217 16777085 (miss0 wP66 wP65 0) ||| turn 16777217 16777083 (miss0 wP67 wP66 0) ||| turn 16777217 16777081 (miss0 wP68 wP67 0) ||| turn 16777217 16777079 (miss0 wP69 wP68 0) ||| turn 16777217 16777077 (miss0 wP70 wP69 0) ||| turn 16777217 16777075 (miss0 wP71 wP70 0)) from by
  dsimp [wP63,wP64,wP65,wP66,wP67,wP68,wP69,wP70,wP71,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x1x72 : Nat := (show Entry (turn 16777217 16777073 (miss0 wP72 wP71 0) ||| turn 16777217 16777071 (miss0 wP73 wP72 0) ||| turn 16777217 16777069 (miss0 wP74 wP73 0) ||| turn 16777217 16777067 (miss0 wP75 wP74 0) ||| turn 16777217 16777065 (miss0 wP76 wP75 0) ||| turn 16777217 16777063 (miss0 wP77 wP76 0) ||| turn 16777217 16777061 (miss0 wP78 wP77 0) ||| turn 16777217 16777059 (miss0 wP79 wP78 0)) from by
  dsimp [wP71,wP72,wP73,wP74,wP75,wP76,wP77,wP78,wP79,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x1x80 : Nat := (show Entry (turn 16777217 16777057 (miss0 wP80 wP79 0) ||| turn 16777217 16777055 (miss0 wP81 wP80 0) ||| turn 16777217 16777053 (miss0 wP82 wP81 0) ||| turn 16777217 16777051 (miss0 wP83 wP82 0) ||| turn 16777217 16777049 (miss0 wP84 wP83 0) ||| turn 16777217 16777047 (miss0 wP85 wP84 0) ||| turn 16777217 16777045 (miss0 wP86 wP85 0) ||| turn 16777217 16777043 (miss0 wP87 wP86 0)) from by
  dsimp [wP79,wP80,wP81,wP82,wP83,wP84,wP85,wP86,wP87,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x1x88 : Nat := (show Entry (turn 16777217 16777041 (miss0 wP88 wP87 0) ||| turn 16777217 16777039 (miss0 wP89 wP88 0) ||| turn 16777217 16777037 (miss0 wP90 wP89 0) ||| turn 16777217 16777035 (miss0 wP91 wP90 0) ||| turn 16777217 16777033 (miss0 wP92 wP91 0) ||| turn 16777217 16777031 (miss0 wP93 wP92 0) ||| turn 16777217 16777029 (miss0 wP94 wP93 0) ||| turn 16777217 16777027 (miss0 wP95 wP94 0)) from by
  dsimp [wP87,wP88,wP89,wP90,wP91,wP92,wP93,wP94,wP95,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x1x96 : Nat := (show Entry (turn 16777217 16777025 (miss0 wP96 wP95 0) ||| turn 16777217 16777023 (miss0 wP97 wP96 0) ||| turn 16777217 16777021 (miss0 wP98 wP97 0) ||| turn 16777217 16777019 (miss0 wP99 wP98 0) ||| turn 16777217 16777017 (miss0 wP100 wP99 0) ||| turn 16777217 16777015 (miss0 wP101 wP100 0) ||| turn 16777217 16777013 (miss0 wP102 wP101 0) ||| turn 16777217 16777011 (miss0 wP103 wP102 0)) from by
  dsimp [wP95,wP96,wP97,wP98,wP99,wP100,wP101,wP102,wP103,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x1x104 : Nat := (show Entry (turn 16777217 16777009 (miss0 wP104 wP103 0) ||| turn 16777217 16777007 (miss0 wP105 wP104 0) ||| turn 16777217 16777005 (miss0 wP106 wP105 0) ||| turn 16777217 16777003 (miss0 wP107 wP106 0) ||| turn 16777217 16777001 (miss0 wP108 wP107 0) ||| turn 16777217 16776999 (miss0 wP109 wP108 0) ||| turn 16777217 16776997 (miss0 wP110 wP109 0) ||| turn 16777217 16776995 (miss0 wP111 wP110 0)) from by
  dsimp [wP103,wP104,wP105,wP106,wP107,wP108,wP109,wP110,wP111,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x1x112 : Nat := (show Entry (turn 16777217 16776993 (miss0 wP112 wP111 0) ||| turn 16777217 16776991 (miss0 wP113 wP112 0) ||| turn 16777217 16776989 (miss0 wP114 wP113 0) ||| turn 16777217 16776987 (miss0 wP115 wP114 0) ||| turn 16777217 16776985 (miss0 wP116 wP115 0) ||| turn 16777217 16776983 (miss0 wP117 wP116 0) ||| turn 16777217 16776981 (miss0 wP118 wP117 0) ||| turn 16777217 16776979 (miss0 wP119 wP118 0)) from by
  dsimp [wP111,wP112,wP113,wP114,wP115,wP116,wP117,wP118,wP119,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x1x120 : Nat := (show Entry (turn 16777217 16776977 (miss0 wP120 wP119 0) ||| turn 16777217 16776975 (miss0 wP121 wP120 0) ||| turn 16777217 16776973 (miss0 wP122 wP121 0) ||| turn 16777217 16776971 (miss0 wP123 wP122 0) ||| turn 16777217 16776969 (miss0 wP124 wP123 0) ||| turn 16777217 16776967 (miss0 wP125 wP124 0) ||| turn 16777217 16776965 (miss0 wP126 wP125 0) ||| turn 16777217 16776963 (miss0 wP127 wP126 0)) from by
  dsimp [wP119,wP120,wP121,wP122,wP123,wP124,wP125,wP126,wP127,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def v0x1 : Nat := (show Entry (piece0x1x0 ||| piece0x1x8 ||| piece0x1x16 ||| piece0x1x24 ||| piece0x1x32 ||| piece0x1x40 ||| piece0x1x48 ||| piece0x1x56 ||| piece0x1x64 ||| piece0x1x72 ||| piece0x1x80 ||| piece0x1x88 ||| piece0x1x96 ||| piece0x1x104 ||| piece0x1x112 ||| piece0x1x120) from by
  dsimp [piece0x1x0,piece0x1x8,piece0x1x16,piece0x1x24,piece0x1x32,piece0x1x40,piece0x1x48,piece0x1x56,piece0x1x64,piece0x1x72,piece0x1x80,piece0x1x88,piece0x1x96,piece0x1x104,piece0x1x112,piece0x1x120,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x2x0 : Nat := (show Entry (turn 16777541 0 (miss0 wP0 0 ((1 <<< 4194304)-1)) ||| turn 16777541 16776891 (miss0 wP1 wP0 0) ||| turn 16777541 16776241 (miss0 wP2 wP1 0) ||| turn 16777541 16775591 (miss0 wP3 wP2 0) ||| turn 16777541 16774941 (miss0 wP4 wP3 0) ||| turn 16777541 16774291 (miss0 wP5 wP4 0) ||| turn 16777541 16773641 (miss0 wP6 wP5 0) ||| turn 16777541 16772991 (miss0 wP7 wP6 0)) from by
  dsimp [wP0,wP1,wP2,wP3,wP4,wP5,wP6,wP7,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x2x8 : Nat := (show Entry (turn 16777541 16772341 (miss0 wP8 wP7 0) ||| turn 16777541 16771691 (miss0 wP9 wP8 0) ||| turn 16777541 16771041 (miss0 wP10 wP9 0) ||| turn 16777541 16770391 (miss0 wP11 wP10 0) ||| turn 16777541 16769741 (miss0 wP12 wP11 0) ||| turn 16777541 16769091 (miss0 wP13 wP12 0) ||| turn 16777541 16768441 (miss0 wP14 wP13 0) ||| turn 16777541 16767791 (miss0 wP15 wP14 0)) from by
  dsimp [wP7,wP8,wP9,wP10,wP11,wP12,wP13,wP14,wP15,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x2x16 : Nat := (show Entry (turn 16777541 16767141 (miss0 wP16 wP15 0) ||| turn 16777541 16766491 (miss0 wP17 wP16 0) ||| turn 16777541 16765841 (miss0 wP18 wP17 0) ||| turn 16777541 16765191 (miss0 wP19 wP18 0) ||| turn 16777541 16764541 (miss0 wP20 wP19 0) ||| turn 16777541 16763891 (miss0 wP21 wP20 0) ||| turn 16777541 16763241 (miss0 wP22 wP21 0) ||| turn 16777541 16762591 (miss0 wP23 wP22 0)) from by
  dsimp [wP15,wP16,wP17,wP18,wP19,wP20,wP21,wP22,wP23,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x2x24 : Nat := (show Entry (turn 16777541 16761941 (miss0 wP24 wP23 0) ||| turn 16777541 16761291 (miss0 wP25 wP24 0) ||| turn 16777541 16760641 (miss0 wP26 wP25 0) ||| turn 16777541 16759991 (miss0 wP27 wP26 0) ||| turn 16777541 16759341 (miss0 wP28 wP27 0) ||| turn 16777541 16758691 (miss0 wP29 wP28 0) ||| turn 16777541 16758041 (miss0 wP30 wP29 0) ||| turn 16777541 16757391 (miss0 wP31 wP30 0)) from by
  dsimp [wP23,wP24,wP25,wP26,wP27,wP28,wP29,wP30,wP31,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x2x32 : Nat := (show Entry (turn 16777541 16756741 (miss0 wP32 wP31 0) ||| turn 16777541 16756091 (miss0 wP33 wP32 0) ||| turn 16777541 16755441 (miss0 wP34 wP33 0) ||| turn 16777541 16754791 (miss0 wP35 wP34 0) ||| turn 16777541 16754141 (miss0 wP36 wP35 0) ||| turn 16777541 16753491 (miss0 wP37 wP36 0) ||| turn 16777541 16752841 (miss0 wP38 wP37 0) ||| turn 16777541 16752191 (miss0 wP39 wP38 0)) from by
  dsimp [wP31,wP32,wP33,wP34,wP35,wP36,wP37,wP38,wP39,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x2x40 : Nat := (show Entry (turn 16777541 16751541 (miss0 wP40 wP39 0) ||| turn 16777541 16750891 (miss0 wP41 wP40 0) ||| turn 16777541 16750241 (miss0 wP42 wP41 0) ||| turn 16777541 16749591 (miss0 wP43 wP42 0) ||| turn 16777541 16748941 (miss0 wP44 wP43 0) ||| turn 16777541 16748291 (miss0 wP45 wP44 0) ||| turn 16777541 16747641 (miss0 wP46 wP45 0) ||| turn 16777541 16746991 (miss0 wP47 wP46 0)) from by
  dsimp [wP39,wP40,wP41,wP42,wP43,wP44,wP45,wP46,wP47,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x2x48 : Nat := (show Entry (turn 16777541 16746341 (miss0 wP48 wP47 0) ||| turn 16777541 16745691 (miss0 wP49 wP48 0) ||| turn 16777541 16745041 (miss0 wP50 wP49 0) ||| turn 16777541 16744391 (miss0 wP51 wP50 0) ||| turn 16777541 16743741 (miss0 wP52 wP51 0) ||| turn 16777541 16743091 (miss0 wP53 wP52 0) ||| turn 16777541 16742441 (miss0 wP54 wP53 0) ||| turn 16777541 16741791 (miss0 wP55 wP54 0)) from by
  dsimp [wP47,wP48,wP49,wP50,wP51,wP52,wP53,wP54,wP55,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x2x56 : Nat := (show Entry (turn 16777541 16741141 (miss0 wP56 wP55 0) ||| turn 16777541 16740491 (miss0 wP57 wP56 0) ||| turn 16777541 16739841 (miss0 wP58 wP57 0) ||| turn 16777541 16739191 (miss0 wP59 wP58 0) ||| turn 16777541 16738541 (miss0 wP60 wP59 0) ||| turn 16777541 16737891 (miss0 wP61 wP60 0) ||| turn 16777541 16737241 (miss0 wP62 wP61 0) ||| turn 16777541 16736591 (miss0 wP63 wP62 0)) from by
  dsimp [wP55,wP56,wP57,wP58,wP59,wP60,wP61,wP62,wP63,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x2x64 : Nat := (show Entry (turn 16777541 16735941 (miss0 wP64 wP63 0) ||| turn 16777541 16735291 (miss0 wP65 wP64 0) ||| turn 16777541 16734641 (miss0 wP66 wP65 0) ||| turn 16777541 16733991 (miss0 wP67 wP66 0) ||| turn 16777541 16733341 (miss0 wP68 wP67 0) ||| turn 16777541 16732691 (miss0 wP69 wP68 0) ||| turn 16777541 16732041 (miss0 wP70 wP69 0) ||| turn 16777541 16731391 (miss0 wP71 wP70 0)) from by
  dsimp [wP63,wP64,wP65,wP66,wP67,wP68,wP69,wP70,wP71,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x2x72 : Nat := (show Entry (turn 16777541 16730741 (miss0 wP72 wP71 0) ||| turn 16777541 16730091 (miss0 wP73 wP72 0) ||| turn 16777541 16729441 (miss0 wP74 wP73 0) ||| turn 16777541 16728791 (miss0 wP75 wP74 0) ||| turn 16777541 16728141 (miss0 wP76 wP75 0) ||| turn 16777541 16727491 (miss0 wP77 wP76 0) ||| turn 16777541 16726841 (miss0 wP78 wP77 0) ||| turn 16777541 16726191 (miss0 wP79 wP78 0)) from by
  dsimp [wP71,wP72,wP73,wP74,wP75,wP76,wP77,wP78,wP79,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x2x80 : Nat := (show Entry (turn 16777541 16725541 (miss0 wP80 wP79 0) ||| turn 16777541 16724891 (miss0 wP81 wP80 0) ||| turn 16777541 16724241 (miss0 wP82 wP81 0) ||| turn 16777541 16723591 (miss0 wP83 wP82 0) ||| turn 16777541 16722941 (miss0 wP84 wP83 0) ||| turn 16777541 16722291 (miss0 wP85 wP84 0) ||| turn 16777541 16721641 (miss0 wP86 wP85 0) ||| turn 16777541 16720991 (miss0 wP87 wP86 0)) from by
  dsimp [wP79,wP80,wP81,wP82,wP83,wP84,wP85,wP86,wP87,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x2x88 : Nat := (show Entry (turn 16777541 16720341 (miss0 wP88 wP87 0) ||| turn 16777541 16719691 (miss0 wP89 wP88 0) ||| turn 16777541 16719041 (miss0 wP90 wP89 0) ||| turn 16777541 16718391 (miss0 wP91 wP90 0) ||| turn 16777541 16717741 (miss0 wP92 wP91 0) ||| turn 16777541 16717091 (miss0 wP93 wP92 0) ||| turn 16777541 16716441 (miss0 wP94 wP93 0) ||| turn 16777541 16715791 (miss0 wP95 wP94 0)) from by
  dsimp [wP87,wP88,wP89,wP90,wP91,wP92,wP93,wP94,wP95,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x2x96 : Nat := (show Entry (turn 16777541 16715141 (miss0 wP96 wP95 0) ||| turn 16777541 16714491 (miss0 wP97 wP96 0) ||| turn 16777541 16713841 (miss0 wP98 wP97 0) ||| turn 16777541 16713191 (miss0 wP99 wP98 0) ||| turn 16777541 16712541 (miss0 wP100 wP99 0) ||| turn 16777541 16711891 (miss0 wP101 wP100 0) ||| turn 16777541 16711241 (miss0 wP102 wP101 0) ||| turn 16777541 16710591 (miss0 wP103 wP102 0)) from by
  dsimp [wP95,wP96,wP97,wP98,wP99,wP100,wP101,wP102,wP103,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x2x104 : Nat := (show Entry (turn 16777541 16709941 (miss0 wP104 wP103 0) ||| turn 16777541 16709291 (miss0 wP105 wP104 0) ||| turn 16777541 16708641 (miss0 wP106 wP105 0) ||| turn 16777541 16707991 (miss0 wP107 wP106 0) ||| turn 16777541 16707341 (miss0 wP108 wP107 0) ||| turn 16777541 16706691 (miss0 wP109 wP108 0) ||| turn 16777541 16706041 (miss0 wP110 wP109 0) ||| turn 16777541 16705391 (miss0 wP111 wP110 0)) from by
  dsimp [wP103,wP104,wP105,wP106,wP107,wP108,wP109,wP110,wP111,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x2x112 : Nat := (show Entry (turn 16777541 16704741 (miss0 wP112 wP111 0) ||| turn 16777541 16704091 (miss0 wP113 wP112 0) ||| turn 16777541 16703441 (miss0 wP114 wP113 0) ||| turn 16777541 16702791 (miss0 wP115 wP114 0) ||| turn 16777541 16702141 (miss0 wP116 wP115 0) ||| turn 16777541 16701491 (miss0 wP117 wP116 0) ||| turn 16777541 16700841 (miss0 wP118 wP117 0) ||| turn 16777541 16700191 (miss0 wP119 wP118 0)) from by
  dsimp [wP111,wP112,wP113,wP114,wP115,wP116,wP117,wP118,wP119,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece0x2x120 : Nat := (show Entry (turn 16777541 16699541 (miss0 wP120 wP119 0) ||| turn 16777541 16698891 (miss0 wP121 wP120 0) ||| turn 16777541 16698241 (miss0 wP122 wP121 0) ||| turn 16777541 16697591 (miss0 wP123 wP122 0) ||| turn 16777541 16696941 (miss0 wP124 wP123 0) ||| turn 16777541 16696291 (miss0 wP125 wP124 0) ||| turn 16777541 16695641 (miss0 wP126 wP125 0) ||| turn 16777541 16694991 (miss0 wP127 wP126 0)) from by
  dsimp [wP119,wP120,wP121,wP122,wP123,wP124,wP125,wP126,wP127,miss0,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def v0x2 : Nat := (show Entry (piece0x2x0 ||| piece0x2x8 ||| piece0x2x16 ||| piece0x2x24 ||| piece0x2x32 ||| piece0x2x40 ||| piece0x2x48 ||| piece0x2x56 ||| piece0x2x64 ||| piece0x2x72 ||| piece0x2x80 ||| piece0x2x88 ||| piece0x2x96 ||| piece0x2x104 ||| piece0x2x112 ||| piece0x2x120) from by
  dsimp [piece0x2x0,piece0x2x8,piece0x2x16,piece0x2x24,piece0x2x32,piece0x2x40,piece0x2x48,piece0x2x56,piece0x2x64,piece0x2x72,piece0x2x80,piece0x2x88,piece0x2x96,piece0x2x104,piece0x2x112,piece0x2x120,id,save]
  exact save _).val
def form0 : List Nat := [v0x0,v0x1,v0x2]
def miss2 (a b skip : Nat) := ((1 <<< 33554432)-1) ^^^
  (keep (a ||| (a <<< 64) ||| (a <<< 1048576) ||| (b >>> 33554368) ||| (b >>> 32505856)) ||| skip)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x0x0 : Nat := (show Entry (fold8 (miss2 wP0 0 ((1 <<< 4194304)-1)) ||| fold8 (miss2 wP1 wP0 0) ||| fold8 (miss2 wP2 wP1 0) ||| fold8 (miss2 wP3 wP2 0) ||| fold8 (miss2 wP4 wP3 0) ||| fold8 (miss2 wP5 wP4 0) ||| fold8 (miss2 wP6 wP5 0) ||| fold8 (miss2 wP7 wP6 0)) from by
  dsimp [wP0,wP1,wP2,wP3,wP4,wP5,wP6,wP7,miss2,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x0x8 : Nat := (show Entry (fold8 (miss2 wP8 wP7 0) ||| fold8 (miss2 wP9 wP8 0) ||| fold8 (miss2 wP10 wP9 0) ||| fold8 (miss2 wP11 wP10 0) ||| fold8 (miss2 wP12 wP11 0) ||| fold8 (miss2 wP13 wP12 0) ||| fold8 (miss2 wP14 wP13 0) ||| fold8 (miss2 wP15 wP14 0)) from by
  dsimp [wP7,wP8,wP9,wP10,wP11,wP12,wP13,wP14,wP15,miss2,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x0x16 : Nat := (show Entry (fold8 (miss2 wP16 wP15 0) ||| fold8 (miss2 wP17 wP16 0) ||| fold8 (miss2 wP18 wP17 0) ||| fold8 (miss2 wP19 wP18 0) ||| fold8 (miss2 wP20 wP19 0) ||| fold8 (miss2 wP21 wP20 0) ||| fold8 (miss2 wP22 wP21 0) ||| fold8 (miss2 wP23 wP22 0)) from by
  dsimp [wP15,wP16,wP17,wP18,wP19,wP20,wP21,wP22,wP23,miss2,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x0x24 : Nat := (show Entry (fold8 (miss2 wP24 wP23 0) ||| fold8 (miss2 wP25 wP24 0) ||| fold8 (miss2 wP26 wP25 0) ||| fold8 (miss2 wP27 wP26 0) ||| fold8 (miss2 wP28 wP27 0) ||| fold8 (miss2 wP29 wP28 0) ||| fold8 (miss2 wP30 wP29 0) ||| fold8 (miss2 wP31 wP30 0)) from by
  dsimp [wP23,wP24,wP25,wP26,wP27,wP28,wP29,wP30,wP31,miss2,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x0x32 : Nat := (show Entry (fold8 (miss2 wP32 wP31 0) ||| fold8 (miss2 wP33 wP32 0) ||| fold8 (miss2 wP34 wP33 0) ||| fold8 (miss2 wP35 wP34 0) ||| fold8 (miss2 wP36 wP35 0) ||| fold8 (miss2 wP37 wP36 0) ||| fold8 (miss2 wP38 wP37 0) ||| fold8 (miss2 wP39 wP38 0)) from by
  dsimp [wP31,wP32,wP33,wP34,wP35,wP36,wP37,wP38,wP39,miss2,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x0x40 : Nat := (show Entry (fold8 (miss2 wP40 wP39 0) ||| fold8 (miss2 wP41 wP40 0) ||| fold8 (miss2 wP42 wP41 0) ||| fold8 (miss2 wP43 wP42 0) ||| fold8 (miss2 wP44 wP43 0) ||| fold8 (miss2 wP45 wP44 0) ||| fold8 (miss2 wP46 wP45 0) ||| fold8 (miss2 wP47 wP46 0)) from by
  dsimp [wP39,wP40,wP41,wP42,wP43,wP44,wP45,wP46,wP47,miss2,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x0x48 : Nat := (show Entry (fold8 (miss2 wP48 wP47 0) ||| fold8 (miss2 wP49 wP48 0) ||| fold8 (miss2 wP50 wP49 0) ||| fold8 (miss2 wP51 wP50 0) ||| fold8 (miss2 wP52 wP51 0) ||| fold8 (miss2 wP53 wP52 0) ||| fold8 (miss2 wP54 wP53 0) ||| fold8 (miss2 wP55 wP54 0)) from by
  dsimp [wP47,wP48,wP49,wP50,wP51,wP52,wP53,wP54,wP55,miss2,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x0x56 : Nat := (show Entry (fold8 (miss2 wP56 wP55 0) ||| fold8 (miss2 wP57 wP56 0) ||| fold8 (miss2 wP58 wP57 0) ||| fold8 (miss2 wP59 wP58 0) ||| fold8 (miss2 wP60 wP59 0) ||| fold8 (miss2 wP61 wP60 0) ||| fold8 (miss2 wP62 wP61 0) ||| fold8 (miss2 wP63 wP62 0)) from by
  dsimp [wP55,wP56,wP57,wP58,wP59,wP60,wP61,wP62,wP63,miss2,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x0x64 : Nat := (show Entry (fold8 (miss2 wP64 wP63 0) ||| fold8 (miss2 wP65 wP64 0) ||| fold8 (miss2 wP66 wP65 0) ||| fold8 (miss2 wP67 wP66 0) ||| fold8 (miss2 wP68 wP67 0) ||| fold8 (miss2 wP69 wP68 0) ||| fold8 (miss2 wP70 wP69 0) ||| fold8 (miss2 wP71 wP70 0)) from by
  dsimp [wP63,wP64,wP65,wP66,wP67,wP68,wP69,wP70,wP71,miss2,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x0x72 : Nat := (show Entry (fold8 (miss2 wP72 wP71 0) ||| fold8 (miss2 wP73 wP72 0) ||| fold8 (miss2 wP74 wP73 0) ||| fold8 (miss2 wP75 wP74 0) ||| fold8 (miss2 wP76 wP75 0) ||| fold8 (miss2 wP77 wP76 0) ||| fold8 (miss2 wP78 wP77 0) ||| fold8 (miss2 wP79 wP78 0)) from by
  dsimp [wP71,wP72,wP73,wP74,wP75,wP76,wP77,wP78,wP79,miss2,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x0x80 : Nat := (show Entry (fold8 (miss2 wP80 wP79 0) ||| fold8 (miss2 wP81 wP80 0) ||| fold8 (miss2 wP82 wP81 0) ||| fold8 (miss2 wP83 wP82 0) ||| fold8 (miss2 wP84 wP83 0) ||| fold8 (miss2 wP85 wP84 0) ||| fold8 (miss2 wP86 wP85 0) ||| fold8 (miss2 wP87 wP86 0)) from by
  dsimp [wP79,wP80,wP81,wP82,wP83,wP84,wP85,wP86,wP87,miss2,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x0x88 : Nat := (show Entry (fold8 (miss2 wP88 wP87 0) ||| fold8 (miss2 wP89 wP88 0) ||| fold8 (miss2 wP90 wP89 0) ||| fold8 (miss2 wP91 wP90 0) ||| fold8 (miss2 wP92 wP91 0) ||| fold8 (miss2 wP93 wP92 0) ||| fold8 (miss2 wP94 wP93 0) ||| fold8 (miss2 wP95 wP94 0)) from by
  dsimp [wP87,wP88,wP89,wP90,wP91,wP92,wP93,wP94,wP95,miss2,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x0x96 : Nat := (show Entry (fold8 (miss2 wP96 wP95 0) ||| fold8 (miss2 wP97 wP96 0) ||| fold8 (miss2 wP98 wP97 0) ||| fold8 (miss2 wP99 wP98 0) ||| fold8 (miss2 wP100 wP99 0) ||| fold8 (miss2 wP101 wP100 0) ||| fold8 (miss2 wP102 wP101 0) ||| fold8 (miss2 wP103 wP102 0)) from by
  dsimp [wP95,wP96,wP97,wP98,wP99,wP100,wP101,wP102,wP103,miss2,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x0x104 : Nat := (show Entry (fold8 (miss2 wP104 wP103 0) ||| fold8 (miss2 wP105 wP104 0) ||| fold8 (miss2 wP106 wP105 0) ||| fold8 (miss2 wP107 wP106 0) ||| fold8 (miss2 wP108 wP107 0) ||| fold8 (miss2 wP109 wP108 0) ||| fold8 (miss2 wP110 wP109 0) ||| fold8 (miss2 wP111 wP110 0)) from by
  dsimp [wP103,wP104,wP105,wP106,wP107,wP108,wP109,wP110,wP111,miss2,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x0x112 : Nat := (show Entry (fold8 (miss2 wP112 wP111 0) ||| fold8 (miss2 wP113 wP112 0) ||| fold8 (miss2 wP114 wP113 0) ||| fold8 (miss2 wP115 wP114 0) ||| fold8 (miss2 wP116 wP115 0) ||| fold8 (miss2 wP117 wP116 0) ||| fold8 (miss2 wP118 wP117 0) ||| fold8 (miss2 wP119 wP118 0)) from by
  dsimp [wP111,wP112,wP113,wP114,wP115,wP116,wP117,wP118,wP119,miss2,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x0x120 : Nat := (show Entry (fold8 (miss2 wP120 wP119 0) ||| fold8 (miss2 wP121 wP120 0) ||| fold8 (miss2 wP122 wP121 0) ||| fold8 (miss2 wP123 wP122 0) ||| fold8 (miss2 wP124 wP123 0) ||| fold8 (miss2 wP125 wP124 0) ||| fold8 (miss2 wP126 wP125 0) ||| fold8 (miss2 wP127 wP126 0)) from by
  dsimp [wP119,wP120,wP121,wP122,wP123,wP124,wP125,wP126,wP127,miss2,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def v2x0 : Nat := (show Entry (piece2x0x0 ||| piece2x0x8 ||| piece2x0x16 ||| piece2x0x24 ||| piece2x0x32 ||| piece2x0x40 ||| piece2x0x48 ||| piece2x0x56 ||| piece2x0x64 ||| piece2x0x72 ||| piece2x0x80 ||| piece2x0x88 ||| piece2x0x96 ||| piece2x0x104 ||| piece2x0x112 ||| piece2x0x120) from by
  dsimp [piece2x0x0,piece2x0x8,piece2x0x16,piece2x0x24,piece2x0x32,piece2x0x40,piece2x0x48,piece2x0x56,piece2x0x64,piece2x0x72,piece2x0x80,piece2x0x88,piece2x0x96,piece2x0x104,piece2x0x112,piece2x0x120,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x1x0 : Nat := (show Entry (turn 16777217 0 (miss2 wP0 0 ((1 <<< 4194304)-1)) ||| turn 16777217 16777215 (miss2 wP1 wP0 0) ||| turn 16777217 16777213 (miss2 wP2 wP1 0) ||| turn 16777217 16777211 (miss2 wP3 wP2 0) ||| turn 16777217 16777209 (miss2 wP4 wP3 0) ||| turn 16777217 16777207 (miss2 wP5 wP4 0) ||| turn 16777217 16777205 (miss2 wP6 wP5 0) ||| turn 16777217 16777203 (miss2 wP7 wP6 0)) from by
  dsimp [wP0,wP1,wP2,wP3,wP4,wP5,wP6,wP7,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x1x8 : Nat := (show Entry (turn 16777217 16777201 (miss2 wP8 wP7 0) ||| turn 16777217 16777199 (miss2 wP9 wP8 0) ||| turn 16777217 16777197 (miss2 wP10 wP9 0) ||| turn 16777217 16777195 (miss2 wP11 wP10 0) ||| turn 16777217 16777193 (miss2 wP12 wP11 0) ||| turn 16777217 16777191 (miss2 wP13 wP12 0) ||| turn 16777217 16777189 (miss2 wP14 wP13 0) ||| turn 16777217 16777187 (miss2 wP15 wP14 0)) from by
  dsimp [wP7,wP8,wP9,wP10,wP11,wP12,wP13,wP14,wP15,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x1x16 : Nat := (show Entry (turn 16777217 16777185 (miss2 wP16 wP15 0) ||| turn 16777217 16777183 (miss2 wP17 wP16 0) ||| turn 16777217 16777181 (miss2 wP18 wP17 0) ||| turn 16777217 16777179 (miss2 wP19 wP18 0) ||| turn 16777217 16777177 (miss2 wP20 wP19 0) ||| turn 16777217 16777175 (miss2 wP21 wP20 0) ||| turn 16777217 16777173 (miss2 wP22 wP21 0) ||| turn 16777217 16777171 (miss2 wP23 wP22 0)) from by
  dsimp [wP15,wP16,wP17,wP18,wP19,wP20,wP21,wP22,wP23,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x1x24 : Nat := (show Entry (turn 16777217 16777169 (miss2 wP24 wP23 0) ||| turn 16777217 16777167 (miss2 wP25 wP24 0) ||| turn 16777217 16777165 (miss2 wP26 wP25 0) ||| turn 16777217 16777163 (miss2 wP27 wP26 0) ||| turn 16777217 16777161 (miss2 wP28 wP27 0) ||| turn 16777217 16777159 (miss2 wP29 wP28 0) ||| turn 16777217 16777157 (miss2 wP30 wP29 0) ||| turn 16777217 16777155 (miss2 wP31 wP30 0)) from by
  dsimp [wP23,wP24,wP25,wP26,wP27,wP28,wP29,wP30,wP31,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x1x32 : Nat := (show Entry (turn 16777217 16777153 (miss2 wP32 wP31 0) ||| turn 16777217 16777151 (miss2 wP33 wP32 0) ||| turn 16777217 16777149 (miss2 wP34 wP33 0) ||| turn 16777217 16777147 (miss2 wP35 wP34 0) ||| turn 16777217 16777145 (miss2 wP36 wP35 0) ||| turn 16777217 16777143 (miss2 wP37 wP36 0) ||| turn 16777217 16777141 (miss2 wP38 wP37 0) ||| turn 16777217 16777139 (miss2 wP39 wP38 0)) from by
  dsimp [wP31,wP32,wP33,wP34,wP35,wP36,wP37,wP38,wP39,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x1x40 : Nat := (show Entry (turn 16777217 16777137 (miss2 wP40 wP39 0) ||| turn 16777217 16777135 (miss2 wP41 wP40 0) ||| turn 16777217 16777133 (miss2 wP42 wP41 0) ||| turn 16777217 16777131 (miss2 wP43 wP42 0) ||| turn 16777217 16777129 (miss2 wP44 wP43 0) ||| turn 16777217 16777127 (miss2 wP45 wP44 0) ||| turn 16777217 16777125 (miss2 wP46 wP45 0) ||| turn 16777217 16777123 (miss2 wP47 wP46 0)) from by
  dsimp [wP39,wP40,wP41,wP42,wP43,wP44,wP45,wP46,wP47,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x1x48 : Nat := (show Entry (turn 16777217 16777121 (miss2 wP48 wP47 0) ||| turn 16777217 16777119 (miss2 wP49 wP48 0) ||| turn 16777217 16777117 (miss2 wP50 wP49 0) ||| turn 16777217 16777115 (miss2 wP51 wP50 0) ||| turn 16777217 16777113 (miss2 wP52 wP51 0) ||| turn 16777217 16777111 (miss2 wP53 wP52 0) ||| turn 16777217 16777109 (miss2 wP54 wP53 0) ||| turn 16777217 16777107 (miss2 wP55 wP54 0)) from by
  dsimp [wP47,wP48,wP49,wP50,wP51,wP52,wP53,wP54,wP55,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x1x56 : Nat := (show Entry (turn 16777217 16777105 (miss2 wP56 wP55 0) ||| turn 16777217 16777103 (miss2 wP57 wP56 0) ||| turn 16777217 16777101 (miss2 wP58 wP57 0) ||| turn 16777217 16777099 (miss2 wP59 wP58 0) ||| turn 16777217 16777097 (miss2 wP60 wP59 0) ||| turn 16777217 16777095 (miss2 wP61 wP60 0) ||| turn 16777217 16777093 (miss2 wP62 wP61 0) ||| turn 16777217 16777091 (miss2 wP63 wP62 0)) from by
  dsimp [wP55,wP56,wP57,wP58,wP59,wP60,wP61,wP62,wP63,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x1x64 : Nat := (show Entry (turn 16777217 16777089 (miss2 wP64 wP63 0) ||| turn 16777217 16777087 (miss2 wP65 wP64 0) ||| turn 16777217 16777085 (miss2 wP66 wP65 0) ||| turn 16777217 16777083 (miss2 wP67 wP66 0) ||| turn 16777217 16777081 (miss2 wP68 wP67 0) ||| turn 16777217 16777079 (miss2 wP69 wP68 0) ||| turn 16777217 16777077 (miss2 wP70 wP69 0) ||| turn 16777217 16777075 (miss2 wP71 wP70 0)) from by
  dsimp [wP63,wP64,wP65,wP66,wP67,wP68,wP69,wP70,wP71,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x1x72 : Nat := (show Entry (turn 16777217 16777073 (miss2 wP72 wP71 0) ||| turn 16777217 16777071 (miss2 wP73 wP72 0) ||| turn 16777217 16777069 (miss2 wP74 wP73 0) ||| turn 16777217 16777067 (miss2 wP75 wP74 0) ||| turn 16777217 16777065 (miss2 wP76 wP75 0) ||| turn 16777217 16777063 (miss2 wP77 wP76 0) ||| turn 16777217 16777061 (miss2 wP78 wP77 0) ||| turn 16777217 16777059 (miss2 wP79 wP78 0)) from by
  dsimp [wP71,wP72,wP73,wP74,wP75,wP76,wP77,wP78,wP79,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x1x80 : Nat := (show Entry (turn 16777217 16777057 (miss2 wP80 wP79 0) ||| turn 16777217 16777055 (miss2 wP81 wP80 0) ||| turn 16777217 16777053 (miss2 wP82 wP81 0) ||| turn 16777217 16777051 (miss2 wP83 wP82 0) ||| turn 16777217 16777049 (miss2 wP84 wP83 0) ||| turn 16777217 16777047 (miss2 wP85 wP84 0) ||| turn 16777217 16777045 (miss2 wP86 wP85 0) ||| turn 16777217 16777043 (miss2 wP87 wP86 0)) from by
  dsimp [wP79,wP80,wP81,wP82,wP83,wP84,wP85,wP86,wP87,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x1x88 : Nat := (show Entry (turn 16777217 16777041 (miss2 wP88 wP87 0) ||| turn 16777217 16777039 (miss2 wP89 wP88 0) ||| turn 16777217 16777037 (miss2 wP90 wP89 0) ||| turn 16777217 16777035 (miss2 wP91 wP90 0) ||| turn 16777217 16777033 (miss2 wP92 wP91 0) ||| turn 16777217 16777031 (miss2 wP93 wP92 0) ||| turn 16777217 16777029 (miss2 wP94 wP93 0) ||| turn 16777217 16777027 (miss2 wP95 wP94 0)) from by
  dsimp [wP87,wP88,wP89,wP90,wP91,wP92,wP93,wP94,wP95,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x1x96 : Nat := (show Entry (turn 16777217 16777025 (miss2 wP96 wP95 0) ||| turn 16777217 16777023 (miss2 wP97 wP96 0) ||| turn 16777217 16777021 (miss2 wP98 wP97 0) ||| turn 16777217 16777019 (miss2 wP99 wP98 0) ||| turn 16777217 16777017 (miss2 wP100 wP99 0) ||| turn 16777217 16777015 (miss2 wP101 wP100 0) ||| turn 16777217 16777013 (miss2 wP102 wP101 0) ||| turn 16777217 16777011 (miss2 wP103 wP102 0)) from by
  dsimp [wP95,wP96,wP97,wP98,wP99,wP100,wP101,wP102,wP103,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x1x104 : Nat := (show Entry (turn 16777217 16777009 (miss2 wP104 wP103 0) ||| turn 16777217 16777007 (miss2 wP105 wP104 0) ||| turn 16777217 16777005 (miss2 wP106 wP105 0) ||| turn 16777217 16777003 (miss2 wP107 wP106 0) ||| turn 16777217 16777001 (miss2 wP108 wP107 0) ||| turn 16777217 16776999 (miss2 wP109 wP108 0) ||| turn 16777217 16776997 (miss2 wP110 wP109 0) ||| turn 16777217 16776995 (miss2 wP111 wP110 0)) from by
  dsimp [wP103,wP104,wP105,wP106,wP107,wP108,wP109,wP110,wP111,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x1x112 : Nat := (show Entry (turn 16777217 16776993 (miss2 wP112 wP111 0) ||| turn 16777217 16776991 (miss2 wP113 wP112 0) ||| turn 16777217 16776989 (miss2 wP114 wP113 0) ||| turn 16777217 16776987 (miss2 wP115 wP114 0) ||| turn 16777217 16776985 (miss2 wP116 wP115 0) ||| turn 16777217 16776983 (miss2 wP117 wP116 0) ||| turn 16777217 16776981 (miss2 wP118 wP117 0) ||| turn 16777217 16776979 (miss2 wP119 wP118 0)) from by
  dsimp [wP111,wP112,wP113,wP114,wP115,wP116,wP117,wP118,wP119,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x1x120 : Nat := (show Entry (turn 16777217 16776977 (miss2 wP120 wP119 0) ||| turn 16777217 16776975 (miss2 wP121 wP120 0) ||| turn 16777217 16776973 (miss2 wP122 wP121 0) ||| turn 16777217 16776971 (miss2 wP123 wP122 0) ||| turn 16777217 16776969 (miss2 wP124 wP123 0) ||| turn 16777217 16776967 (miss2 wP125 wP124 0) ||| turn 16777217 16776965 (miss2 wP126 wP125 0) ||| turn 16777217 16776963 (miss2 wP127 wP126 0)) from by
  dsimp [wP119,wP120,wP121,wP122,wP123,wP124,wP125,wP126,wP127,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def v2x1 : Nat := (show Entry (piece2x1x0 ||| piece2x1x8 ||| piece2x1x16 ||| piece2x1x24 ||| piece2x1x32 ||| piece2x1x40 ||| piece2x1x48 ||| piece2x1x56 ||| piece2x1x64 ||| piece2x1x72 ||| piece2x1x80 ||| piece2x1x88 ||| piece2x1x96 ||| piece2x1x104 ||| piece2x1x112 ||| piece2x1x120) from by
  dsimp [piece2x1x0,piece2x1x8,piece2x1x16,piece2x1x24,piece2x1x32,piece2x1x40,piece2x1x48,piece2x1x56,piece2x1x64,piece2x1x72,piece2x1x80,piece2x1x88,piece2x1x96,piece2x1x104,piece2x1x112,piece2x1x120,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x2x0 : Nat := (show Entry (turn 16777541 0 (miss2 wP0 0 ((1 <<< 4194304)-1)) ||| turn 16777541 16776891 (miss2 wP1 wP0 0) ||| turn 16777541 16776241 (miss2 wP2 wP1 0) ||| turn 16777541 16775591 (miss2 wP3 wP2 0) ||| turn 16777541 16774941 (miss2 wP4 wP3 0) ||| turn 16777541 16774291 (miss2 wP5 wP4 0) ||| turn 16777541 16773641 (miss2 wP6 wP5 0) ||| turn 16777541 16772991 (miss2 wP7 wP6 0)) from by
  dsimp [wP0,wP1,wP2,wP3,wP4,wP5,wP6,wP7,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x2x8 : Nat := (show Entry (turn 16777541 16772341 (miss2 wP8 wP7 0) ||| turn 16777541 16771691 (miss2 wP9 wP8 0) ||| turn 16777541 16771041 (miss2 wP10 wP9 0) ||| turn 16777541 16770391 (miss2 wP11 wP10 0) ||| turn 16777541 16769741 (miss2 wP12 wP11 0) ||| turn 16777541 16769091 (miss2 wP13 wP12 0) ||| turn 16777541 16768441 (miss2 wP14 wP13 0) ||| turn 16777541 16767791 (miss2 wP15 wP14 0)) from by
  dsimp [wP7,wP8,wP9,wP10,wP11,wP12,wP13,wP14,wP15,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x2x16 : Nat := (show Entry (turn 16777541 16767141 (miss2 wP16 wP15 0) ||| turn 16777541 16766491 (miss2 wP17 wP16 0) ||| turn 16777541 16765841 (miss2 wP18 wP17 0) ||| turn 16777541 16765191 (miss2 wP19 wP18 0) ||| turn 16777541 16764541 (miss2 wP20 wP19 0) ||| turn 16777541 16763891 (miss2 wP21 wP20 0) ||| turn 16777541 16763241 (miss2 wP22 wP21 0) ||| turn 16777541 16762591 (miss2 wP23 wP22 0)) from by
  dsimp [wP15,wP16,wP17,wP18,wP19,wP20,wP21,wP22,wP23,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x2x24 : Nat := (show Entry (turn 16777541 16761941 (miss2 wP24 wP23 0) ||| turn 16777541 16761291 (miss2 wP25 wP24 0) ||| turn 16777541 16760641 (miss2 wP26 wP25 0) ||| turn 16777541 16759991 (miss2 wP27 wP26 0) ||| turn 16777541 16759341 (miss2 wP28 wP27 0) ||| turn 16777541 16758691 (miss2 wP29 wP28 0) ||| turn 16777541 16758041 (miss2 wP30 wP29 0) ||| turn 16777541 16757391 (miss2 wP31 wP30 0)) from by
  dsimp [wP23,wP24,wP25,wP26,wP27,wP28,wP29,wP30,wP31,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x2x32 : Nat := (show Entry (turn 16777541 16756741 (miss2 wP32 wP31 0) ||| turn 16777541 16756091 (miss2 wP33 wP32 0) ||| turn 16777541 16755441 (miss2 wP34 wP33 0) ||| turn 16777541 16754791 (miss2 wP35 wP34 0) ||| turn 16777541 16754141 (miss2 wP36 wP35 0) ||| turn 16777541 16753491 (miss2 wP37 wP36 0) ||| turn 16777541 16752841 (miss2 wP38 wP37 0) ||| turn 16777541 16752191 (miss2 wP39 wP38 0)) from by
  dsimp [wP31,wP32,wP33,wP34,wP35,wP36,wP37,wP38,wP39,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x2x40 : Nat := (show Entry (turn 16777541 16751541 (miss2 wP40 wP39 0) ||| turn 16777541 16750891 (miss2 wP41 wP40 0) ||| turn 16777541 16750241 (miss2 wP42 wP41 0) ||| turn 16777541 16749591 (miss2 wP43 wP42 0) ||| turn 16777541 16748941 (miss2 wP44 wP43 0) ||| turn 16777541 16748291 (miss2 wP45 wP44 0) ||| turn 16777541 16747641 (miss2 wP46 wP45 0) ||| turn 16777541 16746991 (miss2 wP47 wP46 0)) from by
  dsimp [wP39,wP40,wP41,wP42,wP43,wP44,wP45,wP46,wP47,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x2x48 : Nat := (show Entry (turn 16777541 16746341 (miss2 wP48 wP47 0) ||| turn 16777541 16745691 (miss2 wP49 wP48 0) ||| turn 16777541 16745041 (miss2 wP50 wP49 0) ||| turn 16777541 16744391 (miss2 wP51 wP50 0) ||| turn 16777541 16743741 (miss2 wP52 wP51 0) ||| turn 16777541 16743091 (miss2 wP53 wP52 0) ||| turn 16777541 16742441 (miss2 wP54 wP53 0) ||| turn 16777541 16741791 (miss2 wP55 wP54 0)) from by
  dsimp [wP47,wP48,wP49,wP50,wP51,wP52,wP53,wP54,wP55,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x2x56 : Nat := (show Entry (turn 16777541 16741141 (miss2 wP56 wP55 0) ||| turn 16777541 16740491 (miss2 wP57 wP56 0) ||| turn 16777541 16739841 (miss2 wP58 wP57 0) ||| turn 16777541 16739191 (miss2 wP59 wP58 0) ||| turn 16777541 16738541 (miss2 wP60 wP59 0) ||| turn 16777541 16737891 (miss2 wP61 wP60 0) ||| turn 16777541 16737241 (miss2 wP62 wP61 0) ||| turn 16777541 16736591 (miss2 wP63 wP62 0)) from by
  dsimp [wP55,wP56,wP57,wP58,wP59,wP60,wP61,wP62,wP63,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x2x64 : Nat := (show Entry (turn 16777541 16735941 (miss2 wP64 wP63 0) ||| turn 16777541 16735291 (miss2 wP65 wP64 0) ||| turn 16777541 16734641 (miss2 wP66 wP65 0) ||| turn 16777541 16733991 (miss2 wP67 wP66 0) ||| turn 16777541 16733341 (miss2 wP68 wP67 0) ||| turn 16777541 16732691 (miss2 wP69 wP68 0) ||| turn 16777541 16732041 (miss2 wP70 wP69 0) ||| turn 16777541 16731391 (miss2 wP71 wP70 0)) from by
  dsimp [wP63,wP64,wP65,wP66,wP67,wP68,wP69,wP70,wP71,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x2x72 : Nat := (show Entry (turn 16777541 16730741 (miss2 wP72 wP71 0) ||| turn 16777541 16730091 (miss2 wP73 wP72 0) ||| turn 16777541 16729441 (miss2 wP74 wP73 0) ||| turn 16777541 16728791 (miss2 wP75 wP74 0) ||| turn 16777541 16728141 (miss2 wP76 wP75 0) ||| turn 16777541 16727491 (miss2 wP77 wP76 0) ||| turn 16777541 16726841 (miss2 wP78 wP77 0) ||| turn 16777541 16726191 (miss2 wP79 wP78 0)) from by
  dsimp [wP71,wP72,wP73,wP74,wP75,wP76,wP77,wP78,wP79,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x2x80 : Nat := (show Entry (turn 16777541 16725541 (miss2 wP80 wP79 0) ||| turn 16777541 16724891 (miss2 wP81 wP80 0) ||| turn 16777541 16724241 (miss2 wP82 wP81 0) ||| turn 16777541 16723591 (miss2 wP83 wP82 0) ||| turn 16777541 16722941 (miss2 wP84 wP83 0) ||| turn 16777541 16722291 (miss2 wP85 wP84 0) ||| turn 16777541 16721641 (miss2 wP86 wP85 0) ||| turn 16777541 16720991 (miss2 wP87 wP86 0)) from by
  dsimp [wP79,wP80,wP81,wP82,wP83,wP84,wP85,wP86,wP87,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x2x88 : Nat := (show Entry (turn 16777541 16720341 (miss2 wP88 wP87 0) ||| turn 16777541 16719691 (miss2 wP89 wP88 0) ||| turn 16777541 16719041 (miss2 wP90 wP89 0) ||| turn 16777541 16718391 (miss2 wP91 wP90 0) ||| turn 16777541 16717741 (miss2 wP92 wP91 0) ||| turn 16777541 16717091 (miss2 wP93 wP92 0) ||| turn 16777541 16716441 (miss2 wP94 wP93 0) ||| turn 16777541 16715791 (miss2 wP95 wP94 0)) from by
  dsimp [wP87,wP88,wP89,wP90,wP91,wP92,wP93,wP94,wP95,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x2x96 : Nat := (show Entry (turn 16777541 16715141 (miss2 wP96 wP95 0) ||| turn 16777541 16714491 (miss2 wP97 wP96 0) ||| turn 16777541 16713841 (miss2 wP98 wP97 0) ||| turn 16777541 16713191 (miss2 wP99 wP98 0) ||| turn 16777541 16712541 (miss2 wP100 wP99 0) ||| turn 16777541 16711891 (miss2 wP101 wP100 0) ||| turn 16777541 16711241 (miss2 wP102 wP101 0) ||| turn 16777541 16710591 (miss2 wP103 wP102 0)) from by
  dsimp [wP95,wP96,wP97,wP98,wP99,wP100,wP101,wP102,wP103,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x2x104 : Nat := (show Entry (turn 16777541 16709941 (miss2 wP104 wP103 0) ||| turn 16777541 16709291 (miss2 wP105 wP104 0) ||| turn 16777541 16708641 (miss2 wP106 wP105 0) ||| turn 16777541 16707991 (miss2 wP107 wP106 0) ||| turn 16777541 16707341 (miss2 wP108 wP107 0) ||| turn 16777541 16706691 (miss2 wP109 wP108 0) ||| turn 16777541 16706041 (miss2 wP110 wP109 0) ||| turn 16777541 16705391 (miss2 wP111 wP110 0)) from by
  dsimp [wP103,wP104,wP105,wP106,wP107,wP108,wP109,wP110,wP111,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x2x112 : Nat := (show Entry (turn 16777541 16704741 (miss2 wP112 wP111 0) ||| turn 16777541 16704091 (miss2 wP113 wP112 0) ||| turn 16777541 16703441 (miss2 wP114 wP113 0) ||| turn 16777541 16702791 (miss2 wP115 wP114 0) ||| turn 16777541 16702141 (miss2 wP116 wP115 0) ||| turn 16777541 16701491 (miss2 wP117 wP116 0) ||| turn 16777541 16700841 (miss2 wP118 wP117 0) ||| turn 16777541 16700191 (miss2 wP119 wP118 0)) from by
  dsimp [wP111,wP112,wP113,wP114,wP115,wP116,wP117,wP118,wP119,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece2x2x120 : Nat := (show Entry (turn 16777541 16699541 (miss2 wP120 wP119 0) ||| turn 16777541 16698891 (miss2 wP121 wP120 0) ||| turn 16777541 16698241 (miss2 wP122 wP121 0) ||| turn 16777541 16697591 (miss2 wP123 wP122 0) ||| turn 16777541 16696941 (miss2 wP124 wP123 0) ||| turn 16777541 16696291 (miss2 wP125 wP124 0) ||| turn 16777541 16695641 (miss2 wP126 wP125 0) ||| turn 16777541 16694991 (miss2 wP127 wP126 0)) from by
  dsimp [wP119,wP120,wP121,wP122,wP123,wP124,wP125,wP126,wP127,miss2,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def v2x2 : Nat := (show Entry (piece2x2x0 ||| piece2x2x8 ||| piece2x2x16 ||| piece2x2x24 ||| piece2x2x32 ||| piece2x2x40 ||| piece2x2x48 ||| piece2x2x56 ||| piece2x2x64 ||| piece2x2x72 ||| piece2x2x80 ||| piece2x2x88 ||| piece2x2x96 ||| piece2x2x104 ||| piece2x2x112 ||| piece2x2x120) from by
  dsimp [piece2x2x0,piece2x2x8,piece2x2x16,piece2x2x24,piece2x2x32,piece2x2x40,piece2x2x48,piece2x2x56,piece2x2x64,piece2x2x72,piece2x2x80,piece2x2x88,piece2x2x96,piece2x2x104,piece2x2x112,piece2x2x120,id,save]
  exact save _).val
def form2 : List Nat := [v2x0,v2x1,v2x2]
def miss4 (a b skip : Nat) := ((1 <<< 33554432)-1) ^^^
  (keep (a ||| (a <<< 64) ||| (a <<< 2097152) ||| (b >>> 33554368) ||| (b >>> 31457280)) ||| skip)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x0x0 : Nat := (show Entry (fold8 (miss4 wP0 0 ((1 <<< 4194304)-1)) ||| fold8 (miss4 wP1 wP0 0) ||| fold8 (miss4 wP2 wP1 0) ||| fold8 (miss4 wP3 wP2 0) ||| fold8 (miss4 wP4 wP3 0) ||| fold8 (miss4 wP5 wP4 0) ||| fold8 (miss4 wP6 wP5 0) ||| fold8 (miss4 wP7 wP6 0)) from by
  dsimp [wP0,wP1,wP2,wP3,wP4,wP5,wP6,wP7,miss4,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x0x8 : Nat := (show Entry (fold8 (miss4 wP8 wP7 0) ||| fold8 (miss4 wP9 wP8 0) ||| fold8 (miss4 wP10 wP9 0) ||| fold8 (miss4 wP11 wP10 0) ||| fold8 (miss4 wP12 wP11 0) ||| fold8 (miss4 wP13 wP12 0) ||| fold8 (miss4 wP14 wP13 0) ||| fold8 (miss4 wP15 wP14 0)) from by
  dsimp [wP7,wP8,wP9,wP10,wP11,wP12,wP13,wP14,wP15,miss4,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x0x16 : Nat := (show Entry (fold8 (miss4 wP16 wP15 0) ||| fold8 (miss4 wP17 wP16 0) ||| fold8 (miss4 wP18 wP17 0) ||| fold8 (miss4 wP19 wP18 0) ||| fold8 (miss4 wP20 wP19 0) ||| fold8 (miss4 wP21 wP20 0) ||| fold8 (miss4 wP22 wP21 0) ||| fold8 (miss4 wP23 wP22 0)) from by
  dsimp [wP15,wP16,wP17,wP18,wP19,wP20,wP21,wP22,wP23,miss4,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x0x24 : Nat := (show Entry (fold8 (miss4 wP24 wP23 0) ||| fold8 (miss4 wP25 wP24 0) ||| fold8 (miss4 wP26 wP25 0) ||| fold8 (miss4 wP27 wP26 0) ||| fold8 (miss4 wP28 wP27 0) ||| fold8 (miss4 wP29 wP28 0) ||| fold8 (miss4 wP30 wP29 0) ||| fold8 (miss4 wP31 wP30 0)) from by
  dsimp [wP23,wP24,wP25,wP26,wP27,wP28,wP29,wP30,wP31,miss4,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x0x32 : Nat := (show Entry (fold8 (miss4 wP32 wP31 0) ||| fold8 (miss4 wP33 wP32 0) ||| fold8 (miss4 wP34 wP33 0) ||| fold8 (miss4 wP35 wP34 0) ||| fold8 (miss4 wP36 wP35 0) ||| fold8 (miss4 wP37 wP36 0) ||| fold8 (miss4 wP38 wP37 0) ||| fold8 (miss4 wP39 wP38 0)) from by
  dsimp [wP31,wP32,wP33,wP34,wP35,wP36,wP37,wP38,wP39,miss4,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x0x40 : Nat := (show Entry (fold8 (miss4 wP40 wP39 0) ||| fold8 (miss4 wP41 wP40 0) ||| fold8 (miss4 wP42 wP41 0) ||| fold8 (miss4 wP43 wP42 0) ||| fold8 (miss4 wP44 wP43 0) ||| fold8 (miss4 wP45 wP44 0) ||| fold8 (miss4 wP46 wP45 0) ||| fold8 (miss4 wP47 wP46 0)) from by
  dsimp [wP39,wP40,wP41,wP42,wP43,wP44,wP45,wP46,wP47,miss4,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x0x48 : Nat := (show Entry (fold8 (miss4 wP48 wP47 0) ||| fold8 (miss4 wP49 wP48 0) ||| fold8 (miss4 wP50 wP49 0) ||| fold8 (miss4 wP51 wP50 0) ||| fold8 (miss4 wP52 wP51 0) ||| fold8 (miss4 wP53 wP52 0) ||| fold8 (miss4 wP54 wP53 0) ||| fold8 (miss4 wP55 wP54 0)) from by
  dsimp [wP47,wP48,wP49,wP50,wP51,wP52,wP53,wP54,wP55,miss4,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x0x56 : Nat := (show Entry (fold8 (miss4 wP56 wP55 0) ||| fold8 (miss4 wP57 wP56 0) ||| fold8 (miss4 wP58 wP57 0) ||| fold8 (miss4 wP59 wP58 0) ||| fold8 (miss4 wP60 wP59 0) ||| fold8 (miss4 wP61 wP60 0) ||| fold8 (miss4 wP62 wP61 0) ||| fold8 (miss4 wP63 wP62 0)) from by
  dsimp [wP55,wP56,wP57,wP58,wP59,wP60,wP61,wP62,wP63,miss4,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x0x64 : Nat := (show Entry (fold8 (miss4 wP64 wP63 0) ||| fold8 (miss4 wP65 wP64 0) ||| fold8 (miss4 wP66 wP65 0) ||| fold8 (miss4 wP67 wP66 0) ||| fold8 (miss4 wP68 wP67 0) ||| fold8 (miss4 wP69 wP68 0) ||| fold8 (miss4 wP70 wP69 0) ||| fold8 (miss4 wP71 wP70 0)) from by
  dsimp [wP63,wP64,wP65,wP66,wP67,wP68,wP69,wP70,wP71,miss4,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x0x72 : Nat := (show Entry (fold8 (miss4 wP72 wP71 0) ||| fold8 (miss4 wP73 wP72 0) ||| fold8 (miss4 wP74 wP73 0) ||| fold8 (miss4 wP75 wP74 0) ||| fold8 (miss4 wP76 wP75 0) ||| fold8 (miss4 wP77 wP76 0) ||| fold8 (miss4 wP78 wP77 0) ||| fold8 (miss4 wP79 wP78 0)) from by
  dsimp [wP71,wP72,wP73,wP74,wP75,wP76,wP77,wP78,wP79,miss4,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x0x80 : Nat := (show Entry (fold8 (miss4 wP80 wP79 0) ||| fold8 (miss4 wP81 wP80 0) ||| fold8 (miss4 wP82 wP81 0) ||| fold8 (miss4 wP83 wP82 0) ||| fold8 (miss4 wP84 wP83 0) ||| fold8 (miss4 wP85 wP84 0) ||| fold8 (miss4 wP86 wP85 0) ||| fold8 (miss4 wP87 wP86 0)) from by
  dsimp [wP79,wP80,wP81,wP82,wP83,wP84,wP85,wP86,wP87,miss4,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x0x88 : Nat := (show Entry (fold8 (miss4 wP88 wP87 0) ||| fold8 (miss4 wP89 wP88 0) ||| fold8 (miss4 wP90 wP89 0) ||| fold8 (miss4 wP91 wP90 0) ||| fold8 (miss4 wP92 wP91 0) ||| fold8 (miss4 wP93 wP92 0) ||| fold8 (miss4 wP94 wP93 0) ||| fold8 (miss4 wP95 wP94 0)) from by
  dsimp [wP87,wP88,wP89,wP90,wP91,wP92,wP93,wP94,wP95,miss4,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x0x96 : Nat := (show Entry (fold8 (miss4 wP96 wP95 0) ||| fold8 (miss4 wP97 wP96 0) ||| fold8 (miss4 wP98 wP97 0) ||| fold8 (miss4 wP99 wP98 0) ||| fold8 (miss4 wP100 wP99 0) ||| fold8 (miss4 wP101 wP100 0) ||| fold8 (miss4 wP102 wP101 0) ||| fold8 (miss4 wP103 wP102 0)) from by
  dsimp [wP95,wP96,wP97,wP98,wP99,wP100,wP101,wP102,wP103,miss4,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x0x104 : Nat := (show Entry (fold8 (miss4 wP104 wP103 0) ||| fold8 (miss4 wP105 wP104 0) ||| fold8 (miss4 wP106 wP105 0) ||| fold8 (miss4 wP107 wP106 0) ||| fold8 (miss4 wP108 wP107 0) ||| fold8 (miss4 wP109 wP108 0) ||| fold8 (miss4 wP110 wP109 0) ||| fold8 (miss4 wP111 wP110 0)) from by
  dsimp [wP103,wP104,wP105,wP106,wP107,wP108,wP109,wP110,wP111,miss4,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x0x112 : Nat := (show Entry (fold8 (miss4 wP112 wP111 0) ||| fold8 (miss4 wP113 wP112 0) ||| fold8 (miss4 wP114 wP113 0) ||| fold8 (miss4 wP115 wP114 0) ||| fold8 (miss4 wP116 wP115 0) ||| fold8 (miss4 wP117 wP116 0) ||| fold8 (miss4 wP118 wP117 0) ||| fold8 (miss4 wP119 wP118 0)) from by
  dsimp [wP111,wP112,wP113,wP114,wP115,wP116,wP117,wP118,wP119,miss4,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x0x120 : Nat := (show Entry (fold8 (miss4 wP120 wP119 0) ||| fold8 (miss4 wP121 wP120 0) ||| fold8 (miss4 wP122 wP121 0) ||| fold8 (miss4 wP123 wP122 0) ||| fold8 (miss4 wP124 wP123 0) ||| fold8 (miss4 wP125 wP124 0) ||| fold8 (miss4 wP126 wP125 0) ||| fold8 (miss4 wP127 wP126 0)) from by
  dsimp [wP119,wP120,wP121,wP122,wP123,wP124,wP125,wP126,wP127,miss4,fold8,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def v4x0 : Nat := (show Entry (piece4x0x0 ||| piece4x0x8 ||| piece4x0x16 ||| piece4x0x24 ||| piece4x0x32 ||| piece4x0x40 ||| piece4x0x48 ||| piece4x0x56 ||| piece4x0x64 ||| piece4x0x72 ||| piece4x0x80 ||| piece4x0x88 ||| piece4x0x96 ||| piece4x0x104 ||| piece4x0x112 ||| piece4x0x120) from by
  dsimp [piece4x0x0,piece4x0x8,piece4x0x16,piece4x0x24,piece4x0x32,piece4x0x40,piece4x0x48,piece4x0x56,piece4x0x64,piece4x0x72,piece4x0x80,piece4x0x88,piece4x0x96,piece4x0x104,piece4x0x112,piece4x0x120,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x1x0 : Nat := (show Entry (turn 16777217 0 (miss4 wP0 0 ((1 <<< 4194304)-1)) ||| turn 16777217 16777215 (miss4 wP1 wP0 0) ||| turn 16777217 16777213 (miss4 wP2 wP1 0) ||| turn 16777217 16777211 (miss4 wP3 wP2 0) ||| turn 16777217 16777209 (miss4 wP4 wP3 0) ||| turn 16777217 16777207 (miss4 wP5 wP4 0) ||| turn 16777217 16777205 (miss4 wP6 wP5 0) ||| turn 16777217 16777203 (miss4 wP7 wP6 0)) from by
  dsimp [wP0,wP1,wP2,wP3,wP4,wP5,wP6,wP7,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x1x8 : Nat := (show Entry (turn 16777217 16777201 (miss4 wP8 wP7 0) ||| turn 16777217 16777199 (miss4 wP9 wP8 0) ||| turn 16777217 16777197 (miss4 wP10 wP9 0) ||| turn 16777217 16777195 (miss4 wP11 wP10 0) ||| turn 16777217 16777193 (miss4 wP12 wP11 0) ||| turn 16777217 16777191 (miss4 wP13 wP12 0) ||| turn 16777217 16777189 (miss4 wP14 wP13 0) ||| turn 16777217 16777187 (miss4 wP15 wP14 0)) from by
  dsimp [wP7,wP8,wP9,wP10,wP11,wP12,wP13,wP14,wP15,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x1x16 : Nat := (show Entry (turn 16777217 16777185 (miss4 wP16 wP15 0) ||| turn 16777217 16777183 (miss4 wP17 wP16 0) ||| turn 16777217 16777181 (miss4 wP18 wP17 0) ||| turn 16777217 16777179 (miss4 wP19 wP18 0) ||| turn 16777217 16777177 (miss4 wP20 wP19 0) ||| turn 16777217 16777175 (miss4 wP21 wP20 0) ||| turn 16777217 16777173 (miss4 wP22 wP21 0) ||| turn 16777217 16777171 (miss4 wP23 wP22 0)) from by
  dsimp [wP15,wP16,wP17,wP18,wP19,wP20,wP21,wP22,wP23,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x1x24 : Nat := (show Entry (turn 16777217 16777169 (miss4 wP24 wP23 0) ||| turn 16777217 16777167 (miss4 wP25 wP24 0) ||| turn 16777217 16777165 (miss4 wP26 wP25 0) ||| turn 16777217 16777163 (miss4 wP27 wP26 0) ||| turn 16777217 16777161 (miss4 wP28 wP27 0) ||| turn 16777217 16777159 (miss4 wP29 wP28 0) ||| turn 16777217 16777157 (miss4 wP30 wP29 0) ||| turn 16777217 16777155 (miss4 wP31 wP30 0)) from by
  dsimp [wP23,wP24,wP25,wP26,wP27,wP28,wP29,wP30,wP31,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x1x32 : Nat := (show Entry (turn 16777217 16777153 (miss4 wP32 wP31 0) ||| turn 16777217 16777151 (miss4 wP33 wP32 0) ||| turn 16777217 16777149 (miss4 wP34 wP33 0) ||| turn 16777217 16777147 (miss4 wP35 wP34 0) ||| turn 16777217 16777145 (miss4 wP36 wP35 0) ||| turn 16777217 16777143 (miss4 wP37 wP36 0) ||| turn 16777217 16777141 (miss4 wP38 wP37 0) ||| turn 16777217 16777139 (miss4 wP39 wP38 0)) from by
  dsimp [wP31,wP32,wP33,wP34,wP35,wP36,wP37,wP38,wP39,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x1x40 : Nat := (show Entry (turn 16777217 16777137 (miss4 wP40 wP39 0) ||| turn 16777217 16777135 (miss4 wP41 wP40 0) ||| turn 16777217 16777133 (miss4 wP42 wP41 0) ||| turn 16777217 16777131 (miss4 wP43 wP42 0) ||| turn 16777217 16777129 (miss4 wP44 wP43 0) ||| turn 16777217 16777127 (miss4 wP45 wP44 0) ||| turn 16777217 16777125 (miss4 wP46 wP45 0) ||| turn 16777217 16777123 (miss4 wP47 wP46 0)) from by
  dsimp [wP39,wP40,wP41,wP42,wP43,wP44,wP45,wP46,wP47,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x1x48 : Nat := (show Entry (turn 16777217 16777121 (miss4 wP48 wP47 0) ||| turn 16777217 16777119 (miss4 wP49 wP48 0) ||| turn 16777217 16777117 (miss4 wP50 wP49 0) ||| turn 16777217 16777115 (miss4 wP51 wP50 0) ||| turn 16777217 16777113 (miss4 wP52 wP51 0) ||| turn 16777217 16777111 (miss4 wP53 wP52 0) ||| turn 16777217 16777109 (miss4 wP54 wP53 0) ||| turn 16777217 16777107 (miss4 wP55 wP54 0)) from by
  dsimp [wP47,wP48,wP49,wP50,wP51,wP52,wP53,wP54,wP55,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x1x56 : Nat := (show Entry (turn 16777217 16777105 (miss4 wP56 wP55 0) ||| turn 16777217 16777103 (miss4 wP57 wP56 0) ||| turn 16777217 16777101 (miss4 wP58 wP57 0) ||| turn 16777217 16777099 (miss4 wP59 wP58 0) ||| turn 16777217 16777097 (miss4 wP60 wP59 0) ||| turn 16777217 16777095 (miss4 wP61 wP60 0) ||| turn 16777217 16777093 (miss4 wP62 wP61 0) ||| turn 16777217 16777091 (miss4 wP63 wP62 0)) from by
  dsimp [wP55,wP56,wP57,wP58,wP59,wP60,wP61,wP62,wP63,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x1x64 : Nat := (show Entry (turn 16777217 16777089 (miss4 wP64 wP63 0) ||| turn 16777217 16777087 (miss4 wP65 wP64 0) ||| turn 16777217 16777085 (miss4 wP66 wP65 0) ||| turn 16777217 16777083 (miss4 wP67 wP66 0) ||| turn 16777217 16777081 (miss4 wP68 wP67 0) ||| turn 16777217 16777079 (miss4 wP69 wP68 0) ||| turn 16777217 16777077 (miss4 wP70 wP69 0) ||| turn 16777217 16777075 (miss4 wP71 wP70 0)) from by
  dsimp [wP63,wP64,wP65,wP66,wP67,wP68,wP69,wP70,wP71,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x1x72 : Nat := (show Entry (turn 16777217 16777073 (miss4 wP72 wP71 0) ||| turn 16777217 16777071 (miss4 wP73 wP72 0) ||| turn 16777217 16777069 (miss4 wP74 wP73 0) ||| turn 16777217 16777067 (miss4 wP75 wP74 0) ||| turn 16777217 16777065 (miss4 wP76 wP75 0) ||| turn 16777217 16777063 (miss4 wP77 wP76 0) ||| turn 16777217 16777061 (miss4 wP78 wP77 0) ||| turn 16777217 16777059 (miss4 wP79 wP78 0)) from by
  dsimp [wP71,wP72,wP73,wP74,wP75,wP76,wP77,wP78,wP79,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x1x80 : Nat := (show Entry (turn 16777217 16777057 (miss4 wP80 wP79 0) ||| turn 16777217 16777055 (miss4 wP81 wP80 0) ||| turn 16777217 16777053 (miss4 wP82 wP81 0) ||| turn 16777217 16777051 (miss4 wP83 wP82 0) ||| turn 16777217 16777049 (miss4 wP84 wP83 0) ||| turn 16777217 16777047 (miss4 wP85 wP84 0) ||| turn 16777217 16777045 (miss4 wP86 wP85 0) ||| turn 16777217 16777043 (miss4 wP87 wP86 0)) from by
  dsimp [wP79,wP80,wP81,wP82,wP83,wP84,wP85,wP86,wP87,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x1x88 : Nat := (show Entry (turn 16777217 16777041 (miss4 wP88 wP87 0) ||| turn 16777217 16777039 (miss4 wP89 wP88 0) ||| turn 16777217 16777037 (miss4 wP90 wP89 0) ||| turn 16777217 16777035 (miss4 wP91 wP90 0) ||| turn 16777217 16777033 (miss4 wP92 wP91 0) ||| turn 16777217 16777031 (miss4 wP93 wP92 0) ||| turn 16777217 16777029 (miss4 wP94 wP93 0) ||| turn 16777217 16777027 (miss4 wP95 wP94 0)) from by
  dsimp [wP87,wP88,wP89,wP90,wP91,wP92,wP93,wP94,wP95,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x1x96 : Nat := (show Entry (turn 16777217 16777025 (miss4 wP96 wP95 0) ||| turn 16777217 16777023 (miss4 wP97 wP96 0) ||| turn 16777217 16777021 (miss4 wP98 wP97 0) ||| turn 16777217 16777019 (miss4 wP99 wP98 0) ||| turn 16777217 16777017 (miss4 wP100 wP99 0) ||| turn 16777217 16777015 (miss4 wP101 wP100 0) ||| turn 16777217 16777013 (miss4 wP102 wP101 0) ||| turn 16777217 16777011 (miss4 wP103 wP102 0)) from by
  dsimp [wP95,wP96,wP97,wP98,wP99,wP100,wP101,wP102,wP103,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x1x104 : Nat := (show Entry (turn 16777217 16777009 (miss4 wP104 wP103 0) ||| turn 16777217 16777007 (miss4 wP105 wP104 0) ||| turn 16777217 16777005 (miss4 wP106 wP105 0) ||| turn 16777217 16777003 (miss4 wP107 wP106 0) ||| turn 16777217 16777001 (miss4 wP108 wP107 0) ||| turn 16777217 16776999 (miss4 wP109 wP108 0) ||| turn 16777217 16776997 (miss4 wP110 wP109 0) ||| turn 16777217 16776995 (miss4 wP111 wP110 0)) from by
  dsimp [wP103,wP104,wP105,wP106,wP107,wP108,wP109,wP110,wP111,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x1x112 : Nat := (show Entry (turn 16777217 16776993 (miss4 wP112 wP111 0) ||| turn 16777217 16776991 (miss4 wP113 wP112 0) ||| turn 16777217 16776989 (miss4 wP114 wP113 0) ||| turn 16777217 16776987 (miss4 wP115 wP114 0) ||| turn 16777217 16776985 (miss4 wP116 wP115 0) ||| turn 16777217 16776983 (miss4 wP117 wP116 0) ||| turn 16777217 16776981 (miss4 wP118 wP117 0) ||| turn 16777217 16776979 (miss4 wP119 wP118 0)) from by
  dsimp [wP111,wP112,wP113,wP114,wP115,wP116,wP117,wP118,wP119,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x1x120 : Nat := (show Entry (turn 16777217 16776977 (miss4 wP120 wP119 0) ||| turn 16777217 16776975 (miss4 wP121 wP120 0) ||| turn 16777217 16776973 (miss4 wP122 wP121 0) ||| turn 16777217 16776971 (miss4 wP123 wP122 0) ||| turn 16777217 16776969 (miss4 wP124 wP123 0) ||| turn 16777217 16776967 (miss4 wP125 wP124 0) ||| turn 16777217 16776965 (miss4 wP126 wP125 0) ||| turn 16777217 16776963 (miss4 wP127 wP126 0)) from by
  dsimp [wP119,wP120,wP121,wP122,wP123,wP124,wP125,wP126,wP127,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def v4x1 : Nat := (show Entry (piece4x1x0 ||| piece4x1x8 ||| piece4x1x16 ||| piece4x1x24 ||| piece4x1x32 ||| piece4x1x40 ||| piece4x1x48 ||| piece4x1x56 ||| piece4x1x64 ||| piece4x1x72 ||| piece4x1x80 ||| piece4x1x88 ||| piece4x1x96 ||| piece4x1x104 ||| piece4x1x112 ||| piece4x1x120) from by
  dsimp [piece4x1x0,piece4x1x8,piece4x1x16,piece4x1x24,piece4x1x32,piece4x1x40,piece4x1x48,piece4x1x56,piece4x1x64,piece4x1x72,piece4x1x80,piece4x1x88,piece4x1x96,piece4x1x104,piece4x1x112,piece4x1x120,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x2x0 : Nat := (show Entry (turn 16777541 0 (miss4 wP0 0 ((1 <<< 4194304)-1)) ||| turn 16777541 16776891 (miss4 wP1 wP0 0) ||| turn 16777541 16776241 (miss4 wP2 wP1 0) ||| turn 16777541 16775591 (miss4 wP3 wP2 0) ||| turn 16777541 16774941 (miss4 wP4 wP3 0) ||| turn 16777541 16774291 (miss4 wP5 wP4 0) ||| turn 16777541 16773641 (miss4 wP6 wP5 0) ||| turn 16777541 16772991 (miss4 wP7 wP6 0)) from by
  dsimp [wP0,wP1,wP2,wP3,wP4,wP5,wP6,wP7,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x2x8 : Nat := (show Entry (turn 16777541 16772341 (miss4 wP8 wP7 0) ||| turn 16777541 16771691 (miss4 wP9 wP8 0) ||| turn 16777541 16771041 (miss4 wP10 wP9 0) ||| turn 16777541 16770391 (miss4 wP11 wP10 0) ||| turn 16777541 16769741 (miss4 wP12 wP11 0) ||| turn 16777541 16769091 (miss4 wP13 wP12 0) ||| turn 16777541 16768441 (miss4 wP14 wP13 0) ||| turn 16777541 16767791 (miss4 wP15 wP14 0)) from by
  dsimp [wP7,wP8,wP9,wP10,wP11,wP12,wP13,wP14,wP15,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x2x16 : Nat := (show Entry (turn 16777541 16767141 (miss4 wP16 wP15 0) ||| turn 16777541 16766491 (miss4 wP17 wP16 0) ||| turn 16777541 16765841 (miss4 wP18 wP17 0) ||| turn 16777541 16765191 (miss4 wP19 wP18 0) ||| turn 16777541 16764541 (miss4 wP20 wP19 0) ||| turn 16777541 16763891 (miss4 wP21 wP20 0) ||| turn 16777541 16763241 (miss4 wP22 wP21 0) ||| turn 16777541 16762591 (miss4 wP23 wP22 0)) from by
  dsimp [wP15,wP16,wP17,wP18,wP19,wP20,wP21,wP22,wP23,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x2x24 : Nat := (show Entry (turn 16777541 16761941 (miss4 wP24 wP23 0) ||| turn 16777541 16761291 (miss4 wP25 wP24 0) ||| turn 16777541 16760641 (miss4 wP26 wP25 0) ||| turn 16777541 16759991 (miss4 wP27 wP26 0) ||| turn 16777541 16759341 (miss4 wP28 wP27 0) ||| turn 16777541 16758691 (miss4 wP29 wP28 0) ||| turn 16777541 16758041 (miss4 wP30 wP29 0) ||| turn 16777541 16757391 (miss4 wP31 wP30 0)) from by
  dsimp [wP23,wP24,wP25,wP26,wP27,wP28,wP29,wP30,wP31,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x2x32 : Nat := (show Entry (turn 16777541 16756741 (miss4 wP32 wP31 0) ||| turn 16777541 16756091 (miss4 wP33 wP32 0) ||| turn 16777541 16755441 (miss4 wP34 wP33 0) ||| turn 16777541 16754791 (miss4 wP35 wP34 0) ||| turn 16777541 16754141 (miss4 wP36 wP35 0) ||| turn 16777541 16753491 (miss4 wP37 wP36 0) ||| turn 16777541 16752841 (miss4 wP38 wP37 0) ||| turn 16777541 16752191 (miss4 wP39 wP38 0)) from by
  dsimp [wP31,wP32,wP33,wP34,wP35,wP36,wP37,wP38,wP39,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x2x40 : Nat := (show Entry (turn 16777541 16751541 (miss4 wP40 wP39 0) ||| turn 16777541 16750891 (miss4 wP41 wP40 0) ||| turn 16777541 16750241 (miss4 wP42 wP41 0) ||| turn 16777541 16749591 (miss4 wP43 wP42 0) ||| turn 16777541 16748941 (miss4 wP44 wP43 0) ||| turn 16777541 16748291 (miss4 wP45 wP44 0) ||| turn 16777541 16747641 (miss4 wP46 wP45 0) ||| turn 16777541 16746991 (miss4 wP47 wP46 0)) from by
  dsimp [wP39,wP40,wP41,wP42,wP43,wP44,wP45,wP46,wP47,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x2x48 : Nat := (show Entry (turn 16777541 16746341 (miss4 wP48 wP47 0) ||| turn 16777541 16745691 (miss4 wP49 wP48 0) ||| turn 16777541 16745041 (miss4 wP50 wP49 0) ||| turn 16777541 16744391 (miss4 wP51 wP50 0) ||| turn 16777541 16743741 (miss4 wP52 wP51 0) ||| turn 16777541 16743091 (miss4 wP53 wP52 0) ||| turn 16777541 16742441 (miss4 wP54 wP53 0) ||| turn 16777541 16741791 (miss4 wP55 wP54 0)) from by
  dsimp [wP47,wP48,wP49,wP50,wP51,wP52,wP53,wP54,wP55,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x2x56 : Nat := (show Entry (turn 16777541 16741141 (miss4 wP56 wP55 0) ||| turn 16777541 16740491 (miss4 wP57 wP56 0) ||| turn 16777541 16739841 (miss4 wP58 wP57 0) ||| turn 16777541 16739191 (miss4 wP59 wP58 0) ||| turn 16777541 16738541 (miss4 wP60 wP59 0) ||| turn 16777541 16737891 (miss4 wP61 wP60 0) ||| turn 16777541 16737241 (miss4 wP62 wP61 0) ||| turn 16777541 16736591 (miss4 wP63 wP62 0)) from by
  dsimp [wP55,wP56,wP57,wP58,wP59,wP60,wP61,wP62,wP63,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x2x64 : Nat := (show Entry (turn 16777541 16735941 (miss4 wP64 wP63 0) ||| turn 16777541 16735291 (miss4 wP65 wP64 0) ||| turn 16777541 16734641 (miss4 wP66 wP65 0) ||| turn 16777541 16733991 (miss4 wP67 wP66 0) ||| turn 16777541 16733341 (miss4 wP68 wP67 0) ||| turn 16777541 16732691 (miss4 wP69 wP68 0) ||| turn 16777541 16732041 (miss4 wP70 wP69 0) ||| turn 16777541 16731391 (miss4 wP71 wP70 0)) from by
  dsimp [wP63,wP64,wP65,wP66,wP67,wP68,wP69,wP70,wP71,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x2x72 : Nat := (show Entry (turn 16777541 16730741 (miss4 wP72 wP71 0) ||| turn 16777541 16730091 (miss4 wP73 wP72 0) ||| turn 16777541 16729441 (miss4 wP74 wP73 0) ||| turn 16777541 16728791 (miss4 wP75 wP74 0) ||| turn 16777541 16728141 (miss4 wP76 wP75 0) ||| turn 16777541 16727491 (miss4 wP77 wP76 0) ||| turn 16777541 16726841 (miss4 wP78 wP77 0) ||| turn 16777541 16726191 (miss4 wP79 wP78 0)) from by
  dsimp [wP71,wP72,wP73,wP74,wP75,wP76,wP77,wP78,wP79,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x2x80 : Nat := (show Entry (turn 16777541 16725541 (miss4 wP80 wP79 0) ||| turn 16777541 16724891 (miss4 wP81 wP80 0) ||| turn 16777541 16724241 (miss4 wP82 wP81 0) ||| turn 16777541 16723591 (miss4 wP83 wP82 0) ||| turn 16777541 16722941 (miss4 wP84 wP83 0) ||| turn 16777541 16722291 (miss4 wP85 wP84 0) ||| turn 16777541 16721641 (miss4 wP86 wP85 0) ||| turn 16777541 16720991 (miss4 wP87 wP86 0)) from by
  dsimp [wP79,wP80,wP81,wP82,wP83,wP84,wP85,wP86,wP87,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x2x88 : Nat := (show Entry (turn 16777541 16720341 (miss4 wP88 wP87 0) ||| turn 16777541 16719691 (miss4 wP89 wP88 0) ||| turn 16777541 16719041 (miss4 wP90 wP89 0) ||| turn 16777541 16718391 (miss4 wP91 wP90 0) ||| turn 16777541 16717741 (miss4 wP92 wP91 0) ||| turn 16777541 16717091 (miss4 wP93 wP92 0) ||| turn 16777541 16716441 (miss4 wP94 wP93 0) ||| turn 16777541 16715791 (miss4 wP95 wP94 0)) from by
  dsimp [wP87,wP88,wP89,wP90,wP91,wP92,wP93,wP94,wP95,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x2x96 : Nat := (show Entry (turn 16777541 16715141 (miss4 wP96 wP95 0) ||| turn 16777541 16714491 (miss4 wP97 wP96 0) ||| turn 16777541 16713841 (miss4 wP98 wP97 0) ||| turn 16777541 16713191 (miss4 wP99 wP98 0) ||| turn 16777541 16712541 (miss4 wP100 wP99 0) ||| turn 16777541 16711891 (miss4 wP101 wP100 0) ||| turn 16777541 16711241 (miss4 wP102 wP101 0) ||| turn 16777541 16710591 (miss4 wP103 wP102 0)) from by
  dsimp [wP95,wP96,wP97,wP98,wP99,wP100,wP101,wP102,wP103,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x2x104 : Nat := (show Entry (turn 16777541 16709941 (miss4 wP104 wP103 0) ||| turn 16777541 16709291 (miss4 wP105 wP104 0) ||| turn 16777541 16708641 (miss4 wP106 wP105 0) ||| turn 16777541 16707991 (miss4 wP107 wP106 0) ||| turn 16777541 16707341 (miss4 wP108 wP107 0) ||| turn 16777541 16706691 (miss4 wP109 wP108 0) ||| turn 16777541 16706041 (miss4 wP110 wP109 0) ||| turn 16777541 16705391 (miss4 wP111 wP110 0)) from by
  dsimp [wP103,wP104,wP105,wP106,wP107,wP108,wP109,wP110,wP111,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x2x112 : Nat := (show Entry (turn 16777541 16704741 (miss4 wP112 wP111 0) ||| turn 16777541 16704091 (miss4 wP113 wP112 0) ||| turn 16777541 16703441 (miss4 wP114 wP113 0) ||| turn 16777541 16702791 (miss4 wP115 wP114 0) ||| turn 16777541 16702141 (miss4 wP116 wP115 0) ||| turn 16777541 16701491 (miss4 wP117 wP116 0) ||| turn 16777541 16700841 (miss4 wP118 wP117 0) ||| turn 16777541 16700191 (miss4 wP119 wP118 0)) from by
  dsimp [wP111,wP112,wP113,wP114,wP115,wP116,wP117,wP118,wP119,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def piece4x2x120 : Nat := (show Entry (turn 16777541 16699541 (miss4 wP120 wP119 0) ||| turn 16777541 16698891 (miss4 wP121 wP120 0) ||| turn 16777541 16698241 (miss4 wP122 wP121 0) ||| turn 16777541 16697591 (miss4 wP123 wP122 0) ||| turn 16777541 16696941 (miss4 wP124 wP123 0) ||| turn 16777541 16696291 (miss4 wP125 wP124 0) ||| turn 16777541 16695641 (miss4 wP126 wP125 0) ||| turn 16777541 16694991 (miss4 wP127 wP126 0)) from by
  dsimp [wP119,wP120,wP121,wP122,wP123,wP124,wP125,wP126,wP127,miss4,turn,keep,id,save]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def v4x2 : Nat := (show Entry (piece4x2x0 ||| piece4x2x8 ||| piece4x2x16 ||| piece4x2x24 ||| piece4x2x32 ||| piece4x2x40 ||| piece4x2x48 ||| piece4x2x56 ||| piece4x2x64 ||| piece4x2x72 ||| piece4x2x80 ||| piece4x2x88 ||| piece4x2x96 ||| piece4x2x104 ||| piece4x2x112 ||| piece4x2x120) from by
  dsimp [piece4x2x0,piece4x2x8,piece4x2x16,piece4x2x24,piece4x2x32,piece4x2x40,piece4x2x48,piece4x2x56,piece4x2x64,piece4x2x72,piece4x2x80,piece4x2x88,piece4x2x96,piece4x2x104,piece4x2x112,piece4x2x120,id,save]
  exact save _).val
def form4 : List Nat := [v4x0,v4x1,v4x2]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem ok0 : Rows rP (pairList m15 m14) form0 0 128 := by
  iterate 128
    refine stepRow ?_ ?_
    decide +kernel
  intro i a b
  omega
#print axioms ok0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem ok2 : Rows rP m14 form2 0 128 := by
  iterate 128
    refine stepRow ?_ ?_
    decide +kernel
  intro i a b
  omega
#print axioms ok2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem ok4 : Rows rP m15 form4 0 128 := by
  iterate 128
    refine stepRow ?_ ?_
    decide +kernel
  intro i a b
  omega
#print axioms ok4

/- Keep the original five families in order. For offsets 0 and 64 the mask allows every remainder. -/
def evenChoice : List Nat := [1, 16, 81, 256, 625, 1296, 2401, 4096, 6561, 10000, 14641, 20736, 28561, 38416, 50625, 65536, 83521, 104976, 130321, 160000, 194481, 234256, 279841, 331776, 390625, 456976, 531441, 614656, 707281, 810000, 923521, 1048576, 1185921, 1336336, 1500625, 1679616, 1874161, 2085136, 2313441, 2560000, 2825761, 3111696, 3418801, 3748096, 4100625, 4477456, 4879681, 5308416, 5764801, 6250000, 6765201, 7311616, 7890481, 8503056, 9150625, 9834496, 10556001, 11316496, 12117361, 12960000, 13845841, 14776336, 15752961, 16777216, 17850625, 18974736, 20151121, 21381376, 22667121, 24010000, 25411681, 26873856, 28398241, 29986576, 31640625, 33362176, 35153041, 37015056, 38950081, 40960000, 43046721, 45212176, 47458321, 49787136, 52200625, 54700816, 57289761, 59969536, 62742241, 65610000, 68574961, 71639296, 74805201, 78074896, 81450625, 84934656, 88529281, 92236816, 96059601, 100000000, 104060401, 108243216, 112550881, 116985856, 121550625, 126247696, 131079601, 136048896, 141158161, 146410000, 151807041, 157351936, 163047361, 168896016, 174900625, 181063936, 187388721, 193877776, 200533921, 207360000, 214358881, 221533456, 228886641, 236421376, 244140625, 252047376, 260144641, 268435456, 276922881, 285610000, 294499921, 303595776, 312900721, 322417936, 332150625, 342102016, 352275361, 362673936, 373301041, 384160000, 395254161, 406586896, 418161601, 429981696, 442050625, 454371856, 466948881, 479785216, 492884401, 506250000, 519885601, 533794816, 547981281, 562448656, 577200625, 592240896, 607573201, 623201296, 639128961, 655360000, 671898241, 688747536, 705911761, 723394816, 741200625, 759333136, 777796321, 796594176, 815730721, 835210000, 855036081, 875213056, 895745041, 916636176, 937890625, 959512576, 981506241, 1003875856, 1026625681, 1049760000, 1073283121, 1097199376, 1121513121, 1146228736, 1171350625, 1196883216, 1222830961, 1249198336, 1275989841, 1303210000, 1330863361, 1358954496, 1387488001, 1416468496, 1445900625, 1475789056, 1506138481, 1536953616, 1568239201, 1600000000, 1632240801, 1664966416, 1698181681, 1731891456, 1766100625, 1800814096, 1836036801, 1871773696, 1908029761, 1944810000, 1982119441, 2019963136, 2058346161, 2097273616, 2136750625, 2176782336, 2217373921, 2258530576, 2300257521, 2342560000, 2385443281, 2428912656, 2472973441, 2517630976, 2562890625, 2608757776, 2655237841, 2702336256, 2750058481, 2798410000, 2847396321, 2897022976, 2947295521, 2998219536, 3049800625, 3102044416, 3154956561, 3208542736, 3262808641, 3317760000, 3373402561, 3429742096, 3486784401, 3544535296, 3603000625, 3662186256, 3722098081, 3782742016, 3844124001, 3906250000, 3969126001, 4032758016, 4097152081, 4162314256, 4228250625]
def group0 := [m15,m14,m16,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,m0]
def group1 := [m15,m14,m16,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,evenChoice]
def group2 := [m17,m14,m16,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,m0]
def group3 := [m17,m14,m16,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,evenChoice]
def group4 := [m15,m17,m16,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,m0]
def fam : List Family := [⟨2048,group0,group0⟩,⟨0,group1,group1⟩,⟨2112,group2,group2⟩,⟨64,group3,group3⟩,⟨2176,group4,group4⟩]
def suppliedBits : List Strip := [(2048,form0),(0,periods.map mask),(2112,form2),(64,periods.map mask),(2176,form4)]

set_option maxHeartbeats 2000000 in
theorem supply624 : Supplied periods fam suppliedBits := by
  refine ⟨rfl,fromRows hP ?_ ok0,rfl,ignored group1,rfl,fromRows hP ?_ ok2,
    rfl,ignored group3,rfl,fromRows hP ?_ ok4,trivial⟩
  · intro n h
    exact viaOrder (by decide +kernel) ((convert _ _ _ _).mp h)
  · intro n h
    change Reach group2 n
    exact ⟨0,List.mem_cons_self,n,viaOrder (by decide +kernel) h,by omega⟩
  · intro n h
    change Reach group4 n
    obtain ⟨d,mem,y,r,e⟩ := h
    exact ⟨d,mem,y,⟨0,List.mem_cons_self,y,viaOrder (by decide +kernel) r,by omega⟩,e⟩
#print axioms supply624


/- Partition the 16384 possible initial cube roots into batches of 32 and verify each period choice. -/
theorem checkedNil (ps : List Nat) (cs : List Strip) (i : Nat) : Checked ps cs i 0 := by
  intro j l h; omega

theorem checkedStep (ps : List Nat) (cs : List Strip) (i n q k : Nat) (ws js : List Nat)
    (pos : 0<q) (hit : screened q k ps cs i ws js=true) (tail : Checked ps cs (i+1) n) :
    Checked ps cs i (n+1) := by
  intro j l h
  by_cases e : i=j
  · rw [← e]; exact ⟨q,k,pos,ws,js,hit⟩
  exact tail j (by omega) (by omega)

theorem checkedBoth (ps : List Nat) (cs : List Strip) (a m n : Nat)
    (l : Checked ps cs a m) (r : Checked ps cs (a+m) n) : Checked ps cs a (m+n) := by
  intro i lo hi
  by_cases lt : i<a+m
  · exact l _ lo lt
  exact r _ (by omega) (by omega)

abbrev Plan := Nat × Nat × List Nat

/-- The power 2731 inverts cubing on odd residues modulo 32768.
The verification below checks the cube equation independently. -/
def cubeChoice (z e : Nat) : Nat :=
  let a := (z^3+2048+32768-e)%32768
  let b := a^2 % 32768
  let c := (b^4 * b) % 32768
  let d := (c^4 * b) % 32768
  let f := (d^4 * b) % 32768
  let g := (f^4 * b) % 32768
  let h := (g^4 * a^3) % 32768
  3 + ((h+32765)%32768)

def test (ps : List Nat) (cs : List Strip) (i : Nat) (r : Plan) : Bool :=
  let ws := cs.map fun c => cubeChoice (3+2*i) c.1
  decide (0<r.1) && screened r.1 r.2.1 ps cs i ws r.2.2

def run (ps : List Nat) (cs : List Strip) (rules : List Plan) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | i, n+1, code =>
    test ps cs i (rules.getD (code%64) (0,0,[])) && run ps cs rules (i+1) n (code/64)

theorem checked (ps : List Nat) (cs : List Strip) (rules : List Plan)
    (i n code : Nat) (ok : run ps cs rules i n code = true) : Checked ps cs i n := by
  induction n generalizing i code with
  | zero => exact checkedNil ps cs i
  | succ n ih =>
    simp only [run,test,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact checkedStep ps cs i n _ _ _ _ ok.1.1 ok.1.2 (ih _ _ ok.2)

theorem extend (ps : List Nat) (cs : List Strip) (rules : List Plan)
    {i : Nat} (first : Checked ps cs 0 i) (n code : Nat)
    (ok : run ps cs rules i n code = true) : Checked ps cs 0 (i+n) :=
  checkedBoth ps cs 0 i n first (by rw [Nat.zero_add]; exact checked ps cs rules i n code ok)


def rules : List Plan := [(4194304,0,[0]),(16777217,0,[1]),(16777541,0,[2])]
def Done624 (n : Nat) := Checked periods suppliedBits 0 n
theorem base624 : Done624 0 := checkedNil _ _ _
theorem jump {i : Nat} (h : Done624 i) (n data : Nat)
    (ok : run periods suppliedBits rules i n data = true) : Done624 (i+n) :=
  extend _ _ _ h n data ok
theorem root32 : Done624 32 := jump base624 32 1427247692705959881058286043236471431221215232 (by decide +kernel)
theorem root64 : Done624 64 := jump root32 32 22649195671485739141200601038803145978806272 (by decide +kernel)
theorem root96 : Done624 96 := jump root64 32 5847433797016317632695797616834599592556669173760 (by decide +kernel)
theorem root128 : Done624 128 := jump root96 32 281474976710656 (by decide +kernel)
theorem root160 : Done624 160 := jump root128 32 1532495632209741191539779414880611228404723724165582912 (by decide +kernel)
theorem root192 : Done624 192 := jump root160 32 24319387245186224558909315616398949447074717515120704 (by decide +kernel)
theorem root224 : Done624 224 := jump root192 32 98079714615416886934934209737619787751617318218260021248 (by decide +kernel)
theorem root256 : Done624 256 := jump root224 32 91343852333202201654392603943333124602194821120 (by decide +kernel)
theorem root288 : Done624 288 := jump root256 32 22300745198530623141535718272648361505980416 (by decide +kernel)
theorem root320 : Done624 320 := jump root288 32 1 (by decide +kernel)
theorem root352 : Done624 352 := jump root320 32 374144419505160290787184303761864051042049379532800 (by decide +kernel)
theorem root384 : Done624 384 := jump root352 32 73804990693347688448 (by decide +kernel)
theorem root416 : Done624 416 := jump root384 32 324518553658426726783156054392832 (by decide +kernel)
theorem root448 : Done624 448 := jump root416 32 11692013098647223345629478661730264157247460343808 (by decide +kernel)
theorem root480 : Done624 480 := jump root448 32 98079714615416886934934209737639437518534524413484728320 (by decide +kernel)
theorem root512 : Done624 512 := jump root480 32 91366153078379963010871837763040337090018541632 (by decide +kernel)
theorem root544 : Done624 544 := jump root512 32 85070591730234615865843651859015794688 (by decide +kernel)
theorem root576 : Done624 576 := jump root544 32 281474976710656 (by decide +kernel)
theorem root608 : Done624 608 := jump root576 32 20769187434139310532140781872873472 (by decide +kernel)
theorem root640 : Done624 640 := jump root608 32 20769187434139384301098280155086848 (by decide +kernel)
theorem root672 : Done624 672 := jump root640 32 1427247692705959881058285970602416640989593600 (by decide +kernel)
theorem root704 : Done624 704 := jump root672 32 5444538639922449559446874323763253477376 (by decide +kernel)
theorem root736 : Done624 736 := jump root704 32 374145846404403853020024375461337902527055113752640 (by decide +kernel)
theorem root768 : Done624 768 := jump root736 32 5444517870735015415413993718908291383296 (by decide +kernel)
theorem root800 : Done624 800 := jump root768 32 20769188672084072165989527907991552 (by decide +kernel)
theorem root832 : Done624 832 := jump root800 32 18014398509481984 (by decide +kernel)
theorem root864 : Done624 864 := jump root832 32 1532495540865888858358347027150309183618739190903078912 (by decide +kernel)
theorem root896 : Done624 896 := jump root864 32 99612210156282781237810427499785814580666665507519205376 (by decide +kernel)
theorem root928 : Done624 928 := jump root896 32 98079714615416886934934209737619787751599308286516531200 (by decide +kernel)
theorem root960 : Done624 960 := jump root928 32 5846006554768129543550992686318411459350633644096 (by decide +kernel)
theorem root992 : Done624 992 := jump root960 32 20769187434139310514121985316880384 (by decide +kernel)
theorem root1024 : Done624 1024 := jump root992 32 1427253137223830616073701383443495519650844672 (by decide +kernel)
theorem root1056 : Done624 1056 := jump root1024 32 23945242826029513411849172299223580994042798784380928 (by decide +kernel)
theorem root1088 : Done624 1088 := jump root1056 32 302231472918055803158529 (by decide +kernel)
theorem root1120 : Done624 1120 := jump root1088 32 0 (by decide +kernel)
theorem root1152 : Done624 1152 := jump root1120 32 4398063288320 (by decide +kernel)
theorem root1184 : Done624 1184 := jump root1152 32 23945242826029513411854242901624495064570290203787264 (by decide +kernel)
theorem root1216 : Done624 1216 := jump root1184 32 20769266662604056233363236154507264 (by decide +kernel)
theorem root1248 : Done624 1248 := jump root1216 32 1449548437904490505437761727025538171297333248 (by decide +kernel)
theorem root1280 : Done624 1280 := jump root1248 32 68719738944 (by decide +kernel)
theorem root1312 : Done624 1312 := jump root1280 32 98079714615416886934934209737639130564713137886545838080 (by decide +kernel)
theorem root1344 : Done624 1344 := jump root1312 32 374145846404403853344542929119764629310211134328832 (by decide +kernel)
theorem root1376 : Done624 1376 := jump root1344 32 23945242826029513411849172299223580994042798784118784 (by decide +kernel)
theorem root1408 : Done624 1408 := jump root1376 32 79228162588069609761868349441 (by decide +kernel)
theorem root1440 : Done624 1440 := jump root1408 32 1152921504606846976 (by decide +kernel)
theorem root1472 : Done624 1472 := jump root1440 32 1532495540865894302876217762165724598765379535081832448 (by decide +kernel)
theorem root1504 : Done624 1504 := jump root1472 32 3064991081731783161234564869782136334780915021101662272 (by decide +kernel)
theorem root1536 : Done624 1536 := jump root1504 32 348534214318771221202361441661988590583808 (by decide +kernel)
theorem root1568 : Done624 1568 := jump root1536 32 374144441457456345590766458715809092163149882195968 (by decide +kernel)
theorem root1600 : Done624 1600 := jump root1568 32 1449548437904815101981642628713264247453253632 (by decide +kernel)
theorem root1632 : Done624 1632 := jump root1600 32 0 (by decide +kernel)
theorem root1664 : Done624 1664 := jump root1632 32 23945242826035043000311637549254860831413565017554944 (by decide +kernel)
theorem root1696 : Done624 1696 := jump root1664 32 1532495540865888858358347027150309183636753520693088256 (by decide +kernel)
theorem root1728 : Done624 1728 := jump root1696 32 5846006549323611672814739330865132078623730434048 (by decide +kernel)
theorem root1760 : Done624 1760 := jump root1728 32 98079714615416886934934209737619787751599303819767316480 (by decide +kernel)
theorem root1792 : Done624 1792 := jump root1760 32 1237940113072356569737330752 (by decide +kernel)
theorem root1824 : Done624 1824 := jump root1792 32 5846006549323611677885341731778049684610543259712 (by decide +kernel)
theorem root1856 : Done624 1856 := jump root1824 32 91343852334510660383515217917671495788776128512 (by decide +kernel)
theorem root1888 : Done624 1888 := jump root1856 32 79228162515417259098150797312 (by decide +kernel)
theorem root1920 : Done624 1920 := jump root1888 32 23945242826029513411849172299525812448946456077795328 (by decide +kernel)
theorem root1952 : Done624 1952 := jump root1920 32 0 (by decide +kernel)
theorem root1984 : Done624 1984 := jump root1952 32 23945242826029513411849172299223580994042798784118784 (by decide +kernel)
theorem root2016 : Done624 2016 := jump root1984 32 1532495540865888858358347027150309183618739122183602176 (by decide +kernel)
theorem root2048 : Done624 2048 := jump root2016 32 22300745198530623141535718290662760015462464 (by decide +kernel)
theorem root2080 : Done624 2080 := jump root2048 32 18014398509481984 (by decide +kernel)
theorem root2112 : Done624 2112 := jump root2080 32 4096 (by decide +kernel)
theorem root2144 : Done624 2144 := jump root2112 32 0 (by decide +kernel)
theorem root2176 : Done624 2176 := jump root2144 32 1152921504606846976 (by decide +kernel)
theorem root2208 : Done624 2208 := jump root2176 32 22300745198855141695194144999431517526556672 (by decide +kernel)
theorem root2240 : Done624 2240 := jump root2208 32 22649194342257664128122213870939967131222016 (by decide +kernel)
theorem root2272 : Done624 2272 := jump root2240 32 19342813113834066795298816 (by decide +kernel)
theorem root2304 : Done624 2304 := jump root2272 32 302231454903657293676544 (by decide +kernel)
theorem root2336 : Done624 2336 := jump root2304 32 22300745198530623141535718272648361522757632 (by decide +kernel)
theorem root2368 : Done624 2368 := jump root2336 32 85070591730234615865843651857942052864 (by decide +kernel)
theorem root2400 : Done624 2400 := jump root2368 32 98080088761263291338787229761995249089501830874864287744 (by decide +kernel)
theorem root2432 : Done624 2432 := jump root2400 32 22300746527758618926451591176455421786324992 (by decide +kernel)
theorem root2464 : Done624 2464 := jump root2432 32 98079714615417235384077936778606374247197318348445581312 (by decide +kernel)
theorem root2496 : Done624 2496 := jump root2464 32 1427247692705959881058285969449495136382746624 (by decide +kernel)
theorem root2528 : Done624 2528 := jump root2496 32 5846006549323611672814739637818953465150669062144 (by decide +kernel)
theorem root2560 : Done624 2560 := jump root2528 32 5444517870735015415415146640412915007488 (by decide +kernel)
theorem root2592 : Done624 2592 := jump root2560 32 99612210156282775793292556766008036974503423216833265664 (by decide +kernel)
theorem root2624 : Done624 2624 := jump root2592 32 196159429230833773869868419475239575503198607639501078528 (by decide +kernel)
theorem root2656 : Done624 2656 := jump root2624 32 374144441457456345590845686873600990299348757643264 (by decide +kernel)
theorem root2688 : Done624 2688 := jump root2656 32 1349997183219055183417929045597224960 (by decide +kernel)
theorem root2720 : Done624 2720 := jump root2688 32 1237940039285380274899124224 (by decide +kernel)
theorem root2752 : Done624 2752 := jump root2720 32 98079714615416886934934209737619787751599303819750539265 (by decide +kernel)
theorem root2784 : Done624 2784 := jump root2752 32 374144419156711147060143336518181566865985526300672 (by decide +kernel)
theorem root2816 : Done624 2816 := jump root2784 32 374144419156711147060143317175368453031918731001856 (by decide +kernel)
theorem root2848 : Done624 2848 := jump root2816 32 23945242826029513411849172299525812448946456111349760 (by decide +kernel)
theorem root2880 : Done624 2880 := jump root2848 32 285873023221760 (by decide +kernel)
theorem root2912 : Done624 2912 := jump root2880 32 0 (by decide +kernel)
theorem root2944 : Done624 2944 := jump root2912 32 1532495540865888858358347027150309183618739122183602176 (by decide +kernel)
theorem root2976 : Done624 2976 := jump root2944 32 79228464745719241250837626880 (by decide +kernel)
theorem root3008 : Done624 3008 := jump root2976 32 85070591730234615865843651857942056960 (by decide +kernel)
theorem root3040 : Done624 3040 := jump root3008 32 68719476736 (by decide +kernel)
theorem root3072 : Done624 3072 := jump root3040 32 0 (by decide +kernel)
theorem root3104 : Done624 3104 := jump root3072 32 98079720461423436258545882552359118690518358738318917632 (by decide +kernel)
theorem root3136 : Done624 3136 := jump root3104 32 374144419156711147060143317175368453031918731001856 (by decide +kernel)
theorem root3168 : Done624 3168 := jump root3136 32 98079714615439187680132740360780666282985786248051818496 (by decide +kernel)
theorem root3200 : Done624 3200 := jump root3168 32 1 (by decide +kernel)
theorem root3232 : Done624 3232 := jump root3200 32 98079714615439193124650611097014678923151051364447027200 (by decide +kernel)
theorem root3264 : Done624 3264 := jump root3232 32 23945242826029598503210089967978831138792936881258560 (by decide +kernel)
theorem root3296 : Done624 3296 := jump root3264 32 5846006549323611672814739330865132078623730171904 (by decide +kernel)
theorem root3328 : Done624 3328 := jump root3296 32 5444517870735015415413993718908291383296 (by decide +kernel)
theorem root3360 : Done624 3360 := jump root3328 32 374144419156711147060143317175368453031918731001856 (by decide +kernel)
theorem root3392 : Done624 3392 := jump root3360 32 85070591730253958752744462219592335360 (by decide +kernel)
theorem root3424 : Done624 3424 := jump root3392 32 324518553658426726783156020576256 (by decide +kernel)
theorem root3456 : Done624 3456 := jump root3424 32 85070591730234615866996573362565677121 (by decide +kernel)
theorem root3488 : Done624 3488 := jump root3456 32 0 (by decide +kernel)
theorem root3520 : Done624 3520 := jump root3488 32 73786976295912210432 (by decide +kernel)
theorem root3552 : Done624 3552 := jump root3520 32 262144 (by decide +kernel)
theorem root3584 : Done624 3584 := jump root3552 32 1532495540865888858358347027150309183618739122183602176 (by decide +kernel)
theorem root3616 : Done624 3616 := jump root3584 32 22300745198530624379777989012932293698781184 (by decide +kernel)
theorem root3648 : Done624 3648 := jump root3616 32 23945242826029513411849172299223580994042798801158144 (by decide +kernel)
theorem root3680 : Done624 3680 := jump root3648 32 324518553658500513759450858782785 (by decide +kernel)
theorem root3712 : Done624 3712 := jump root3680 32 5444517870736253360175645582121555197952 (by decide +kernel)
theorem root3744 : Done624 3744 := jump root3712 32 374235785309789527023154189013131511383407242248193 (by decide +kernel)
theorem root3776 : Done624 3776 := jump root3744 32 1427247692706284399611949119695968539678605312 (by decide +kernel)
theorem root3808 : Done624 3808 := jump root3776 32 85070591730234615865843651927735271424 (by decide +kernel)
theorem root3840 : Done624 3840 := jump root3808 32 4722366482869645213696 (by decide +kernel)
theorem root3872 : Done624 3872 := jump root3840 32 0 (by decide +kernel)
theorem root3904 : Done624 3904 := jump root3872 32 17039360 (by decide +kernel)
theorem root3936 : Done624 3936 := jump root3904 32 91343852333181756906283960471494471884516360193 (by decide +kernel)
theorem root3968 : Done624 3968 := jump root3936 32 1237940039285380274899124224 (by decide +kernel)
theorem root4000 : Done624 4000 := jump root3968 32 1329227997023158143644090992473145344 (by decide +kernel)
theorem root4032 : Done624 4032 := jump root4000 32 374144419156712476288139102091241356838979011346432 (by decide +kernel)
theorem root4064 : Done624 4064 := jump root4032 32 98079714615416886934934209737619787751599303819750539265 (by decide +kernel)
theorem root4096 : Done624 4096 := jump root4064 32 1237940039285380274899124224 (by decide +kernel)
theorem root4128 : Done624 4128 := jump root4096 32 1427601586367557657060287879041228573369438208 (by decide +kernel)
theorem root4160 : Done624 4160 := jump root4128 32 85070591731472858136583935790134853632 (by decide +kernel)
theorem root4192 : Done624 4192 := jump root4160 32 91366153078379963010871837763058351488511250432 (by decide +kernel)
theorem root4224 : Done624 4224 := jump root4192 32 22300745198535772972099145454591941862752256 (by decide +kernel)
theorem root4256 : Done624 4256 := jump root4224 32 23945242826034957929719907314638994987761707075502080 (by decide +kernel)
theorem root4288 : Done624 4288 := jump root4256 32 5070602400912917605986812821504 (by decide +kernel)
theorem root4320 : Done624 4320 := jump root4288 32 5846006549323611672814739330938919054918568378368 (by decide +kernel)
theorem root4352 : Done624 4352 := jump root4320 32 98103659858242916448346058909919011332593346618534658048 (by decide +kernel)
theorem root4384 : Done624 4384 := jump root4352 32 99612210156282775793292556764770097009005019236772347904 (by decide +kernel)
theorem root4416 : Done624 4416 := jump root4384 32 4096 (by decide +kernel)
theorem root4448 : Done624 4448 := jump root4416 32 5846006549323611672814739330865132078623746949120 (by decide +kernel)
theorem root4480 : Done624 4480 := jump root4448 32 1237940039285380274915901440 (by decide +kernel)
theorem root4512 : Done624 4512 := jump root4480 32 85070591730253963401323968794382565376 (by decide +kernel)
theorem root4544 : Done624 4544 := jump root4512 32 5444517870735015415413993718908291383297 (by decide +kernel)
theorem root4576 : Done624 4576 := jump root4544 32 1237940039285380274899124225 (by decide +kernel)
theorem root4608 : Done624 4608 := jump root4576 32 0 (by decide +kernel)
theorem root4640 : Done624 4640 := jump root4608 32 1532495540865888858358347027150309183619020597160316928 (by decide +kernel)
theorem root4672 : Done624 4672 := jump root4640 32 98079720461423436258546207070912777043458447074477998080 (by decide +kernel)
theorem root4704 : Done624 4704 := jump root4672 32 98079714615416887020004801467854403617461533026155495424 (by decide +kernel)
theorem root4736 : Done624 4736 := jump root4704 32 1152921504623624192 (by decide +kernel)
theorem root4768 : Done624 4768 := jump root4736 32 91343852333181432387730306767134171666860474368 (by decide +kernel)
theorem root4800 : Done624 4800 := jump root4768 32 98079714706760739268115642125350089796366992549320065024 (by decide +kernel)
theorem root4832 : Done624 4832 := jump root4800 32 4398046511104 (by decide +kernel)
theorem root4864 : Done624 4864 := jump root4832 32 68719476736 (by decide +kernel)
theorem root4896 : Done624 4896 := jump root4864 32 1329227995784915874057010039863902208 (by decide +kernel)
theorem root4928 : Done624 4928 := jump root4896 32 1329227995784915872903807128999821376 (by decide +kernel)
theorem root4960 : Done624 4960 := jump root4928 32 374144419156711147060143317175369623967890566807552 (by decide +kernel)
theorem root4992 : Done624 4992 := jump root4960 32 85070591730234615865843651857942052864 (by decide +kernel)
theorem root5024 : Done624 5024 := jump root4992 32 22300745198530623141535718272648361505980416 (by decide +kernel)
theorem root5056 : Done624 5056 := jump root5024 32 1237940039285380274899124288 (by decide +kernel)
theorem root5088 : Done624 5088 := jump root5056 32 5846006897772755399855725917360730088754378702848 (by decide +kernel)
theorem root5120 : Done624 5120 := jump root5088 32 1427247692705959881058285969449495136399523841 (by decide +kernel)
theorem root5152 : Done624 5152 := jump root5120 32 1532495540865888858358347027150313905985221992902557696 (by decide +kernel)
theorem root5184 : Done624 5184 := jump root5152 32 1329228075013078387168144653824294912 (by decide +kernel)
theorem root5216 : Done624 5216 := jump root5184 32 1329227995784915872921821527509303296 (by decide +kernel)
theorem root5248 : Done624 5248 := jump root5216 32 348449143727040986586495598010130648530944 (by decide +kernel)
theorem root5280 : Done624 5280 := jump root5248 32 98079714615416886934934209737619787751599303888470016000 (by decide +kernel)
theorem root5312 : Done624 5312 := jump root5280 32 22300745198530623141540514426107594708877312 (by decide +kernel)
theorem root5344 : Done624 5344 := jump root5312 32 5847433797102717452501045311087593370271879266304 (by decide +kernel)
theorem root5376 : Done624 5376 := jump root5344 32 98079714615416886934934209737619787751599303819750539264 (by decide +kernel)
theorem root5408 : Done624 5408 := jump root5376 32 5846006549323611672814739330938919059316614889472 (by decide +kernel)
theorem root5440 : Done624 5440 := jump root5408 32 79228162514264337593543950336 (by decide +kernel)
theorem root5472 : Done624 5472 := jump root5440 32 302231454903657293676544 (by decide +kernel)
theorem root5504 : Done624 5504 := jump root5472 32 5444538639922449554724507840893608263680 (by decide +kernel)
theorem root5536 : Done624 5536 := jump root5504 32 18014399583223808 (by decide +kernel)
theorem root5568 : Done624 5568 := jump root5536 32 1427247692706284399611944396176278292403322880 (by decide +kernel)
theorem root5600 : Done624 5600 := jump root5568 32 85070591730234615865843651857942056960 (by decide +kernel)
theorem root5632 : Done624 5632 := jump root5600 32 1532501386894738928518547648250230950441395153016979456 (by decide +kernel)
theorem root5664 : Done624 5664 := jump root5632 32 4398046511104 (by decide +kernel)
theorem root5696 : Done624 5696 := jump root5664 32 23945242826029513411849172299223654781019093622325248 (by decide +kernel)
theorem root5728 : Done624 5728 := jump root5696 32 374144419156796217976392105449734810447625578348545 (by decide +kernel)
theorem root5760 : Done624 5760 := jump root5728 32 4722366482869645213696 (by decide +kernel)
theorem root5792 : Done624 5792 := jump root5760 32 23945242826035043000311637568597673963262030322335744 (by decide +kernel)
theorem root5824 : Done624 5824 := jump root5792 32 374145846404403853025094977862250820137439973085312 (by decide +kernel)
theorem root5856 : Done624 5856 := jump root5824 32 1073741824 (by decide +kernel)
theorem root5888 : Done624 5888 := jump root5856 32 98079714615416886934934209737620089983054207477044215808 (by decide +kernel)
theorem root5920 : Done624 5920 := jump root5888 32 79247510049744654529984462912 (by decide +kernel)
theorem root5952 : Done624 5952 := jump root5920 32 1329552514338574299648604614810664960 (by decide +kernel)
theorem root5984 : Done624 5984 := jump root5952 32 5846006897857825991585960533227726662116927602688 (by decide +kernel)
theorem root6016 : Done624 6016 := jump root5984 32 91343852333181432387730302044767688728495783936 (by decide +kernel)
theorem root6048 : Done624 6048 := jump root6016 32 5937350401656793105202469632911052688856833064960 (by decide +kernel)
theorem root6080 : Done624 6080 := jump root6048 32 22300745198855142933134184284811792425680896 (by decide +kernel)
theorem root6112 : Done624 6112 := jump root6080 32 22300745198530623141535718272648362579722240 (by decide +kernel)
theorem root6144 : Done624 6144 := jump root6112 32 85070596800837016778761257844754874368 (by decide +kernel)
theorem root6176 : Done624 6176 := jump root6144 32 0 (by decide +kernel)
theorem root6208 : Done624 6208 := jump root6176 32 23945244253625655261536173572258634092861954197557248 (by decide +kernel)
theorem root6240 : Done624 6240 := jump root6208 32 4398046511104 (by decide +kernel)
theorem root6272 : Done624 6272 := jump root6240 32 5444517875805617816326911324895104204800 (by decide +kernel)
theorem root6304 : Done624 6304 := jump root6272 32 0 (by decide +kernel)
theorem root6336 : Done624 6336 := jump root6304 32 374144419156711147060143317175368453031918731264000 (by decide +kernel)
theorem root6368 : Done624 6368 := jump root6336 32 1532501386872438181970019841889640048768832144423256064 (by decide +kernel)
theorem root6400 : Done624 6400 := jump root6368 32 20769188672084072183999528370700288 (by decide +kernel)
theorem root6432 : Done624 6432 := jump root6400 32 22300745198530623141535718272929836482691072 (by decide +kernel)
theorem root6464 : Done624 6464 := jump root6432 32 22300745198530623141535718272648361505980417 (by decide +kernel)
theorem root6496 : Done624 6496 := jump root6464 32 302231454903657293676544 (by decide +kernel)
theorem root6528 : Done624 6528 := jump root6496 32 17043456 (by decide +kernel)
theorem root6560 : Done624 6560 := jump root6528 32 23945242848330258610379795440759299266691160290099200 (by decide +kernel)
theorem root6592 : Done624 6592 := jump root6560 32 1427247692705959881058588200904398794750164992 (by decide +kernel)
theorem root6624 : Done624 6624 := jump root6592 32 23945242826029513411849172299223580994042798784118784 (by decide +kernel)
theorem root6656 : Done624 6656 := jump root6624 32 374144419505161620015180088677736954849109659877377 (by decide +kernel)
theorem root6688 : Done624 6688 := jump root6656 32 324518553658500513763849979035648 (by decide +kernel)
theorem root6720 : Done624 6720 := jump root6688 32 1532869685285045569505407170467484552071771109634080768 (by decide +kernel)
theorem root6752 : Done624 6752 := jump root6720 32 73786976294838206464 (by decide +kernel)
theorem root6784 : Done624 6784 := jump root6752 32 1427247692705959881058285969449495136382746624 (by decide +kernel)
theorem root6816 : Done624 6816 := jump root6784 32 5444517870814243577928258056501835333632 (by decide +kernel)
theorem root6848 : Done624 6848 := jump root6816 32 1237940039303394673425383424 (by decide +kernel)
theorem root6880 : Done624 6880 := jump root6848 32 374145846404403853020024375461337902527055113748480 (by decide +kernel)
theorem root6912 : Done624 6912 := jump root6880 32 348449143732111588987408515616117461352448 (by decide +kernel)
theorem root6944 : Done624 6944 := jump root6912 32 4398046511105 (by decide +kernel)
theorem root6976 : Done624 6976 := jump root6944 32 374144419162155664930878332590782446750827022385152 (by decide +kernel)
theorem root7008 : Done624 7008 := jump root6976 32 348449143732111588987408515616118535094272 (by decide +kernel)
theorem root7040 : Done624 7040 := jump root7008 32 1532495540865888858358347027150309183618739122183602176 (by decide +kernel)
theorem root7072 : Done624 7072 := jump root7040 32 0 (by decide +kernel)
theorem root7104 : Done624 7104 := jump root7072 32 0 (by decide +kernel)
theorem root7136 : Done624 7136 := jump root7104 32 1532869685285399463167004946469486535450476374692724737 (by decide +kernel)
theorem root7168 : Done624 7168 := jump root7136 32 1427247692705959881058285969467509534909005888 (by decide +kernel)
theorem root7200 : Done624 7200 := jump root7168 32 1329228075013078387168144654898036736 (by decide +kernel)
theorem root7232 : Done624 7232 := jump root7200 32 99612210156282775793313325952204236245732164928324767744 (by decide +kernel)
theorem root7264 : Done624 7264 := jump root7232 32 0 (by decide +kernel)
theorem root7296 : Done624 7296 := jump root7264 32 23945242826029513411849172299223580994042798800896000 (by decide +kernel)
theorem root7328 : Done624 7328 := jump root7296 32 348449143727042224531257249873275192868864 (by decide +kernel)
theorem root7360 : Done624 7360 := jump root7328 32 98079714615416886934934534256173748409780990633064792064 (by decide +kernel)
theorem root7392 : Done624 7392 := jump root7360 32 73804990830786641920 (by decide +kernel)
theorem root7424 : Done624 7424 := jump root7392 32 79228162514264337593543954432 (by decide +kernel)
theorem root7456 : Done624 7456 := jump root7424 32 85070591731472555905129032132841177088 (by decide +kernel)
theorem root7488 : Done624 7488 := jump root7456 32 5846006549408682264544973946730975730481672224768 (by decide +kernel)
theorem root7520 : Done624 7520 := jump root7488 32 379990425706034758732958056506307372086838373122048 (by decide +kernel)
theorem root7552 : Done624 7552 := jump root7520 32 1237940039285384672945635328 (by decide +kernel)
theorem root7584 : Done624 7584 := jump root7552 32 1152921504606851072 (by decide +kernel)
theorem root7616 : Done624 7616 := jump root7584 32 23945242826034957929719907314638994987761707092279296 (by decide +kernel)
theorem root7648 : Done624 7648 := jump root7616 32 91343852333181432387730302118554665023350767616 (by decide +kernel)
theorem root7680 : Done624 7680 := jump root7648 32 5846006549323611672814739330865132078623730171904 (by decide +kernel)
theorem root7712 : Done624 7712 := jump root7680 32 1329227995784915872903807060297121792 (by decide +kernel)
theorem root7744 : Done624 7744 := jump root7712 32 91343852333181432387730306840921147892979204096 (by decide +kernel)
theorem root7776 : Done624 7776 := jump root7744 32 98079714615439187680133064879314981896598735337277095937 (by decide +kernel)
theorem root7808 : Done624 7808 := jump root7776 32 1532495540865888858358347027169651996732573188995678208 (by decide +kernel)
theorem root7840 : Done624 7840 := jump root7808 32 73786976294838206464 (by decide +kernel)
theorem root7872 : Done624 7872 := jump root7840 32 98079714615416886934934534256173446178326086975771115584 (by decide +kernel)
theorem root7904 : Done624 7904 := jump root7872 32 1532495542293136552393534903993511025972041318846697472 (by decide +kernel)
theorem root7936 : Done624 7936 := jump root7904 32 91344549231468886469703479758330191859438059520 (by decide +kernel)
theorem root7968 : Done624 7968 := jump root7936 32 374144419156796217651873551791234296683776673054720 (by decide +kernel)
theorem root8000 : Done624 8000 := jump root7968 32 4398046515200 (by decide +kernel)
theorem root8032 : Done624 8032 := jump root8000 32 0 (by decide +kernel)
theorem root8064 : Done624 8064 := jump root8032 32 0 (by decide +kernel)
theorem root8096 : Done624 8096 := jump root8064 32 0 (by decide +kernel)
theorem root8128 : Done624 8128 := jump root8096 32 374144419156711147060143317175368453031918731001856 (by decide +kernel)
theorem root8160 : Done624 8160 := jump root8128 32 0 (by decide +kernel)
theorem root8192 : Done624 8192 := jump root8160 32 1237940039285380274899124224 (by decide +kernel)
theorem root8224 : Done624 8224 := jump root8192 32 5846006549323611672814739633096586982281023848448 (by decide +kernel)
theorem root8256 : Done624 8256 := jump root8224 32 5444517870735015415487798709601639071744 (by decide +kernel)
theorem root8288 : Done624 8288 := jump root8256 32 86399819726019531738747458918222397440 (by decide +kernel)
theorem root8320 : Done624 8320 := jump root8288 32 748288860614167492650909775886455178712198967984192 (by decide +kernel)
theorem root8352 : Done624 8352 := jump root8320 32 348449144051638768407436589130880213057536 (by decide +kernel)
theorem root8384 : Done624 8384 := jump root8352 32 1532495540865888858358347028388249222922138193638719488 (by decide +kernel)
theorem root8416 : Done624 8416 := jump root8384 32 5070602400912917605986812821504 (by decide +kernel)
theorem root8448 : Done624 8448 := jump root8416 32 1532501386872438181970019841889640122537794040751984640 (by decide +kernel)
theorem root8480 : Done624 8480 := jump root8448 32 348449143727040986591217964493000293744640 (by decide +kernel)
theorem root8512 : Done624 8512 := jump root8480 32 1532495540865888858358347027150309257405715485741285376 (by decide +kernel)
theorem root8544 : Done624 8544 := jump root8512 32 1237940039303394673408606208 (by decide +kernel)
theorem root8576 : Done624 8576 := jump root8544 32 1257287574765697211339898880 (by decide +kernel)
theorem root8608 : Done624 8608 := jump root8576 32 23945242826029513411849172299223580994042798800896001 (by decide +kernel)
theorem root8640 : Done624 8640 := jump root8608 32 22300745198530623141535718272648361505984512 (by decide +kernel)
theorem root8672 : Done624 8672 := jump root8640 32 98079714616844134627640169618678073721048798956133285888 (by decide +kernel)
theorem root8704 : Done624 8704 := jump root8672 32 302231454908055340187648 (by decide +kernel)
theorem root8736 : Done624 8736 := jump root8704 32 324518553658426726783156020576256 (by decide +kernel)
theorem root8768 : Done624 8768 := jump root8736 32 5070602400912917605986812821568 (by decide +kernel)
theorem root8800 : Done624 8800 := jump root8768 32 0 (by decide +kernel)
theorem root8832 : Done624 8832 := jump root8800 32 0 (by decide +kernel)
theorem root8864 : Done624 8864 := jump root8832 32 91343852334510660383515217917671495788776128512 (by decide +kernel)
theorem root8896 : Done624 8896 := jump root8864 32 64 (by decide +kernel)
theorem root8928 : Done624 8928 := jump root8896 32 1329233066387316785821413047093166080 (by decide +kernel)
theorem root8960 : Done624 8960 := jump root8928 32 374144419156711147060143317175368453313393724493824 (by decide +kernel)
theorem root8992 : Done624 8992 := jump root8960 32 374144419156711147060143317175368453031918731264000 (by decide +kernel)
theorem root9024 : Done624 9024 := jump root8992 32 98079720461423436258545882552359118616749396841990193152 (by decide +kernel)
theorem root9056 : Done624 9056 := jump root9024 32 5070602400912935620385322303488 (by decide +kernel)
theorem root9088 : Done624 9088 := jump root9056 32 5070621743726031440053608120320 (by decide +kernel)
theorem root9120 : Done624 9120 := jump root9088 32 20769188672079349799502260216008704 (by decide +kernel)
theorem root9152 : Done624 9152 := jump root9120 32 281474976710656 (by decide +kernel)
theorem root9184 : Done624 9184 := jump root9152 32 1532495540865888858358352100228590175107105658794672128 (by decide +kernel)
theorem root9216 : Done624 9216 := jump root9184 32 79228162514264337593543950400 (by decide +kernel)
theorem root9248 : Done624 9248 := jump root9216 32 22300745198535694981876670475634623217926144 (by decide +kernel)
theorem root9280 : Done624 9280 := jump root9248 32 374144419156711147060143317175368453036316777512960 (by decide +kernel)
theorem root9312 : Done624 9312 := jump root9280 32 23945242826029513411849172299223581012057197293600768 (by decide +kernel)
theorem root9344 : Done624 9344 := jump root9312 32 1532495540865888858358347028388249222904119397082726400 (by decide +kernel)
theorem root9376 : Done624 9376 := jump root9344 32 1152921504606846976 (by decide +kernel)
theorem root9408 : Done624 9408 := jump root9376 32 98079714706760739353186238926187106575128250461720674304 (by decide +kernel)
theorem root9440 : Done624 9440 := jump root9408 32 85070591730234615865843651857942052864 (by decide +kernel)
theorem root9472 : Done624 9472 := jump root9440 32 281474976710656 (by decide +kernel)
theorem root9504 : Done624 9504 := jump root9472 32 23945242826029513411849172299223580994042798784118784 (by decide +kernel)
theorem root9536 : Done624 9536 := jump root9504 32 73786976294838206528 (by decide +kernel)
theorem root9568 : Done624 9568 := jump root9536 32 5070602703144372509644123275264 (by decide +kernel)
theorem root9600 : Done624 9600 := jump root9568 32 91343852418252024117964917910611340587511844864 (by decide +kernel)
theorem root9632 : Done624 9632 := jump root9600 32 324597781820942144042254171373568 (by decide +kernel)
theorem root9664 : Done624 9664 := jump root9632 32 281474976710656 (by decide +kernel)
theorem root9696 : Done624 9696 := jump root9664 32 23945242826029513411849173537163620279423142402719744 (by decide +kernel)
theorem root9728 : Done624 9728 := jump root9696 32 5846006549323611672814739330865132360098706882560 (by decide +kernel)
theorem root9760 : Done624 9760 := jump root9728 32 0 (by decide +kernel)
theorem root9792 : Done624 9792 := jump root9760 32 20769187434139310514121985316880384 (by decide +kernel)
theorem root9824 : Done624 9824 := jump root9792 32 5445867867919472410636697028228787736640 (by decide +kernel)
theorem root9856 : Done624 9856 := jump root9824 32 0 (by decide +kernel)
theorem root9888 : Done624 9888 := jump root9856 32 98079714615416886934934209737619787751599303819750539264 (by decide +kernel)
theorem root9920 : Done624 9920 := jump root9888 32 5070602400912917605986829598784 (by decide +kernel)
theorem root9952 : Done624 9952 := jump root9920 32 1532495540865888858358347106378471699035998220334399488 (by decide +kernel)
theorem root9984 : Done624 9984 := jump root9952 32 98079714615416886934934209816847950339650617776852172800 (by decide +kernel)
theorem root10016 : Done624 10016 := jump root9984 32 1532495540865888859687580093537625969458166567786250240 (by decide +kernel)
theorem root10048 : Done624 10048 := jump root10016 32 1152921504606846976 (by decide +kernel)
theorem root10080 : Done624 10080 := jump root10048 32 98079714706760739268115642125350089796366992548246323200 (by decide +kernel)
theorem root10112 : Done624 10112 := jump root10080 32 5846006549408682264544973946730975730481672486912 (by decide +kernel)
theorem root10144 : Done624 10144 := jump root10112 32 5846028850068810203437880866583404726985236152320 (by decide +kernel)
theorem root10176 : Done624 10176 := jump root10144 32 348449143727040986888727052918185988722688 (by decide +kernel)
theorem root10208 : Done624 10208 := jump root10176 32 329589175402152758223209628696576 (by decide +kernel)
theorem root10240 : Done624 10240 := jump root10208 32 0 (by decide +kernel)
theorem root10272 : Done624 10272 := jump root10240 32 23945242826029513411849172299223580994042798784118784 (by decide +kernel)
theorem root10304 : Done624 10304 := jump root10272 32 1532495540865888858358347028388249222904119397082726400 (by decide +kernel)
theorem root10336 : Done624 10336 := jump root10304 32 1427247692705959881058285969449495136382746688 (by decide +kernel)
theorem root10368 : Done624 10368 := jump root10336 32 0 (by decide +kernel)
theorem root10400 : Done624 10400 := jump root10368 32 98079714615416886934934209737639130564713142284592349184 (by decide +kernel)
theorem root10432 : Done624 10432 := jump root10400 32 0 (by decide +kernel)
theorem root10464 : Done624 10464 := jump root10432 32 562949953421312 (by decide +kernel)
theorem root10496 : Done624 10496 := jump root10464 32 22300745198530624379475757558028636405104640 (by decide +kernel)
theorem root10528 : Done624 10528 := jump root10496 32 64 (by decide +kernel)
theorem root10560 : Done624 10560 := jump root10528 32 5846006549324940900810524251460402650028632440832 (by decide +kernel)
theorem root10592 : Done624 10592 := jump root10560 32 20769187434139310532136453619580928 (by decide +kernel)
theorem root10624 : Done624 10624 := jump root10592 32 1427247777776551611292901835293146994341576704 (by decide +kernel)
theorem root10656 : Done624 10656 := jump root10624 32 348449143727040986586496768946102484336640 (by decide +kernel)
theorem root10688 : Done624 10688 := jump root10656 32 98079714615416886934934534256173446178326086975771115520 (by decide +kernel)
theorem root10720 : Done624 10720 := jump root10688 32 23945242826029513411849172299228303360530066475843584 (by decide +kernel)
theorem root10752 : Done624 10752 := jump root10720 32 262144 (by decide +kernel)
theorem root10784 : Done624 10784 := jump root10752 32 0 (by decide +kernel)
theorem root10816 : Done624 10816 := jump root10784 32 18014398509481985 (by decide +kernel)
theorem root10848 : Done624 10848 := jump root10816 32 1329227995784915872903807060280344576 (by decide +kernel)
theorem root10880 : Done624 10880 := jump root10848 32 98080088759836043646081274951539364106756918020132569088 (by decide +kernel)
theorem root10912 : Done624 10912 := jump root10880 32 18014399583223808 (by decide +kernel)
theorem root10944 : Done624 10944 := jump root10912 32 1532495540866237307502074068136895679216749252832133120 (by decide +kernel)
theorem root10976 : Done624 10976 := jump root10944 32 73786976294838206466 (by decide +kernel)
theorem root11008 : Done624 11008 := jump root10976 32 18014399583223808 (by decide +kernel)
theorem root11040 : Done624 11040 := jump root11008 32 1329227995784915872903807060280344576 (by decide +kernel)
theorem root11072 : Done624 11072 := jump root11040 32 73786976363557683200 (by decide +kernel)
theorem root11104 : Done624 11104 := jump root11072 32 348449143727040986586495598010130648531008 (by decide +kernel)
theorem root11136 : Done624 11136 := jump root11104 32 302231454903657293676544 (by decide +kernel)
theorem root11168 : Done624 11168 := jump root11136 32 23945242826029513411849251527386096411306294981427200 (by decide +kernel)
theorem root11200 : Done624 11200 := jump root11168 32 23945242826029513411849172299223580994042798784118784 (by decide +kernel)
theorem root11232 : Done624 11232 := jump root11200 32 1237944761651863144544337920 (by decide +kernel)
theorem root11264 : Done624 11264 := jump root11232 32 1532495540865888858358347027150611415073642779477278720 (by decide +kernel)
theorem root11296 : Done624 11296 := jump root11264 32 1329227995784915946690783355118551040 (by decide +kernel)
theorem root11328 : Done624 11328 := jump root11296 32 1427247692705959881058285969449495136382746624 (by decide +kernel)
theorem root11360 : Done624 11360 := jump root11328 32 23945242826029513411849172299223580994042868577337408 (by decide +kernel)
theorem root11392 : Done624 11392 := jump root11360 32 1427247692705959881058588200922413192185905152 (by decide +kernel)
theorem root11424 : Done624 11424 := jump root11392 32 98079714615416892379452080472635203166745944232648769536 (by decide +kernel)
theorem root11456 : Done624 11456 := jump root11424 32 5846006549323611672815977270905570380403236143105 (by decide +kernel)
theorem root11488 : Done624 11488 := jump root11456 32 85070591730234615865843933332918763520 (by decide +kernel)
theorem root11520 : Done624 11520 := jump root11488 32 5070621743726031440053608120384 (by decide +kernel)
theorem root11552 : Done624 11552 := jump root11520 32 5529588462465250031279855385165816659968 (by decide +kernel)
theorem root11584 : Done624 11584 := jump root11552 32 17043456 (by decide +kernel)
theorem root11616 : Done624 11616 := jump root11584 32 748288838313422294120287872290776191444112361132096 (by decide +kernel)
theorem root11648 : Done624 11648 := jump root11616 32 91343852333181432387730604276222592385789460480 (by decide +kernel)
theorem root11680 : Done624 11680 := jump root11648 32 20769187434139310514121985316880384 (by decide +kernel)
theorem root11712 : Done624 11712 := jump root11680 32 18014398509481984 (by decide +kernel)
theorem root11744 : Done624 11744 := jump root11712 32 348449143727041005929308712125672420540416 (by decide +kernel)
theorem root11776 : Done624 11776 := jump root11744 32 5846006549323611997333292989291858861779750748160 (by decide +kernel)
theorem root11808 : Done624 11808 := jump root11776 32 1152921573326585857 (by decide +kernel)
theorem root11840 : Done624 11840 := jump root11808 32 24319387245191669076780050631819085807280893498228737 (by decide +kernel)
theorem root11872 : Done624 11872 := jump root11840 32 16777280 (by decide +kernel)
theorem root11904 : Done624 11904 := jump root11872 32 91343852333181432387730302044785703127005265920 (by decide +kernel)
theorem root11936 : Done624 11936 := jump root11904 32 0 (by decide +kernel)
theorem root11968 : Done624 11968 := jump root11936 32 0 (by decide +kernel)
theorem root12000 : Done624 12000 := jump root11968 32 92771100025887392268788588014217183864895307776 (by decide +kernel)
theorem root12032 : Done624 12032 := jump root12000 32 5846006549323611672814739330865132078623730171904 (by decide +kernel)
theorem root12064 : Done624 12064 := jump root12032 32 91343852333181432387730302118554665092070244416 (by decide +kernel)
theorem root12096 : Done624 12096 := jump root12064 32 1427247777776551611292901836446068498931646464 (by decide +kernel)
theorem root12128 : Done624 12128 := jump root12096 32 0 (by decide +kernel)
theorem root12160 : Done624 12160 := jump root12128 32 19342813131848465305042944 (by decide +kernel)
theorem root12192 : Done624 12192 := jump root12160 32 68719476800 (by decide +kernel)
theorem root12224 : Done624 12224 := jump root12192 32 5847433797016317632695797616908368550054951129152 (by decide +kernel)
theorem root12256 : Done624 12256 := jump root12224 32 1449548522975082234453780366679629422626078720 (by decide +kernel)
theorem root12288 : Done624 12288 := jump root12256 32 98079714616844134712711085867485690900520044331729682432 (by decide +kernel)
theorem root12320 : Done624 12320 := jump root12288 32 5846006554768129543628982908793390135125565505536 (by decide +kernel)
theorem root12352 : Done624 12352 := jump root12320 32 1532495540865888858358671545703967610345522278204178432 (by decide +kernel)
theorem root12384 : Done624 12384 := jump root12352 32 20769187434139310514121985316880384 (by decide +kernel)
theorem root12416 : Done624 12416 := jump root12384 32 324518553658426726783156020576256 (by decide +kernel)
theorem root12448 : Done624 12448 := jump root12416 32 19645044568737724088975360 (by decide +kernel)
theorem root12480 : Done624 12480 := jump root12448 32 1532495540865888858358347027150309183618739190903078912 (by decide +kernel)
theorem root12512 : Done624 12512 := jump root12480 32 98079714615416892379452080472635203165593022728041922560 (by decide +kernel)
theorem root12544 : Done624 12544 := jump root12512 32 5846006549408682264546211886770261110756571348992 (by decide +kernel)
theorem root12576 : Done624 12576 := jump root12544 32 1329227995785218104358992192550993920 (by decide +kernel)
theorem root12608 : Done624 12608 := jump root12576 32 1152921504606846976 (by decide +kernel)
theorem root12640 : Done624 12640 := jump root12608 32 5846006549323632442002173470175664215007556534272 (by decide +kernel)
theorem root12672 : Done624 12672 := jump root12640 32 91343852333181432387730302044767688728495788032 (by decide +kernel)
theorem root12704 : Done624 12704 := jump root12672 32 1532495632209741191540103933434269655113211006699962368 (by decide +kernel)
theorem root12736 : Done624 12736 := jump root12704 32 85070591730234615865843933332918763520 (by decide +kernel)
theorem root12768 : Done624 12768 := jump root12736 32 5846006549324940900889752409252300227675600977920 (by decide +kernel)
theorem root12800 : Done624 12800 := jump root12768 32 1532495540865888858358347106378471697883076715727552512 (by decide +kernel)
theorem root12832 : Done624 12832 := jump root12800 32 79228162514264337593543950336 (by decide +kernel)
theorem root12864 : Done624 12864 := jump root12832 32 0 (by decide +kernel)
theorem root12896 : Done624 12896 := jump root12864 32 22300745198530623141535719425574264159342592 (by decide +kernel)
theorem root12928 : Done624 12928 := jump root12896 32 91343852333181432387730302044767688729569525824 (by decide +kernel)
theorem root12960 : Done624 12960 := jump root12928 32 4722366482869645213696 (by decide +kernel)
theorem root12992 : Done624 12992 := jump root12960 32 4398046511104 (by decide +kernel)
theorem root13024 : Done624 13024 := jump root12992 32 85070596800837016778761257844771913728 (by decide +kernel)
theorem root13056 : Done624 13056 := jump root13024 32 374144419156711147060143317175368453031918731264000 (by decide +kernel)
theorem root13088 : Done624 13088 := jump root13056 32 374144419156711147060143317175368453031918731001856 (by decide +kernel)
theorem root13120 : Done624 13120 := jump root13088 32 23945242826029513411849173537163620279423142419496960 (by decide +kernel)
theorem root13152 : Done624 13152 := jump root13120 32 98079714615416887020004801467854705848897859334986268672 (by decide +kernel)
theorem root13184 : Done624 13184 := jump root13152 32 0 (by decide +kernel)
theorem root13216 : Done624 13216 := jump root13184 32 4398046511104 (by decide +kernel)
theorem root13248 : Done624 13248 := jump root13216 32 98079714615416886934934209737619787751599303819750539264 (by decide +kernel)
theorem root13280 : Done624 13280 := jump root13248 32 1532869685285045569505407170486827365185605107709906944 (by decide +kernel)
theorem root13312 : Done624 13312 := jump root13280 32 1532495540865888858358347027150309257405715417021808640 (by decide +kernel)
theorem root13344 : Done624 13344 := jump root13312 32 2854495385411919762116571938898990272765493248 (by decide +kernel)
theorem root13376 : Done624 13376 := jump root13344 32 20769187434139310514122054036357120 (by decide +kernel)
theorem root13408 : Done624 13408 := jump root13376 32 22300745198530623141535792077639054870446080 (by decide +kernel)
theorem root13440 : Done624 13440 := jump root13408 32 5070602400912935620454058557440 (by decide +kernel)
theorem root13472 : Done624 13472 := jump root13440 32 1152921505680588864 (by decide +kernel)
theorem root13504 : Done624 13504 := jump root13472 32 23945242826029513411849172299223580994042798784118784 (by decide +kernel)
theorem root13536 : Done624 13536 := jump root13504 32 73786976294838206464 (by decide +kernel)
theorem root13568 : Done624 13568 := jump root13536 32 98103659858242916448346058909919011332593346618534658048 (by decide +kernel)
theorem root13600 : Done624 13600 := jump root13568 32 281474976710656 (by decide +kernel)
theorem root13632 : Done624 13632 := jump root13600 32 1 (by decide +kernel)
theorem root13664 : Done624 13664 := jump root13632 32 374144419156711147384661870833795179815074751578112 (by decide +kernel)
theorem root13696 : Done624 13696 := jump root13664 32 348449143727042224526608670366700385861632 (by decide +kernel)
theorem root13728 : Done624 13728 := jump root13696 32 374144419162156994483392671467313550259099126464512 (by decide +kernel)
theorem root13760 : Done624 13760 := jump root13728 32 374144419156711147060143317175369605953423337848832 (by decide +kernel)
theorem root13792 : Done624 13792 := jump root13760 32 20769187434144032880604854962094080 (by decide +kernel)
theorem root13824 : Done624 13824 := jump root13792 32 5070602400912917605986812821504 (by decide +kernel)
theorem root13856 : Done624 13856 := jump root13824 32 5846006549323611672814739330938919054918568378369 (by decide +kernel)
theorem root13888 : Done624 13888 := jump root13856 32 98079714615416886934934209737619787751599303819750539264 (by decide +kernel)
theorem root13920 : Done624 13920 := jump root13888 32 348449143732111588987408515616117461352512 (by decide +kernel)
theorem root13952 : Done624 13952 := jump root13920 32 262144 (by decide +kernel)
theorem root13984 : Done624 13984 := jump root13952 32 20769187434139310514121985333657600 (by decide +kernel)
theorem root14016 : Done624 14016 := jump root13984 32 1237940039285380274899124224 (by decide +kernel)
theorem root14048 : Done624 14048 := jump root14016 32 281474976710656 (by decide +kernel)
theorem root14080 : Done624 14080 := jump root14048 32 1532495540865888858379116214584448494132861108574224384 (by decide +kernel)
theorem root14112 : Done624 14112 := jump root14080 32 98079714615416886934934209737619787751617318218260021248 (by decide +kernel)
theorem root14144 : Done624 14144 := jump root14112 32 5846029198517953930478867453079002737115884683264 (by decide +kernel)
theorem root14176 : Done624 14176 := jump root14144 32 23945242826377962576345400719949388259100817402888192 (by decide +kernel)
theorem root14208 : Done624 14208 := jump root14176 32 98079714615416886934934214808222188738303886170121043968 (by decide +kernel)
theorem root14240 : Done624 14240 := jump root14208 32 85091365989509398433802640057102762048 (by decide +kernel)
theorem root14272 : Done624 14272 := jump root14240 32 98079714615416886934954979004282089576377763398611369984 (by decide +kernel)
theorem root14304 : Done624 14304 := jump root14272 32 4398046515200 (by decide +kernel)
theorem root14336 : Done624 14336 := jump root14304 32 85070591730234615865843651926661529600 (by decide +kernel)
theorem root14368 : Done624 14368 := jump root14336 32 91343863222217498376314791299481909701116166144 (by decide +kernel)
theorem root14400 : Done624 14400 := jump root14368 32 91344200783675156611935943797570604199579746304 (by decide +kernel)
theorem root14432 : Done624 14432 := jump root14400 32 1532495542293136551085076095642734464735277748490076160 (by decide +kernel)
theorem root14464 : Done624 14464 := jump root14432 32 374144419156711147060222564680695831485054046961665 (by decide +kernel)
theorem root14496 : Done624 14496 := jump root14464 32 4722384497268154695680 (by decide +kernel)
theorem root14528 : Done624 14528 := jump root14496 32 73786976294838206464 (by decide +kernel)
theorem root14560 : Done624 14560 := jump root14528 32 5444517870735015415413993718908291383296 (by decide +kernel)
theorem root14592 : Done624 14592 := jump root14560 32 85070591730234615865843651926661529600 (by decide +kernel)
theorem root14624 : Done624 14624 := jump root14592 32 23945242826029513411849172299223580994042867503595520 (by decide +kernel)
theorem root14656 : Done624 14656 := jump root14624 32 281474976710656 (by decide +kernel)
theorem root14688 : Done624 14688 := jump root14656 32 68719476736 (by decide +kernel)
theorem root14720 : Done624 14720 := jump root14688 32 1532501388299685874675979722947926018200312882296520704 (by decide +kernel)
theorem root14752 : Done624 14752 := jump root14720 32 16777216 (by decide +kernel)
theorem root14784 : Done624 14784 := jump root14752 32 0 (by decide +kernel)
theorem root14816 : Done624 14816 := jump root14784 32 5846006549408682264544973946732128651986279333888 (by decide +kernel)
theorem root14848 : Done624 14848 := jump root14816 32 79228162588051313888382156800 (by decide +kernel)
theorem root14880 : Done624 14880 := jump root14848 32 348449143727040986586495598010130648530944 (by decide +kernel)
theorem root14912 : Done624 14912 := jump root14880 32 1237940039285380274899124224 (by decide +kernel)
theorem root14944 : Done624 14944 := jump root14912 32 262144 (by decide +kernel)
theorem root14976 : Done624 14976 := jump root14944 32 0 (by decide +kernel)
theorem root15008 : Done624 15008 := jump root14976 32 85070596800837016778761257844754874368 (by decide +kernel)
theorem root15040 : Done624 15040 := jump root15008 32 4160 (by decide +kernel)
theorem root15072 : Done624 15072 := jump root15040 32 91343852333181432387730302044767688728495783936 (by decide +kernel)
theorem root15104 : Done624 15104 := jump root15072 32 23951088832578837023521987038554446126121423588032513 (by decide +kernel)
theorem root15136 : Done624 15136 := jump root15104 32 0 (by decide +kernel)
theorem root15168 : Done624 15168 := jump root15136 32 1257282852417228740220682240 (by decide +kernel)
theorem root15200 : Done624 15200 := jump root15168 32 23945242826377962555576213285810076592052929432649728 (by decide +kernel)
theorem root15232 : Done624 15232 := jump root15200 32 1449548437904490504199821687722143497888731136 (by decide +kernel)
theorem root15264 : Done624 15264 := jump root15232 32 1237940039285380343618600960 (by decide +kernel)
theorem root15296 : Done624 15296 := jump root15264 32 374144419156711147060143317175368453031918731001856 (by decide +kernel)
theorem root15328 : Done624 15328 := jump root15296 32 85070591730234615865843651857942052864 (by decide +kernel)
theorem root15360 : Done624 15360 := jump root15328 32 73786976294838206464 (by decide +kernel)
theorem root15392 : Done624 15392 := jump root15360 32 5070602400912917605987886563328 (by decide +kernel)
theorem root15424 : Done624 15424 := jump root15392 32 5846006549323611677885341736500416167481278726144 (by decide +kernel)
theorem root15456 : Done624 15456 := jump root15424 32 91343852333181432387730302044767693126542295040 (by decide +kernel)
theorem root15488 : Done624 15488 := jump root15456 32 23945242848330343680971525675375165110347416278663168 (by decide +kernel)
theorem root15520 : Done624 15520 := jump root15488 32 1349997183219055183417929045597224960 (by decide +kernel)
theorem root15552 : Done624 15552 := jump root15520 32 1532869685285045569505407170467484552089785439424086080 (by decide +kernel)
theorem root15584 : Done624 15584 := jump root15552 32 20769187434139310514403460293591040 (by decide +kernel)
theorem root15616 : Done624 15616 := jump root15584 32 324518553658426744797623249534977 (by decide +kernel)
theorem root15648 : Done624 15648 := jump root15616 32 18014398509481984 (by decide +kernel)
theorem root15680 : Done624 15680 := jump root15648 32 5529588462465250031279837370766233698304 (by decide +kernel)
theorem root15712 : Done624 15712 := jump root15680 32 379990425706121179321871510177282846691446000713728 (by decide +kernel)
theorem root15744 : Done624 15744 := jump root15712 32 0 (by decide +kernel)
theorem root15776 : Done624 15776 := jump root15744 32 73786976295911952384 (by decide +kernel)
theorem root15808 : Done624 15808 := jump root15776 32 1329227995804258686017641127075643392 (by decide +kernel)
theorem root15840 : Done624 15840 := jump root15808 32 98079714615416886934934209737619787825404294513098227712 (by decide +kernel)
theorem root15872 : Done624 15872 := jump root15840 32 5445847098730800331360684502263409934336 (by decide +kernel)
theorem root15904 : Done624 15904 := jump root15872 32 374144419156711147060143317175368453031918731001856 (by decide +kernel)
theorem root15936 : Done624 15936 := jump root15904 32 0 (by decide +kernel)
theorem root15968 : Done624 15968 := jump root15936 32 20769188672084072183999528370962432 (by decide +kernel)
theorem root16000 : Done624 16000 := jump root15968 32 98080088759836043646081269880956305933166169805293617152 (by decide +kernel)
theorem root16032 : Done624 16032 := jump root16000 32 5070602400912917605986812821504 (by decide +kernel)
theorem root16064 : Done624 16064 := jump root16032 32 64 (by decide +kernel)
theorem root16096 : Done624 16096 := jump root16064 32 302231454903657310453760 (by decide +kernel)
theorem root16128 : Done624 16128 := jump root16096 32 5444518195253569078563086984933957173248 (by decide +kernel)
theorem root16160 : Done624 16160 := jump root16128 32 91343852333181432387730302044767688728495783936 (by decide +kernel)
theorem root16192 : Done624 16192 := jump root16160 32 23945242826029513411849172299525812448946456077799424 (by decide +kernel)
theorem root16224 : Done624 16224 := jump root16192 32 262144 (by decide +kernel)
theorem root16256 : Done624 16256 := jump root16224 32 73786976294854983680 (by decide +kernel)
theorem root16288 : Done624 16288 := jump root16256 32 0 (by decide +kernel)
theorem root16320 : Done624 16320 := jump root16288 32 22300745198530623141535718272648361506242560 (by decide +kernel)
theorem root16352 : Done624 16352 := jump root16320 32 1257282852399214341694423040 (by decide +kernel)
theorem root16384 : Done624 16384 := jump root16352 32 1427247692705959881058285969449495136382746624 (by decide +kernel)
#print axioms root16384
theorem consolidated624 : Flexible fam := flex _ _ _ supply624 root16384
#print axioms consolidated624


/- Interpret the calculation as a statement about sums of powers. -/
def columnsUsed (form0 form2 form4 : List Nat) : List Strip := [(2048,form0),(0,periods.map mask),(2112,form2),(64,periods.map mask),(2176,form4)]
theorem shift_hit {p s bad i : Nat} (sp : s<p) (ip : i<p)
    (h : bad.testBit ((s+i)%p)=true) :
    (shift p s bad).testBit i=true := by
  rw [shift,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  by_cases small : s+i<p
  · rw [Nat.mod_eq_of_lt small] at h
    exact Or.inl h
  have eq : (s+i)%p=i-(p-s) := by
    calc
      _ = (i-(p-s)+p)%p := by congr 1; omega
      _ = i-(p-s) := by rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rw [eq] at h
  exact Or.inr ⟨by omega,h⟩

theorem stacked (q k : Nat) {v t : Nat} (b : t<q*2^k) (h : v.testBit t=true) :
    (stack q k v).testBit (t%q)=true := by
  induction k generalizing v t with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at b
    rw [stack,Nat.mod_eq_of_lt b,h]
  | succ k ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at b
    rw [stack]
    by_cases small : t<q*2^k
    · apply ih small
      rw [Nat.testBit_or,h,Bool.true_or]
    have f : t=q*2^k+(t-q*2^k) := (Nat.add_sub_of_le (Nat.le_of_not_lt small)).symm
    have eq : t%q=(t-q*2^k)%q := by
      conv => lhs; rw [f,Nat.mul_add_mod]
    rw [eq]
    apply ih (by omega)
    rw [Nat.testBit_or,Nat.testBit_shiftRight,← f,h,Bool.or_true]

theorem keepStack (q k p m v : Nat) (qp : q ∣ p) (bound : p≤q*2^k) (pos : 0<p)
    (h : v.testBit (m%p)=true) :
    (stack q k v).testBit (m%q)=true := by
  have s := stacked q k (Nat.lt_of_lt_of_le (Nat.mod_lt m pos) bound) h
  rwa [Nat.mod_mod_of_dvd m qp] at s

theorem survives {p m : Nat} (pos : 0<p) (xs : List (Nat × Nat))
    (all : ∀ e ∈ xs, e.1<p ∧ e.2.testBit ((e.1+m)%p)=true) :
    (meet p xs).testBit (m%p)=true := by
  induction xs with
  | nil =>
    rw [meet,mask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Nat.mod_lt _ pos)
  | cons e xs ih =>
    obtain ⟨s,v⟩ := e
    rw [meet,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨?_,ih (fun f h => all f (List.mem_cons_of_mem _ h))⟩
    obtain ⟨lt,h⟩ := all (s,v) List.mem_cons_self
    apply shift_hit lt (Nat.mod_lt _ pos)
    rw [Nat.add_mod_mod]
    exact h

def Included (q k m : Nat) (r : Round) :=
  0<r.p ∧ q ∣ r.p ∧ r.p≤q*2^k ∧
  ∀ e ∈ r.tests, e.1<r.p ∧ e.2.testBit ((e.1+m)%r.p)=true

theorem woven {q k m : Nat} (pos : 0<q) (rs : List Round)
    (all : ∀ r ∈ rs, Included q k m r) :
    (weave q k rs).testBit (m%q)=true := by
  induction rs with
  | nil =>
    rw [weave,mask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Nat.mod_lt _ pos)
  | cons r rs ih =>
    obtain ⟨rp,d,b,h⟩ := all r List.mem_cons_self
    rw [weave,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨keepStack q k r.p m _ d b rp (survives rp _ h),ih (fun f hf => all f (List.mem_cons_of_mem _ hf))⟩

theorem impossible {q k m : Nat} (pos : 0<q) (rs : List Round)
    (all : ∀ r ∈ rs, Included q k m r) (zero : weave q k rs=0) : False := by
  have h := woven pos rs all
  simp [zero] at h


def anchor : Nat := 2^45+2^38
abbrev GridKey := Nat × List (List Nat)
def GridHit (q : GridKey) (a : Nat) :=
  ∃ z m : Nat, 3≤z ∧ z≤32769 ∧ a=z^3+q.1+32768*m ∧ Reach q.2 m

def NumericCover (v : List GridKey) :=
  ∀ a : Nat, a%2=1 → anchor≤a → a<2^47 → ∃ q ∈ v, GridHit q a

def Failure (keys : List GridKey) (a : Nat) : Prop :=
  ∀ q ∈ keys, ¬GridHit q a

def Allowed (keys : List GridKey) (d p bits : Nat) : Prop :=
  ∀ z m : Nat, 3≤z → z≤32769 → 2^22≤m → m<2^32 →
    Failure keys (z^3+d+32768*m) → bits.testBit (m%p)=true

def legalTurn (d z p e w b : Nat) :=
  e≤18432 ∧ 3≤w ∧ w≤32769 ∧ z^3+d+32768*(p*2^32)=w^3+e+32768*b

def ValidTurn (keys : List GridKey) (d z p : Nat) (x : Nat × Nat) :=
  ∃ e w b, legalTurn d z p e w b ∧ x.1=b%p ∧ Allowed keys e p x.2

theorem turnSurvives {keys : List GridKey} {d z m p : Nat} {x : Nat × Nat}
    (lo : anchor≤z^3+d+32768*m) (hi : z^3+d+32768*m<2^47)
    (bad : Failure keys (z^3+d+32768*m)) (pos : 0<p)
    (turn : ValidTurn keys d z p x) :
    x.1<p ∧ x.2.testBit ((x.1+m)%p)=true := by
  obtain ⟨e,w,b,⟨ec,wl,wh,h⟩,s,ok⟩ := turn
  have wc := Nat.pow_le_pow_left wh 3
  unfold anchor at lo
  let y := b+m-p*2^32
  have eq : z^3+d+32768*m=w^3+e+32768*y := by unfold y; omega
  have ml : 2^22≤y := by omega
  have mh : y<2^32 := by omega
  have sum : b+m=y+p*2^32 := by omega
  rw [eq] at bad
  have ob := ok w y wl wh ml mh bad
  rw [s,Nat.mod_add_mod,sum,Nat.add_mul_mod_self_left]
  exact ⟨Nat.mod_lt _ pos,ob⟩

def usable (keys : List GridKey) (d z q k : Nat) (r : Round) :=
  0<r.p ∧ q ∣ r.p ∧ r.p≤q*2^k ∧ ∀ t ∈ r.tests, ValidTurn keys d z r.p t

def ClearRoot (keys : List GridKey) (d z : Nat) :=
  ∃ q k : Nat, 0<q ∧ ∃ rs : List Round,
    (∀ r ∈ rs, usable keys d z q k r) ∧ weave q k rs=0

theorem eliminates {keys : List GridKey} {d z m : Nat}
    (lo : anchor≤z^3+d+32768*m) (hi : z^3+d+32768*m<2^47)
    (bad : Failure keys (z^3+d+32768*m)) (h : ClearRoot keys d z) : False := by
  obtain ⟨q,k,pos,rs,valid,empty⟩ := h
  apply impossible (m:=m) pos rs _ empty
  intro r mem
  obtain ⟨a,b,c,v⟩ := valid r mem
  exact ⟨a,b,c,fun t ht => turnSurvives lo hi bad a (v t ht)⟩

def stripsOK (keys : List GridKey) (ps : List Nat) (cs : List Strip) :=
  ∀ c ∈ cs, ∀ j, j<ps.length → Allowed keys c.1 (ps.getD j 0) (c.2.getD j 0)

theorem usableFrom {keys : List GridKey} {q k z : Nat} {ps : List Nat} {cs : List Strip}
    {ws : List Nat} {j : Nat} (ready : stripsOK keys ps cs)
    (test : usableIndex q k ps cs z ws j=true) :
    usable keys 2048 z q k (selected ps cs z ws j) := by
  simp only [usableIndex,periodOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at test
  obtain ⟨⟨bound,⟨⟨pos,dv⟩,wide⟩⟩,h⟩ := test
  refine ⟨pos,Nat.dvd_of_mod_eq_zero dv,wide,?_⟩
  intro t mem
  simp only [selected] at mem
  obtain ⟨⟨c,w⟩,hit,rfl⟩ := List.mem_map.mp mem
  have ok := List.all_eq_true.mp h _ hit
  have e : c ∈ cs := List.of_mem_zip hit |>.1
  simp only [rightCube,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  refine ⟨c.1,w,biased z (ps.getD j 0) c.1 w,?_,rfl,ready c e _ bound⟩
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩



/- Certify the inverse of cubing on all odd residues modulo 32768. -/
def chosenRoot (a : Nat) : Nat :=
  let b := (a+32768-2048)^2 % 32768
  let c := (b^4 * b) % 32768
  let d := (c^4 * b) % 32768
  let f := (d^4 * b) % 32768
  let g := (f^4 * b) % 32768
  let h := (g^4 * (a+32768-2048)^3) % 32768
  3 + ((h+32765)%32768)

def inverseGood (i : Nat) : Bool :=
  let r := 2*i+1
  let z := chosenRoot r
  decide (3≤z) && decide (z≤32769) && (z%2==1) && ((z^3+2048)%32768==r)

def Inv (n : Nat) := ∀ i, i<n → inverseGood i=true
theorem invStep {n : Nat} (a : Inv n)
    (h : (List.range 128).all (fun i => inverseGood (n+i)) = true) : Inv (n+128) := by
  intro i hi
  by_cases lo : i<n
  · exact a _ lo
  have z := List.all_eq_true.mp h (i-n) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le (by omega : n≤i)] at z

theorem inv0 : Inv 0 := by intro i hi; omega
theorem inv128 : Inv 128 := invStep inv0 (by decide +kernel)
theorem inv256 : Inv 256 := invStep inv128 (by decide +kernel)
theorem inv384 : Inv 384 := invStep inv256 (by decide +kernel)
theorem inv512 : Inv 512 := invStep inv384 (by decide +kernel)
theorem inv640 : Inv 640 := invStep inv512 (by decide +kernel)
theorem inv768 : Inv 768 := invStep inv640 (by decide +kernel)
theorem inv896 : Inv 896 := invStep inv768 (by decide +kernel)
theorem inv1024 : Inv 1024 := invStep inv896 (by decide +kernel)
theorem inv1152 : Inv 1152 := invStep inv1024 (by decide +kernel)
theorem inv1280 : Inv 1280 := invStep inv1152 (by decide +kernel)
theorem inv1408 : Inv 1408 := invStep inv1280 (by decide +kernel)
theorem inv1536 : Inv 1536 := invStep inv1408 (by decide +kernel)
theorem inv1664 : Inv 1664 := invStep inv1536 (by decide +kernel)
theorem inv1792 : Inv 1792 := invStep inv1664 (by decide +kernel)
theorem inv1920 : Inv 1920 := invStep inv1792 (by decide +kernel)
theorem inv2048 : Inv 2048 := invStep inv1920 (by decide +kernel)
theorem inv2176 : Inv 2176 := invStep inv2048 (by decide +kernel)
theorem inv2304 : Inv 2304 := invStep inv2176 (by decide +kernel)
theorem inv2432 : Inv 2432 := invStep inv2304 (by decide +kernel)
theorem inv2560 : Inv 2560 := invStep inv2432 (by decide +kernel)
theorem inv2688 : Inv 2688 := invStep inv2560 (by decide +kernel)
theorem inv2816 : Inv 2816 := invStep inv2688 (by decide +kernel)
theorem inv2944 : Inv 2944 := invStep inv2816 (by decide +kernel)
theorem inv3072 : Inv 3072 := invStep inv2944 (by decide +kernel)
theorem inv3200 : Inv 3200 := invStep inv3072 (by decide +kernel)
theorem inv3328 : Inv 3328 := invStep inv3200 (by decide +kernel)
theorem inv3456 : Inv 3456 := invStep inv3328 (by decide +kernel)
theorem inv3584 : Inv 3584 := invStep inv3456 (by decide +kernel)
theorem inv3712 : Inv 3712 := invStep inv3584 (by decide +kernel)
theorem inv3840 : Inv 3840 := invStep inv3712 (by decide +kernel)
theorem inv3968 : Inv 3968 := invStep inv3840 (by decide +kernel)
theorem inv4096 : Inv 4096 := invStep inv3968 (by decide +kernel)
theorem inv4224 : Inv 4224 := invStep inv4096 (by decide +kernel)
theorem inv4352 : Inv 4352 := invStep inv4224 (by decide +kernel)
theorem inv4480 : Inv 4480 := invStep inv4352 (by decide +kernel)
theorem inv4608 : Inv 4608 := invStep inv4480 (by decide +kernel)
theorem inv4736 : Inv 4736 := invStep inv4608 (by decide +kernel)
theorem inv4864 : Inv 4864 := invStep inv4736 (by decide +kernel)
theorem inv4992 : Inv 4992 := invStep inv4864 (by decide +kernel)
theorem inv5120 : Inv 5120 := invStep inv4992 (by decide +kernel)
theorem inv5248 : Inv 5248 := invStep inv5120 (by decide +kernel)
theorem inv5376 : Inv 5376 := invStep inv5248 (by decide +kernel)
theorem inv5504 : Inv 5504 := invStep inv5376 (by decide +kernel)
theorem inv5632 : Inv 5632 := invStep inv5504 (by decide +kernel)
theorem inv5760 : Inv 5760 := invStep inv5632 (by decide +kernel)
theorem inv5888 : Inv 5888 := invStep inv5760 (by decide +kernel)
theorem inv6016 : Inv 6016 := invStep inv5888 (by decide +kernel)
theorem inv6144 : Inv 6144 := invStep inv6016 (by decide +kernel)
theorem inv6272 : Inv 6272 := invStep inv6144 (by decide +kernel)
theorem inv6400 : Inv 6400 := invStep inv6272 (by decide +kernel)
theorem inv6528 : Inv 6528 := invStep inv6400 (by decide +kernel)
theorem inv6656 : Inv 6656 := invStep inv6528 (by decide +kernel)
theorem inv6784 : Inv 6784 := invStep inv6656 (by decide +kernel)
theorem inv6912 : Inv 6912 := invStep inv6784 (by decide +kernel)
theorem inv7040 : Inv 7040 := invStep inv6912 (by decide +kernel)
theorem inv7168 : Inv 7168 := invStep inv7040 (by decide +kernel)
theorem inv7296 : Inv 7296 := invStep inv7168 (by decide +kernel)
theorem inv7424 : Inv 7424 := invStep inv7296 (by decide +kernel)
theorem inv7552 : Inv 7552 := invStep inv7424 (by decide +kernel)
theorem inv7680 : Inv 7680 := invStep inv7552 (by decide +kernel)
theorem inv7808 : Inv 7808 := invStep inv7680 (by decide +kernel)
theorem inv7936 : Inv 7936 := invStep inv7808 (by decide +kernel)
theorem inv8064 : Inv 8064 := invStep inv7936 (by decide +kernel)
theorem inv8192 : Inv 8192 := invStep inv8064 (by decide +kernel)
theorem inv8320 : Inv 8320 := invStep inv8192 (by decide +kernel)
theorem inv8448 : Inv 8448 := invStep inv8320 (by decide +kernel)
theorem inv8576 : Inv 8576 := invStep inv8448 (by decide +kernel)
theorem inv8704 : Inv 8704 := invStep inv8576 (by decide +kernel)
theorem inv8832 : Inv 8832 := invStep inv8704 (by decide +kernel)
theorem inv8960 : Inv 8960 := invStep inv8832 (by decide +kernel)
theorem inv9088 : Inv 9088 := invStep inv8960 (by decide +kernel)
theorem inv9216 : Inv 9216 := invStep inv9088 (by decide +kernel)
theorem inv9344 : Inv 9344 := invStep inv9216 (by decide +kernel)
theorem inv9472 : Inv 9472 := invStep inv9344 (by decide +kernel)
theorem inv9600 : Inv 9600 := invStep inv9472 (by decide +kernel)
theorem inv9728 : Inv 9728 := invStep inv9600 (by decide +kernel)
theorem inv9856 : Inv 9856 := invStep inv9728 (by decide +kernel)
theorem inv9984 : Inv 9984 := invStep inv9856 (by decide +kernel)
theorem inv10112 : Inv 10112 := invStep inv9984 (by decide +kernel)
theorem inv10240 : Inv 10240 := invStep inv10112 (by decide +kernel)
theorem inv10368 : Inv 10368 := invStep inv10240 (by decide +kernel)
theorem inv10496 : Inv 10496 := invStep inv10368 (by decide +kernel)
theorem inv10624 : Inv 10624 := invStep inv10496 (by decide +kernel)
theorem inv10752 : Inv 10752 := invStep inv10624 (by decide +kernel)
theorem inv10880 : Inv 10880 := invStep inv10752 (by decide +kernel)
theorem inv11008 : Inv 11008 := invStep inv10880 (by decide +kernel)
theorem inv11136 : Inv 11136 := invStep inv11008 (by decide +kernel)
theorem inv11264 : Inv 11264 := invStep inv11136 (by decide +kernel)
theorem inv11392 : Inv 11392 := invStep inv11264 (by decide +kernel)
theorem inv11520 : Inv 11520 := invStep inv11392 (by decide +kernel)
theorem inv11648 : Inv 11648 := invStep inv11520 (by decide +kernel)
theorem inv11776 : Inv 11776 := invStep inv11648 (by decide +kernel)
theorem inv11904 : Inv 11904 := invStep inv11776 (by decide +kernel)
theorem inv12032 : Inv 12032 := invStep inv11904 (by decide +kernel)
theorem inv12160 : Inv 12160 := invStep inv12032 (by decide +kernel)
theorem inv12288 : Inv 12288 := invStep inv12160 (by decide +kernel)
theorem inv12416 : Inv 12416 := invStep inv12288 (by decide +kernel)
theorem inv12544 : Inv 12544 := invStep inv12416 (by decide +kernel)
theorem inv12672 : Inv 12672 := invStep inv12544 (by decide +kernel)
theorem inv12800 : Inv 12800 := invStep inv12672 (by decide +kernel)
theorem inv12928 : Inv 12928 := invStep inv12800 (by decide +kernel)
theorem inv13056 : Inv 13056 := invStep inv12928 (by decide +kernel)
theorem inv13184 : Inv 13184 := invStep inv13056 (by decide +kernel)
theorem inv13312 : Inv 13312 := invStep inv13184 (by decide +kernel)
theorem inv13440 : Inv 13440 := invStep inv13312 (by decide +kernel)
theorem inv13568 : Inv 13568 := invStep inv13440 (by decide +kernel)
theorem inv13696 : Inv 13696 := invStep inv13568 (by decide +kernel)
theorem inv13824 : Inv 13824 := invStep inv13696 (by decide +kernel)
theorem inv13952 : Inv 13952 := invStep inv13824 (by decide +kernel)
theorem inv14080 : Inv 14080 := invStep inv13952 (by decide +kernel)
theorem inv14208 : Inv 14208 := invStep inv14080 (by decide +kernel)
theorem inv14336 : Inv 14336 := invStep inv14208 (by decide +kernel)
theorem inv14464 : Inv 14464 := invStep inv14336 (by decide +kernel)
theorem inv14592 : Inv 14592 := invStep inv14464 (by decide +kernel)
theorem inv14720 : Inv 14720 := invStep inv14592 (by decide +kernel)
theorem inv14848 : Inv 14848 := invStep inv14720 (by decide +kernel)
theorem inv14976 : Inv 14976 := invStep inv14848 (by decide +kernel)
theorem inv15104 : Inv 15104 := invStep inv14976 (by decide +kernel)
theorem inv15232 : Inv 15232 := invStep inv15104 (by decide +kernel)
theorem inv15360 : Inv 15360 := invStep inv15232 (by decide +kernel)
theorem inv15488 : Inv 15488 := invStep inv15360 (by decide +kernel)
theorem inv15616 : Inv 15616 := invStep inv15488 (by decide +kernel)
theorem inv15744 : Inv 15744 := invStep inv15616 (by decide +kernel)
theorem inv15872 : Inv 15872 := invStep inv15744 (by decide +kernel)
theorem inv16000 : Inv 16000 := invStep inv15872 (by decide +kernel)
theorem inv16128 : Inv 16128 := invStep inv16000 (by decide +kernel)
theorem inv16256 : Inv 16256 := invStep inv16128 (by decide +kernel)
theorem inv16384 : Inv 16384 := invStep inv16256 (by decide +kernel)

theorem cubeFitHere {a : Nat} (odd : a%2=1) (lo : anchor ≤ a) :
    ∃ i, i<16384 ∧ ∃ m, a=(3+2*i)^3+2048+32768*m := by
  have h := inv16384 (a%32768/2) (by omega)
  unfold inverseGood at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rw [show 2*(a%32768/2)+1=a%32768 by omega] at h
  let z := chosenRoot (a%32768)
  have hi : z≤32769 := h.1.1.2
  have zl : 3≤z := h.1.1.1
  have zo : z%2=1 := h.1.2
  have ze : (z^3+2048)%32768=a%32768 := h.2
  have lim := Nat.pow_le_pow_left hi 3
  unfold anchor at lo
  refine ⟨(z-3)/2,by omega,(a-(z^3+2048))/32768,?_⟩
  rw [show 3+2*((z-3)/2)=z by omega]
  omega

theorem fromScreen {keys : List GridKey} {ps : List Nat} {cs : List Strip}
    (ready : stripsOK keys ps cs) (ok : Checked ps cs 0 16384) : NumericCover keys := by
  intro a odd lo hi
  obtain ⟨i,hi',m,eq⟩ := cubeFitHere odd lo
  obtain ⟨q,k,pos,ws,js,ev⟩ := ok i (Nat.zero_le _) hi'
  simp only [screened,Bool.and_eq_true,beq_iff_eq] at ev
  have clear : ClearRoot keys 2048 (3+2*i) := by
    refine ⟨q,k,pos,js.map (selected ps cs (3+2*i) ws),?_,ev.2⟩
    intro r mem
    obtain ⟨j,hit,rfl⟩ := List.mem_map.mp mem
    exact usableFrom ready (List.all_eq_true.mp ev.1 _ hit)
  apply Classical.byContradiction
  intro none
  have bad : Failure keys a := fun r h good => none ⟨r,h,good⟩
  rw [eq] at lo hi bad
  exact eliminates lo hi bad clear

#print axioms fromScreen


/- Only three of the five possible offsets are needed. -/
def usableKeys : List GridKey := [(2048,group0),(2112,group2),(2176,group4)]

theorem useOne {g : List (List Nat)} {d : Nat} {ms : List Nat}
    (known : Several g g periods ms) (mem : (d,g) ∈ usableKeys)
    (j : Nat) (lim : j < periods.length) :
    Allowed usableKeys d (periods.getD j 0) (ms.getD j 0) := by
  intro z m zl zh ml mh bad
  have no : ¬Reach g m := fun yes => bad (d,g) mem ⟨z,m,zl,zh,rfl,yes⟩
  exact ((known j lim m ml mh).resolve_left no).resolve_left no

theorem useAny (d j : Nat) (lim : j < periods.length) :
    Allowed usableKeys d (periods.getD j 0) ((periods.map mask).getD j 0) := by
  intro z m _ _ _ _ _
  have e : (periods.map mask).getD j 0 = mask (periods.getD j 0) := by
    simp [List.getD_eq_getElem?_getD,lim]
  have pos : 0 < periods.getD j 0 := by
    change j<3 at lim
    have : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases this with h|h|h <;> subst j <;> decide
  rw [e,mask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,
      decide_eq_true (Nat.mod_lt _ pos)]

theorem threeOnly {v0 v2 v4 : List Nat}
    (supply : Supplied periods fam (columnsUsed v0 v2 v4))
    (screen : Checked periods (columnsUsed v0 v2 v4) 0 16384) :
    NumericCover usableKeys := by
  apply fromScreen _ screen
  have v : Several group0 group0 periods v0 := supply.2.1
  have w : Several group2 group2 periods v2 := supply.2.2.2.2.2.1
  have x : Several group4 group4 periods v4 := supply.2.2.2.2.2.2.2.2.2.1
  intro c mem j lim
  simp only [columnsUsed,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h <;> subst c
  · exact useOne v List.mem_cons_self j lim
  · exact useAny _ j lim
  · exact useOne w (List.mem_cons_of_mem _ List.mem_cons_self) j lim
  · exact useAny _ j lim
  · exact useOne x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) j lim

theorem asFold (g : List (List Nat)) (m : Nat) :
    Reach g m → g.foldr (fun xs later n => ∃ d ∈ xs, ∃ y, later y ∧ n = d+y)
      (fun n => n=0) m := by
  induction g generalizing m with
  | nil => exact fun h => h
  | cons xs gs ih =>
    intro h
    obtain ⟨d,mem,y,r,eq⟩ := h
    exact ⟨d,mem,y,ih y r,eq⟩

#print axioms threeOnly

/- The final statement uses only natural numbers and lists. -/
theorem plain624 :
    let a0 : List Nat := [0, 5, 39, 150, 410, 915, 1785, 3164, 5220, 8145, 12155, 17490, 24414, 33215, 44205, 57720, 74120, 93789, 117135, 144590, 176610, 213675, 256289, 304980, 360300, 422825, 493155, 571914, 659750, 757335, 865365, 984560, 1115664, 1259445, 1416695, 1588230, 1774890, 1977539, 2197065, 2434380, 2690420, 2966145, 3262539, 3580610, 3921390, 4285935, 4675325, 5090664, 5533080, 6003725, 6503775, 7034430, 7596914, 8192475, 8822385, 9487940, 10190460, 10931289, 11711795, 12533370, 13397430, 14305415, 15258789, 16259040, 17307680, 18406245, 19556295, 20759414, 22017210, 23331315, 24703385, 26135100, 27628164, 29184305, 30805275, 32492850, 34248830, 36075039, 37973325, 39945560, 41993640, 44119485, 46325039, 48612270, 50983170, 53439755, 55984065, 58618164, 61344140, 64164105, 67080195, 70094570, 73209414, 76426935, 79749365, 83178960, 86718000, 90368789, 94133655, 98014950, 102015050, 106136355, 110381289, 114752300, 119251860, 123882465, 128646635, 133546914, 138585870, 143766095, 149090205, 154560840, 160180664, 165952365, 171878655, 177962270, 184205970, 190612539, 197184785, 203925540, 210837660, 217924025, 225187539, 232631130, 240257750, 248070375, 256072005, 264265664, 272654400, 281241285, 290029415, 299021910, 308221914, 317632595, 327257145, 337098780, 347160740, 357446289, 367958715, 378701330, 389677470, 400890495, 412343789, 424040760, 435984840, 448179485, 460628175, 473334414, 486301730, 499533675, 513033825, 526805780, 540853164, 555179625, 569788835, 584684490, 599870310, 615350039, 631127445, 647206320, 663590480, 680283765, 697290039, 714613190, 732257130, 750225795, 768523145, 787153164, 806119860, 825427265, 845079435, 865080450, 885434414, 906145455, 927217725, 948655400, 970462680, 992643789, 1015202975, 1038144510, 1061472690, 1085191835, 1109306289, 1133820420, 1158738620, 1184065305, 1209804915, 1235961914, 1262540790, 1289546055, 1316982245, 1344853920, 1373165664, 1401922085, 1431127815, 1460787510, 1490905850, 1521487539, 1552537305, 1584059900, 1616060100, 1648542705, 1681512539, 1714974450, 1748933310, 1783394015, 1818361485, 1853840664, 1889836520, 1926354045, 1963398255, 2000974190, 2039086914, 2077741515, 2116943105, 2156696820, 2197007820, 2237881289, 2279322435, 2321336490, 2363928710, 2407104375, 2450868789, 2495227280, 2540185200, 2585747925, 2631920855, 2678709414, 2726119050, 2774155235, 2822823465, 2872129260, 2922078164, 2972675745, 3023927595, 3075839330, 3128416590, 3181665039, 3235590365, 3290198280, 3345494520, 3401484845, 3458175039, 3515570910, 3573678290, 3632503035, 3692051025, 3752328164, 3813340380, 3875093625, 3937593875, 4000847130, 4064859414, 4129636775, 4195185285, 4261511040]
    let a1 : List Nat := [0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648]
    let a2 : List Nat := [0, 1, 4, 16, 64, 256, 1024, 4096, 16384, 65536, 262144, 1048576, 4194304, 16777216, 67108864, 268435456, 1073741824]
    let a3 : List Nat := [0, 1, 8, 64, 512, 4096, 32768, 262144, 2097152, 16777216, 134217728, 1073741824]
    let a4 : List Nat := [0, 1, 16, 256, 4096, 65536, 1048576, 16777216, 268435456]
    let a5 : List Nat := [0, 2, 64, 2048, 65536, 2097152, 67108864, 2147483648]
    let a6 : List Nat := [0, 1, 64, 4096, 262144, 16777216, 1073741824]
    let a7 : List Nat := [0, 64, 8192, 1048576, 134217728]
    let a8 : List Nat := [0, 1, 256, 65536, 16777216]
    let a9 : List Nat := [0, 64, 32768, 16777216]
    let a10 : List Nat := [0, 64, 65536, 67108864]
    let a11 : List Nat := [0, 8, 16384, 33554432]
    let a12 : List Nat := [0, 1, 4096, 16777216]
    let a13 : List Nat := [0, 1, 8192, 67108864]
    let a14 : List Nat := [0, 64, 1048576]
    let a15 : List Nat := [0, 64, 2097152]
    let a16 : List Nat := [0, 1, 65536]
    let pairs : List (Nat × List (List Nat)) := [(2048,[a15,a14,a16,a13,a12,a11,a10,a9,a8,a7,a6,a5,a4,a3,a2,a1,a0]),(2112,[[0],a14,a16,a13,a12,a11,a10,a9,a8,a7,a6,a5,a4,a3,a2,a1,a0]),(2176,[a15,[0],a16,a13,a12,a11,a10,a9,a8,a7,a6,a5,a4,a3,a2,a1,a0])]
    ∀ a : Nat, a%2=1 → 2^45+2^38≤a → a<2^47 →
      ∃ q ∈ pairs, ∃ z m : Nat, 3≤z ∧ z≤32769 ∧ a=z^3+q.1+32768*m ∧
        q.2.foldr (fun xs later n => ∃ d ∈ xs, ∃ y, later y ∧ n=d+y) (fun n => n=0) m := by
  dsimp only
  intro a odd lo hi
  obtain ⟨q,mem,z,m,zl,zh,eq,r⟩ := threeOnly supply624 root16384 a odd lo hi
  exact ⟨q,mem,z,m,zl,zh,eq,asFold _ _ r⟩

#print axioms plain624

end
end OMA.Linear393032
