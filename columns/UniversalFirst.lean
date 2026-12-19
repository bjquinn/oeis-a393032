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

def mux (x y : List Nat) : List Nat :=
  (List.range 128).map fun b => x.getD b 0 ||| y.getD b 0

theorem both {a b c : List Nat} {gs : List (List Nat)} {x y : List Nat}
    (l : Holds 33554432 128 (a::b::gs) x) (r : Holds 33554432 128 (c::gs) y) :
    Holds 33554432 128 ((pairList a b ++ pairList c [0])::gs) (mux x y) := by
  intro j hj i hit
  have get : (mux x y).getD j 0 = (x.getD j 0 ||| y.getD j 0) := by
    simp [mux,List.getD,hj]
  rw [get,Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with hh|hh
  · have H := l j hj i hh
    obtain ⟨v,h,t,r0,e⟩ := (convert _ _ _ _).mpr H.2
    exact ⟨H.1,v,List.mem_append.mpr (Or.inl h),t,r0,e⟩
  · have H := r j hj i hh
    obtain ⟨v,h,t,r0,e⟩ := H.2
    have e0 : v ∈ pairList c [0] :=
      List.mem_flatMap.mpr ⟨v,h,List.mem_map.mpr ⟨0,by simp,by simp⟩⟩
    exact ⟨H.1,v,List.mem_append.mpr (Or.inr e0),t,r0,e⟩

def m0 : List Nat := [0, 5, 39, 150, 410, 915, 1785, 3164, 5220, 8145, 12155, 17490, 24414, 33215, 44205, 57720, 74120, 93789, 117135, 144590, 176610, 213675, 256289, 304980, 360300, 422825, 493155, 571914, 659750, 757335, 865365, 984560, 1115664, 1259445, 1416695, 1588230, 1774890, 1977539, 2197065, 2434380, 2690420, 2966145, 3262539, 3580610, 3921390, 4285935, 4675325, 5090664, 5533080, 6003725, 6503775, 7034430, 7596914, 8192475, 8822385, 9487940, 10190460, 10931289, 11711795, 12533370, 13397430, 14305415, 15258789, 16259040, 17307680, 18406245, 19556295, 20759414, 22017210, 23331315, 24703385, 26135100, 27628164, 29184305, 30805275, 32492850, 34248830, 36075039, 37973325, 39945560, 41993640, 44119485, 46325039, 48612270, 50983170, 53439755, 55984065, 58618164, 61344140, 64164105, 67080195, 70094570, 73209414, 76426935, 79749365, 83178960, 86718000, 90368789, 94133655, 98014950, 102015050, 106136355, 110381289, 114752300, 119251860, 123882465, 128646635, 133546914, 138585870, 143766095, 149090205, 154560840, 160180664, 165952365, 171878655, 177962270, 184205970, 190612539, 197184785, 203925540, 210837660, 217924025, 225187539, 232631130, 240257750, 248070375, 256072005, 264265664, 272654400, 281241285, 290029415, 299021910, 308221914, 317632595, 327257145, 337098780, 347160740, 357446289, 367958715, 378701330, 389677470, 400890495, 412343789, 424040760, 435984840, 448179485, 460628175, 473334414, 486301730, 499533675, 513033825, 526805780, 540853164, 555179625, 569788835, 584684490, 599870310, 615350039, 631127445, 647206320, 663590480, 680283765, 697290039, 714613190, 732257130, 750225795, 768523145, 787153164, 806119860, 825427265, 845079435, 865080450, 885434414, 906145455, 927217725, 948655400, 970462680, 992643789, 1015202975, 1038144510, 1061472690, 1085191835, 1109306289, 1133820420, 1158738620, 1184065305, 1209804915, 1235961914, 1262540790, 1289546055, 1316982245, 1344853920, 1373165664, 1401922085, 1431127815, 1460787510, 1490905850, 1521487539, 1552537305, 1584059900, 1616060100, 1648542705, 1681512539, 1714974450, 1748933310, 1783394015, 1818361485, 1853840664, 1889836520, 1926354045, 1963398255, 2000974190, 2039086914, 2077741515, 2116943105, 2156696820, 2197007820, 2237881289, 2279322435, 2321336490, 2363928710, 2407104375, 2450868789, 2495227280, 2540185200, 2585747925, 2631920855, 2678709414, 2726119050, 2774155235, 2822823465, 2872129260, 2922078164, 2972675745, 3023927595, 3075839330, 3128416590, 3181665039, 3235590365, 3290198280, 3345494520, 3401484845, 3458175039, 3515570910, 3573678290, 3632503035, 3692051025, 3752328164, 3813340380, 3875093625, 3937593875, 4000847130, 4064859414, 4129636775, 4195185285, 4261511040]
def m1 : List Nat := [0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648]
def m2 : List Nat := [0, 1, 4, 16, 64, 256, 1024, 4096, 16384, 65536, 262144, 1048576, 4194304, 16777216, 67108864, 268435456, 1073741824]
def m3 : List Nat := [0, 1, 8, 64, 512, 4096, 32768, 262144, 2097152, 16777216, 134217728, 1073741824]
def m4 : List Nat := [0, 1, 16, 256, 4096, 65536, 1048576, 16777216, 268435456]
def m5 : List Nat := [0, 1, 32, 1024, 32768, 1048576, 33554432, 1073741824]
def m6 : List Nat := [0, 1, 64, 4096, 262144, 16777216, 1073741824]
def m7 : List Nat := [0, 8, 1024, 131072, 16777216, 2147483648]
def m8 : List Nat := [0, 1, 256, 65536, 16777216]
def m9 : List Nat := [0, 64, 32768, 16777216]
def m10 : List Nat := [0, 1, 1024, 1048576, 1073741824]
def m11 : List Nat := [0, 16, 32768, 67108864]
def m12 : List Nat := [0, 1, 4096, 16777216]
def m13 : List Nat := [0, 2, 16384, 134217728]
def m14 : List Nat := [0, 1024, 16777216]
def m15 : List Nat := [1, 16, 81, 256, 625, 1296, 2401, 4096, 6561, 10000, 14641, 20736, 28561, 38416, 50625, 65536, 83521, 104976, 130321, 160000, 194481, 234256, 279841, 331776, 390625, 456976, 531441, 614656, 707281, 810000, 923521, 1048576, 1185921, 1336336, 1500625, 1679616, 1874161, 2085136, 2313441, 2560000, 2825761, 3111696, 3418801, 3748096, 4100625, 4477456, 4879681, 5308416, 5764801, 6250000, 6765201, 7311616, 7890481, 8503056, 9150625, 9834496, 10556001, 11316496, 12117361, 12960000, 13845841, 14776336, 15752961, 16777216, 17850625, 18974736, 20151121, 21381376, 22667121, 24010000, 25411681, 26873856, 28398241, 29986576, 31640625, 33362176, 35153041, 37015056, 38950081, 40960000, 43046721, 45212176, 47458321, 49787136, 52200625, 54700816, 57289761, 59969536, 62742241, 65610000, 68574961, 71639296, 74805201, 78074896, 81450625, 84934656, 88529281, 92236816, 96059601, 100000000, 104060401, 108243216, 112550881, 116985856, 121550625, 126247696, 131079601, 136048896, 141158161, 146410000, 151807041, 157351936, 163047361, 168896016, 174900625, 181063936, 187388721, 193877776, 200533921, 207360000, 214358881, 221533456, 228886641, 236421376, 244140625, 252047376, 260144641, 268435456, 276922881, 285610000, 294499921, 303595776, 312900721, 322417936, 332150625, 342102016, 352275361, 362673936, 373301041, 384160000, 395254161, 406586896, 418161601, 429981696, 442050625, 454371856, 466948881, 479785216, 492884401, 506250000, 519885601, 533794816, 547981281, 562448656, 577200625, 592240896, 607573201, 623201296, 639128961, 655360000, 671898241, 688747536, 705911761, 723394816, 741200625, 759333136, 777796321, 796594176, 815730721, 835210000, 855036081, 875213056, 895745041, 916636176, 937890625, 959512576, 981506241, 1003875856, 1026625681, 1049760000, 1073283121, 1097199376, 1121513121, 1146228736, 1171350625, 1196883216, 1222830961, 1249198336, 1275989841, 1303210000, 1330863361, 1358954496, 1387488001, 1416468496, 1445900625, 1475789056, 1506138481, 1536953616, 1568239201, 1600000000, 1632240801, 1664966416, 1698181681, 1731891456, 1766100625, 1800814096, 1836036801, 1871773696, 1908029761, 1944810000, 1982119441, 2019963136, 2058346161, 2097273616, 2136750625, 2176782336, 2217373921, 2258530576, 2300257521, 2342560000, 2385443281, 2428912656, 2472973441, 2517630976, 2562890625, 2608757776, 2655237841, 2702336256, 2750058481, 2798410000, 2847396321, 2897022976, 2947295521, 2998219536, 3049800625, 3102044416, 3154956561, 3208542736, 3262808641, 3317760000, 3373402561, 3429742096, 3486784401, 3544535296, 3603000625, 3662186256, 3722098081, 3782742016, 3844124001, 3906250000, 3969126001, 4032758016, 4097152081, 4162314256, 4228250625]
def m16 : List Nat := [0]
def m17 := pairList m0 m14 ++ pairList m15 m16
def fB0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 256) ||| (a <<< 65536) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554176) ||| (b >>> 33488896) ||| (b >>> 16777216)
def wB0 : Nat := (show Entry (keep (fB0 1 0)) from by
  dsimp [fB0,id,save,keep]
  exact save _).val
def rB : List Nat := [wB0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tB : Segment 33554432 rA m8 rB 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hB : Holds 33554432 128 [m8] rB := stage _ _ (by decide) _ _ _ _ hA tB
#print axioms hB
def fC0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 4096) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33550336) ||| (b >>> 16777216)
def wC0 : Nat := (show Entry (keep (fC0 wB0 0)) from by
  dsimp [fC0,wB0,id,save,keep]
  exact save _).val
def wC1 : Nat := (show Entry (keep (fC0 0 wB0)) from by
  dsimp [fC0,wB0,id,save,keep]
  exact save _).val
def rC : List Nat := [wC0,wC1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tC : Segment 33554432 rB m12 rC 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hC : Holds 33554432 128 [m12,m8] rC := stage _ _ (by decide) _ _ _ _ hB tC
#print axioms hC
def fD0 (a b : Nat) := a ||| (a <<< 64) ||| (a <<< 32768) ||| (a <<< 16777216) ||| (b >>> 33554368) ||| (b >>> 33521664) ||| (b >>> 16777216)
def wD0 : Nat := (show Entry (keep (fD0 wC0 0)) from by
  dsimp [fD0,wC0,id,save,keep]
  exact save _).val
def wD1 : Nat := (show Entry (keep (fD0 wC1 wC0)) from by
  dsimp [fD0,wC1,wC0,id,save,keep]
  exact save _).val
def rD : List Nat := [wD0,wD1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tD : Segment 33554432 rC m9 rD 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hD : Holds 33554432 128 [m9,m12,m8] rD := stage _ _ (by decide) _ _ _ _ hC tD
#print axioms hD
def fE0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 1024) ||| (a <<< 1048576) ||| (b >>> 33554431) ||| (b >>> 33553408) ||| (b >>> 32505856)
def wE0 : Nat := (show Entry (keep (fE0 wD0 0)) from by
  dsimp [fE0,wD0,id,save,keep]
  exact save _).val
def wE1 : Nat := (show Entry (keep (fE0 wD1 wD0)) from by
  dsimp [fE0,wD1,wD0,id,save,keep]
  exact save _).val
def wE32 : Nat := (show Entry (keep (wD0)) from by
  dsimp [wD0,id,save,keep]
  exact save _).val
def wE33 : Nat := (show Entry (keep (wD1)) from by
  dsimp [wD1,id,save,keep]
  exact save _).val
def rE : List Nat := [wE0,wE1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wE32,wE33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tE : Segment 33554432 rD m10 rE 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hE : Holds 33554432 128 [m10,m9,m12,m8] rE := stage _ _ (by decide) _ _ _ _ hD tE
#print axioms hE
def fF0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 64) ||| (a <<< 4096) ||| (a <<< 262144) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554368) ||| (b >>> 33550336) ||| (b >>> 33292288) ||| (b >>> 16777216)
def wF0 : Nat := (show Entry (keep (fF0 wE0 0)) from by
  dsimp [fF0,wE0,id,save,keep]
  exact save _).val
def wF1 : Nat := (show Entry (keep (fF0 wE1 wE0)) from by
  dsimp [fF0,wE1,wE0,id,save,keep]
  exact save _).val
def wF2 : Nat := (show Entry (keep (fF0 0 wE1)) from by
  dsimp [fF0,wE1,id,save,keep]
  exact save _).val
def wF32 : Nat := (show Entry (keep (fF0 wE32 0 ||| wE0)) from by
  dsimp [fF0,wE32,wE0,id,save,keep]
  exact save _).val
def wF33 : Nat := (show Entry (keep (fF0 wE33 wE32 ||| wE1)) from by
  dsimp [fF0,wE33,wE32,wE1,id,save,keep]
  exact save _).val
def wF34 : Nat := (show Entry (keep (fF0 0 wE33)) from by
  dsimp [fF0,wE33,id,save,keep]
  exact save _).val
def wF64 : Nat := (show Entry (keep (wE32)) from by
  dsimp [wE32,id,save,keep]
  exact save _).val
def wF65 : Nat := (show Entry (keep (wE33)) from by
  dsimp [wE33,id,save,keep]
  exact save _).val
def rF : List Nat := [wF0,wF1,wF2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wF32,wF33,wF34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wF64,wF65,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tF : Segment 33554432 rE m6 rF 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hF : Holds 33554432 128 [m6,m10,m9,m12,m8] rF := stage _ _ (by decide) _ _ _ _ hE tF
#print axioms hF
def fG0 (a b : Nat) := a ||| (a <<< 8) ||| (a <<< 1024) ||| (a <<< 131072) ||| (a <<< 16777216) ||| (b >>> 33554424) ||| (b >>> 33553408) ||| (b >>> 33423360) ||| (b >>> 16777216)
def wG0 : Nat := (show Entry (keep (fG0 wF0 0)) from by
  dsimp [fG0,wF0,id,save,keep]
  exact save _).val
def wG1 : Nat := (show Entry (keep (fG0 wF1 wF0)) from by
  dsimp [fG0,wF1,wF0,id,save,keep]
  exact save _).val
def wG2 : Nat := (show Entry (keep (fG0 wF2 wF1)) from by
  dsimp [fG0,wF2,wF1,id,save,keep]
  exact save _).val
def wG32 : Nat := (show Entry (keep (fG0 wF32 0)) from by
  dsimp [fG0,wF32,id,save,keep]
  exact save _).val
def wG33 : Nat := (show Entry (keep (fG0 wF33 wF32)) from by
  dsimp [fG0,wF33,wF32,id,save,keep]
  exact save _).val
def wG34 : Nat := (show Entry (keep (fG0 wF34 wF33)) from by
  dsimp [fG0,wF34,wF33,id,save,keep]
  exact save _).val
def wG64 : Nat := (show Entry (keep (fG0 wF64 0 ||| wF0)) from by
  dsimp [fG0,wF64,wF0,id,save,keep]
  exact save _).val
def wG65 : Nat := (show Entry (keep (fG0 wF65 wF64 ||| wF1)) from by
  dsimp [fG0,wF65,wF64,wF1,id,save,keep]
  exact save _).val
def wG66 : Nat := (show Entry (keep (fG0 0 wF65 ||| wF2)) from by
  dsimp [fG0,wF65,wF2,id,save,keep]
  exact save _).val
def wG96 : Nat := (show Entry (keep (wF32)) from by
  dsimp [wF32,id,save,keep]
  exact save _).val
def wG97 : Nat := (show Entry (keep (wF33)) from by
  dsimp [wF33,id,save,keep]
  exact save _).val
def wG98 : Nat := (show Entry (keep (wF34)) from by
  dsimp [wF34,id,save,keep]
  exact save _).val
def rG : List Nat := [wG0,wG1,wG2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wG32,wG33,wG34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wG64,wG65,wG66,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wG96,wG97,wG98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tG : Segment 33554432 rF m7 rG 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hG : Holds 33554432 128 [m7,m6,m10,m9,m12,m8] rG := stage _ _ (by decide) _ _ _ _ hF tG
#print axioms hG
def fH0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 32) ||| (a <<< 1024) ||| (a <<< 32768) ||| (a <<< 1048576) ||| (b >>> 33554431) ||| (b >>> 33554400) ||| (b >>> 33553408) ||| (b >>> 33521664) ||| (b >>> 32505856)
def wH0 : Nat := (show Entry (keep (fH0 wG0 0)) from by
  dsimp [fH0,wG0,id,save,keep]
  exact save _).val
def wH1 : Nat := (show Entry (keep (fH0 wG1 wG0 ||| wG0)) from by
  dsimp [fH0,wG1,wG0,id,save,keep]
  exact save _).val
def wH2 : Nat := (show Entry (keep (fH0 wG2 wG1 ||| wG1)) from by
  dsimp [fH0,wG2,wG1,id,save,keep]
  exact save _).val
def wH3 : Nat := (show Entry (keep (wG2)) from by
  dsimp [wG2,id,save,keep]
  exact save _).val
def wH32 : Nat := (show Entry (keep (fH0 wG32 0 ||| wG0)) from by
  dsimp [fH0,wG32,wG0,id,save,keep]
  exact save _).val
def wH33 : Nat := (show Entry (keep (fH0 wG33 wG32 ||| wG32 ||| wG1)) from by
  dsimp [fH0,wG33,wG32,wG1,id,save,keep]
  exact save _).val
def wH34 : Nat := (show Entry (keep (fH0 wG34 wG33 ||| wG33 ||| wG2)) from by
  dsimp [fH0,wG34,wG33,wG2,id,save,keep]
  exact save _).val
def wH35 : Nat := (show Entry (keep (wG34)) from by
  dsimp [wG34,id,save,keep]
  exact save _).val
def wH64 : Nat := (show Entry (keep (fH0 wG64 0 ||| wG32)) from by
  dsimp [fH0,wG64,wG32,id,save,keep]
  exact save _).val
def wH65 : Nat := (show Entry (keep (fH0 wG65 wG64 ||| wG64 ||| wG33)) from by
  dsimp [fH0,wG65,wG64,wG33,id,save,keep]
  exact save _).val
def wH66 : Nat := (show Entry (keep (fH0 wG66 wG65 ||| wG65 ||| wG34)) from by
  dsimp [fH0,wG66,wG65,wG34,id,save,keep]
  exact save _).val
def wH67 : Nat := (show Entry (keep (wG66)) from by
  dsimp [wG66,id,save,keep]
  exact save _).val
def wH96 : Nat := (show Entry (keep (fH0 wG96 0 ||| wG64)) from by
  dsimp [fH0,wG96,wG64,id,save,keep]
  exact save _).val
def wH97 : Nat := (show Entry (keep (fH0 wG97 wG96 ||| wG96 ||| wG65)) from by
  dsimp [fH0,wG97,wG96,wG65,id,save,keep]
  exact save _).val
def wH98 : Nat := (show Entry (keep (fH0 wG98 wG97 ||| wG97 ||| wG66)) from by
  dsimp [fH0,wG98,wG97,wG66,id,save,keep]
  exact save _).val
def wH99 : Nat := (show Entry (keep (wG98)) from by
  dsimp [wG98,id,save,keep]
  exact save _).val
def rH : List Nat := [wH0,wH1,wH2,wH3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wH32,wH33,wH34,wH35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wH64,wH65,wH66,wH67,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wH96,wH97,wH98,wH99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tH : Segment 33554432 rG m5 rH 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hH : Holds 33554432 128 [m5,m7,m6,m10,m9,m12,m8] rH := stage _ _ (by decide) _ _ _ _ hG tH
#print axioms hH
def fI0 (a b : Nat) := a ||| (a <<< 16) ||| (a <<< 32768) ||| (b >>> 33554416) ||| (b >>> 33521664)
def wI0 : Nat := (show Entry (keep (fI0 wH0 0)) from by
  dsimp [fI0,wH0,id,save,keep]
  exact save _).val
def wI1 : Nat := (show Entry (keep (fI0 wH1 wH0)) from by
  dsimp [fI0,wH1,wH0,id,save,keep]
  exact save _).val
def wI2 : Nat := (show Entry (keep (fI0 wH2 wH1 ||| wH0)) from by
  dsimp [fI0,wH2,wH1,wH0,id,save,keep]
  exact save _).val
def wI3 : Nat := (show Entry (keep (fI0 wH3 wH2 ||| wH1)) from by
  dsimp [fI0,wH3,wH2,wH1,id,save,keep]
  exact save _).val
def wI4 : Nat := (show Entry (keep (wH2)) from by
  dsimp [wH2,id,save,keep]
  exact save _).val
def wI5 : Nat := (show Entry (keep (wH3)) from by
  dsimp [wH3,id,save,keep]
  exact save _).val
def wI32 : Nat := (show Entry (keep (fI0 wH32 0)) from by
  dsimp [fI0,wH32,id,save,keep]
  exact save _).val
def wI33 : Nat := (show Entry (keep (fI0 wH33 wH32)) from by
  dsimp [fI0,wH33,wH32,id,save,keep]
  exact save _).val
def wI34 : Nat := (show Entry (keep (fI0 wH34 wH33 ||| wH32)) from by
  dsimp [fI0,wH34,wH33,wH32,id,save,keep]
  exact save _).val
def wI35 : Nat := (show Entry (keep (fI0 wH35 wH34 ||| wH33)) from by
  dsimp [fI0,wH35,wH34,wH33,id,save,keep]
  exact save _).val
def wI36 : Nat := (show Entry (keep (wH34)) from by
  dsimp [wH34,id,save,keep]
  exact save _).val
def wI37 : Nat := (show Entry (keep (wH35)) from by
  dsimp [wH35,id,save,keep]
  exact save _).val
def wI64 : Nat := (show Entry (keep (fI0 wH64 0)) from by
  dsimp [fI0,wH64,id,save,keep]
  exact save _).val
def wI65 : Nat := (show Entry (keep (fI0 wH65 wH64)) from by
  dsimp [fI0,wH65,wH64,id,save,keep]
  exact save _).val
def wI66 : Nat := (show Entry (keep (fI0 wH66 wH65 ||| wH64)) from by
  dsimp [fI0,wH66,wH65,wH64,id,save,keep]
  exact save _).val
def wI67 : Nat := (show Entry (keep (fI0 wH67 wH66 ||| wH65)) from by
  dsimp [fI0,wH67,wH66,wH65,id,save,keep]
  exact save _).val
def wI68 : Nat := (show Entry (keep (wH66)) from by
  dsimp [wH66,id,save,keep]
  exact save _).val
def wI69 : Nat := (show Entry (keep (wH67)) from by
  dsimp [wH67,id,save,keep]
  exact save _).val
def wI96 : Nat := (show Entry (keep (fI0 wH96 0)) from by
  dsimp [fI0,wH96,id,save,keep]
  exact save _).val
def wI97 : Nat := (show Entry (keep (fI0 wH97 wH96)) from by
  dsimp [fI0,wH97,wH96,id,save,keep]
  exact save _).val
def wI98 : Nat := (show Entry (keep (fI0 wH98 wH97 ||| wH96)) from by
  dsimp [fI0,wH98,wH97,wH96,id,save,keep]
  exact save _).val
def wI99 : Nat := (show Entry (keep (fI0 wH99 wH98 ||| wH97)) from by
  dsimp [fI0,wH99,wH98,wH97,id,save,keep]
  exact save _).val
def wI100 : Nat := (show Entry (keep (wH98)) from by
  dsimp [wH98,id,save,keep]
  exact save _).val
def wI101 : Nat := (show Entry (keep (wH99)) from by
  dsimp [wH99,id,save,keep]
  exact save _).val
def rI : List Nat := [wI0,wI1,wI2,wI3,wI4,wI5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wI32,wI33,wI34,wI35,wI36,wI37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wI64,wI65,wI66,wI67,wI68,wI69,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wI96,wI97,wI98,wI99,wI100,wI101,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tI : Segment 33554432 rH m11 rI 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hI : Holds 33554432 128 [m11,m5,m7,m6,m10,m9,m12,m8] rI := stage _ _ (by decide) _ _ _ _ hH tI
#print axioms hI
def fW0 (a b : Nat) := a ||| (a <<< 1024) ||| (a <<< 16777216) ||| (b >>> 33553408) ||| (b >>> 16777216)
def wW0 : Nat := (show Entry (keep (fW0 wI0 0)) from by
  dsimp [fW0,wI0,id,save,keep]
  exact save _).val
def wW1 : Nat := (show Entry (keep (fW0 wI1 wI0)) from by
  dsimp [fW0,wI1,wI0,id,save,keep]
  exact save _).val
def wW2 : Nat := (show Entry (keep (fW0 wI2 wI1)) from by
  dsimp [fW0,wI2,wI1,id,save,keep]
  exact save _).val
def wW3 : Nat := (show Entry (keep (fW0 wI3 wI2)) from by
  dsimp [fW0,wI3,wI2,id,save,keep]
  exact save _).val
def wW4 : Nat := (show Entry (keep (fW0 wI4 wI3)) from by
  dsimp [fW0,wI4,wI3,id,save,keep]
  exact save _).val
def wW5 : Nat := (show Entry (keep (fW0 wI5 wI4)) from by
  dsimp [fW0,wI5,wI4,id,save,keep]
  exact save _).val
def wW6 : Nat := (show Entry (keep (fW0 0 wI5)) from by
  dsimp [fW0,wI5,id,save,keep]
  exact save _).val
def wW32 : Nat := (show Entry (keep (fW0 wI32 0)) from by
  dsimp [fW0,wI32,id,save,keep]
  exact save _).val
def wW33 : Nat := (show Entry (keep (fW0 wI33 wI32)) from by
  dsimp [fW0,wI33,wI32,id,save,keep]
  exact save _).val
def wW34 : Nat := (show Entry (keep (fW0 wI34 wI33)) from by
  dsimp [fW0,wI34,wI33,id,save,keep]
  exact save _).val
def wW35 : Nat := (show Entry (keep (fW0 wI35 wI34)) from by
  dsimp [fW0,wI35,wI34,id,save,keep]
  exact save _).val
def wW36 : Nat := (show Entry (keep (fW0 wI36 wI35)) from by
  dsimp [fW0,wI36,wI35,id,save,keep]
  exact save _).val
def wW37 : Nat := (show Entry (keep (fW0 wI37 wI36)) from by
  dsimp [fW0,wI37,wI36,id,save,keep]
  exact save _).val
def wW38 : Nat := (show Entry (keep (fW0 0 wI37)) from by
  dsimp [fW0,wI37,id,save,keep]
  exact save _).val
def wW64 : Nat := (show Entry (keep (fW0 wI64 0)) from by
  dsimp [fW0,wI64,id,save,keep]
  exact save _).val
def wW65 : Nat := (show Entry (keep (fW0 wI65 wI64)) from by
  dsimp [fW0,wI65,wI64,id,save,keep]
  exact save _).val
def wW66 : Nat := (show Entry (keep (fW0 wI66 wI65)) from by
  dsimp [fW0,wI66,wI65,id,save,keep]
  exact save _).val
def wW67 : Nat := (show Entry (keep (fW0 wI67 wI66)) from by
  dsimp [fW0,wI67,wI66,id,save,keep]
  exact save _).val
def wW68 : Nat := (show Entry (keep (fW0 wI68 wI67)) from by
  dsimp [fW0,wI68,wI67,id,save,keep]
  exact save _).val
def wW69 : Nat := (show Entry (keep (fW0 wI69 wI68)) from by
  dsimp [fW0,wI69,wI68,id,save,keep]
  exact save _).val
def wW96 : Nat := (show Entry (keep (fW0 wI96 0)) from by
  dsimp [fW0,wI96,id,save,keep]
  exact save _).val
def wW97 : Nat := (show Entry (keep (fW0 wI97 wI96)) from by
  dsimp [fW0,wI97,wI96,id,save,keep]
  exact save _).val
def wW98 : Nat := (show Entry (keep (fW0 wI98 wI97)) from by
  dsimp [fW0,wI98,wI97,id,save,keep]
  exact save _).val
def wW99 : Nat := (show Entry (keep (fW0 wI99 wI98)) from by
  dsimp [fW0,wI99,wI98,id,save,keep]
  exact save _).val
def wW100 : Nat := (show Entry (keep (fW0 wI100 wI99)) from by
  dsimp [fW0,wI100,wI99,id,save,keep]
  exact save _).val
def wW101 : Nat := (show Entry (keep (fW0 wI101 wI100)) from by
  dsimp [fW0,wI101,wI100,id,save,keep]
  exact save _).val
def rW : List Nat := [wW0,wW1,wW2,wW3,wW4,wW5,wW6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wW32,wW33,wW34,wW35,wW36,wW37,wW38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wW64,wW65,wW66,wW67,wW68,wW69,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wW96,wW97,wW98,wW99,wW100,wW101,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tW : Segment 33554432 rI m14 rW 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hW : Holds 33554432 128 [m14,m11,m5,m7,m6,m10,m9,m12,m8] rW := stage _ _ (by decide) _ _ _ _ hI tW
#print axioms hW
def fX0 (a b : Nat) := a ||| (a <<< 5) ||| (a <<< 39) ||| (a <<< 150) ||| (a <<< 410) ||| (a <<< 915) ||| (a <<< 1785) ||| (a <<< 3164) ||| (a <<< 5220) ||| (a <<< 8145) ||| (a <<< 12155) ||| (a <<< 17490) ||| (a <<< 24414) ||| (a <<< 33215) ||| (a <<< 44205) ||| (a <<< 57720) ||| (a <<< 74120) ||| (a <<< 93789) ||| (a <<< 117135) ||| (a <<< 144590) ||| (a <<< 176610) ||| (a <<< 213675) ||| (a <<< 256289) ||| (a <<< 304980) ||| (a <<< 360300) ||| (a <<< 422825) ||| (a <<< 493155) ||| (a <<< 571914) ||| (a <<< 659750) ||| (a <<< 757335) ||| (a <<< 865365) ||| (a <<< 984560) ||| (a <<< 1115664) ||| (a <<< 1259445) ||| (a <<< 1416695) ||| (a <<< 1588230) ||| (a <<< 1774890) ||| (a <<< 1977539) ||| (a <<< 2197065) ||| (a <<< 2434380) ||| (a <<< 2690420) ||| (a <<< 2966145) ||| (a <<< 3262539) ||| (a <<< 3580610) ||| (a <<< 3921390) ||| (a <<< 4285935) ||| (a <<< 4675325) ||| (a <<< 5090664) ||| (a <<< 5533080) ||| (a <<< 6003725) ||| (a <<< 6503775) ||| (a <<< 7034430) ||| (a <<< 7596914) ||| (a <<< 8192475) ||| (a <<< 8822385) ||| (a <<< 9487940) ||| (a <<< 10190460) ||| (a <<< 10931289) ||| (a <<< 11711795) ||| (a <<< 12533370) ||| (a <<< 13397430) ||| (a <<< 14305415) ||| (a <<< 15258789) ||| (a <<< 16259040) ||| (a <<< 17307680) ||| (a <<< 18406245) ||| (a <<< 19556295) ||| (a <<< 20759414) ||| (a <<< 22017210) ||| (a <<< 23331315) ||| (a <<< 24703385) ||| (a <<< 26135100) ||| (a <<< 27628164) ||| (a <<< 29184305) ||| (a <<< 30805275) ||| (a <<< 32492850) ||| (b >>> 33554427) ||| (b >>> 33554393) ||| (b >>> 33554282) ||| (b >>> 33554022) ||| (b >>> 33553517) ||| (b >>> 33552647) ||| (b >>> 33551268) ||| (b >>> 33549212) ||| (b >>> 33546287) ||| (b >>> 33542277) ||| (b >>> 33536942) ||| (b >>> 33530018) ||| (b >>> 33521217) ||| (b >>> 33510227) ||| (b >>> 33496712) ||| (b >>> 33480312) ||| (b >>> 33460643) ||| (b >>> 33437297) ||| (b >>> 33409842) ||| (b >>> 33377822) ||| (b >>> 33340757) ||| (b >>> 33298143) ||| (b >>> 33249452) ||| (b >>> 33194132) ||| (b >>> 33131607) ||| (b >>> 33061277) ||| (b >>> 32982518) ||| (b >>> 32894682) ||| (b >>> 32797097) ||| (b >>> 32689067) ||| (b >>> 32569872) ||| (b >>> 32438768) ||| (b >>> 32294987) ||| (b >>> 32137737) ||| (b >>> 31966202) ||| (b >>> 31779542) ||| (b >>> 31576893) ||| (b >>> 31357367) ||| (b >>> 31120052) ||| (b >>> 30864012) ||| (b >>> 30588287) ||| (b >>> 30291893) ||| (b >>> 29973822) ||| (b >>> 29633042) ||| (b >>> 29268497) ||| (b >>> 28879107) ||| (b >>> 28463768) ||| (b >>> 28021352) ||| (b >>> 27550707) ||| (b >>> 27050657) ||| (b >>> 26520002) ||| (b >>> 25957518) ||| (b >>> 25361957) ||| (b >>> 24732047) ||| (b >>> 24066492) ||| (b >>> 23363972) ||| (b >>> 22623143) ||| (b >>> 21842637) ||| (b >>> 21021062) ||| (b >>> 20157002) ||| (b >>> 19249017) ||| (b >>> 18295643) ||| (b >>> 17295392) ||| (b >>> 16246752) ||| (b >>> 15148187) ||| (b >>> 13998137) ||| (b >>> 12795018) ||| (b >>> 11537222) ||| (b >>> 10223117) ||| (b >>> 8851047) ||| (b >>> 7419332) ||| (b >>> 5926268) ||| (b >>> 4370127) ||| (b >>> 2749157) ||| (b >>> 1061582)
def fX1 (a b : Nat) := (a <<< 694398) ||| (a <<< 2520607) ||| (a <<< 4418893) ||| (a <<< 6391128) ||| (a <<< 8439208) ||| (a <<< 10565053) ||| (a <<< 12770607) ||| (a <<< 15057838) ||| (a <<< 17428738) ||| (a <<< 19885323) ||| (a <<< 22429633) ||| (a <<< 25063732) ||| (a <<< 27789708) ||| (a <<< 30609673) ||| (a <<< 33525763) ||| (b >>> 32860034) ||| (b >>> 31033825) ||| (b >>> 29135539) ||| (b >>> 27163304) ||| (b >>> 25115224) ||| (b >>> 22989379) ||| (b >>> 20783825) ||| (b >>> 18496594) ||| (b >>> 16125694) ||| (b >>> 13669109) ||| (b >>> 11124799) ||| (b >>> 8490700) ||| (b >>> 5764724) ||| (b >>> 2944759) ||| (b >>> 28669)
def fX2 (a b : Nat) := (a <<< 2985706) ||| (a <<< 6100550) ||| (a <<< 9318071) ||| (a <<< 12640501) ||| (a <<< 16070096) ||| (a <<< 19609136) ||| (a <<< 23259925) ||| (a <<< 27024791) ||| (a <<< 30906086) ||| (b >>> 30568726) ||| (b >>> 27453882) ||| (b >>> 24236361) ||| (b >>> 20913931) ||| (b >>> 17484336) ||| (b >>> 13945296) ||| (b >>> 10294507) ||| (b >>> 6529641) ||| (b >>> 2648346)
def fX3 (a b : Nat) := (a <<< 1351754) ||| (a <<< 5473059) ||| (a <<< 9717993) ||| (a <<< 14089004) ||| (a <<< 18588564) ||| (a <<< 23219169) ||| (a <<< 27983339) ||| (a <<< 32883618) ||| (b >>> 32202678) ||| (b >>> 28081373) ||| (b >>> 23836439) ||| (b >>> 19465428) ||| (b >>> 14965868) ||| (b >>> 10335263) ||| (b >>> 5571093) ||| (b >>> 670814)
def fX4 (a b : Nat) := (a <<< 4368142) ||| (a <<< 9548367) ||| (a <<< 14872477) ||| (a <<< 20343112) ||| (a <<< 25962936) ||| (a <<< 31734637) ||| (b >>> 29186290) ||| (b >>> 24006065) ||| (b >>> 18681955) ||| (b >>> 13211320) ||| (b >>> 7591496) ||| (b >>> 1819795)
def fX5 (a b : Nat) := (a <<< 4106495) ||| (a <<< 10190110) ||| (a <<< 16433810) ||| (a <<< 22840379) ||| (a <<< 29412625) ||| (b >>> 29447937) ||| (b >>> 23364322) ||| (b >>> 17120622) ||| (b >>> 10714053) ||| (b >>> 4141807)
def fX6 (a b : Nat) := (a <<< 2598948) ||| (a <<< 9511068) ||| (a <<< 16597433) ||| (a <<< 23860947) ||| (a <<< 31304538) ||| (b >>> 30955484) ||| (b >>> 24043364) ||| (b >>> 16956999) ||| (b >>> 9693485) ||| (b >>> 2249894)
def fX7 (a b : Nat) := (a <<< 5376726) ||| (a <<< 13189351) ||| (a <<< 21190981) ||| (a <<< 29384640) ||| (b >>> 28177706) ||| (b >>> 20365081) ||| (b >>> 12363451) ||| (b >>> 4169792)
def fX8 (a b : Nat) := (a <<< 4218944) ||| (a <<< 12805829) ||| (a <<< 21593959) ||| (a <<< 30586454) ||| (b >>> 29335488) ||| (b >>> 20748603) ||| (b >>> 11960473) ||| (b >>> 2967978)
def fX9 (a b : Nat) := (a <<< 6232026) ||| (a <<< 15642707) ||| (a <<< 25267257) ||| (b >>> 27322406) ||| (b >>> 17911725) ||| (b >>> 8287175)
def fX10 (a b : Nat) := (a <<< 1554460) ||| (a <<< 11616420) ||| (a <<< 21901969) ||| (a <<< 32414395) ||| (b >>> 31999972) ||| (b >>> 21938012) ||| (b >>> 11652463) ||| (b >>> 1140037)
def fX11 (a b : Nat) := (a <<< 9602578) ||| (a <<< 20578718) ||| (a <<< 31791743) ||| (b >>> 23951854) ||| (b >>> 12975714) ||| (b >>> 1762689)
def fX12 (a b : Nat) := (a <<< 9690605) ||| (a <<< 21387576) ||| (a <<< 33331656) ||| (b >>> 23863827) ||| (b >>> 12166856) ||| (b >>> 222776)
def fX13 (a b : Nat) := (a <<< 11971869) ||| (a <<< 24420559) ||| (b >>> 21582563) ||| (b >>> 9133873)
def fX14 (a b : Nat) := (a <<< 3572366) ||| (a <<< 16539682) ||| (a <<< 29771627) ||| (b >>> 29982066) ||| (b >>> 17014750) ||| (b >>> 3782805)
def fX15 (a b : Nat) := (a <<< 9717345) ||| (a <<< 23489300) ||| (b >>> 23837087) ||| (b >>> 10065132)
def fX16 (a b : Nat) := (a <<< 3982252) ||| (a <<< 18308713) ||| (a <<< 32917923) ||| (b >>> 29572180) ||| (b >>> 15245719) ||| (b >>> 636509)
def fX17 (a b : Nat) := (a <<< 14259146) ||| (a <<< 29444966) ||| (b >>> 19295286) ||| (b >>> 4109466)
def fX18 (a b : Nat) := (a <<< 11370263) ||| (a <<< 27147669) ||| (b >>> 22184169) ||| (b >>> 6406763)
def fX19 (a b : Nat) := (a <<< 9672112) ||| (a <<< 26056272) ||| (b >>> 23882320) ||| (b >>> 7498160)
def fX20 (a b : Nat) := (a <<< 9195125) ||| (a <<< 26201399) ||| (b >>> 24359307) ||| (b >>> 7353033)
def fX21 (a b : Nat) := (a <<< 9970118) ||| (a <<< 27614058) ||| (b >>> 23584314) ||| (b >>> 5940374)
def fX22 (a b : Nat) := (a <<< 12028291) ||| (a <<< 30325641) ||| (b >>> 21526141) ||| (b >>> 3228791)
def fX23 (a b : Nat) := (a <<< 15401228) ||| (b >>> 18153204)
def fX24 (a b : Nat) := (a <<< 813492) ||| (a <<< 20120897) ||| (b >>> 32740940) ||| (b >>> 13433535)
def fX25 (a b : Nat) := (a <<< 6218635) ||| (a <<< 26219650) ||| (b >>> 27335797) ||| (b >>> 7334782)
def fX26 (a b : Nat) := (a <<< 13019182) ||| (b >>> 20535250)
def fX27 (a b : Nat) := (a <<< 175791) ||| (a <<< 21248061) ||| (b >>> 33378641) ||| (b >>> 12306371)
def fX28 (a b : Nat) := (a <<< 9131304) ||| (a <<< 30938584) ||| (b >>> 24423128) ||| (b >>> 2615848)
def fX29 (a b : Nat) := (a <<< 19565261) ||| (b >>> 13989171)
def fX30 (a b : Nat) := (a <<< 8570015) ||| (a <<< 31511550) ||| (b >>> 24984417) ||| (b >>> 2042882)
def fX31 (a b : Nat) := (a <<< 21285298) ||| (b >>> 12269134)
def fX32 (a b : Nat) := (a <<< 11450011) ||| (b >>> 22104421)
def fX33 (a b : Nat) := (a <<< 2010033) ||| (a <<< 26524164) ||| (b >>> 31544399) ||| (b >>> 7030268)
def fX34 (a b : Nat) := (a <<< 17887932) ||| (b >>> 15666500)
def fX35 (a b : Nat) := (a <<< 9660185) ||| (b >>> 23894247)
def fX36 (a b : Nat) := (a <<< 1845363) ||| (a <<< 28002362) ||| (b >>> 31709069) ||| (b >>> 5552070)
def fX37 (a b : Nat) := (a <<< 21026806) ||| (b >>> 12527626)
def fX38 (a b : Nat) := (a <<< 14477639) ||| (b >>> 19076793)
def fX39 (a b : Nat) := (a <<< 8359397) ||| (b >>> 25195035)
def fX40 (a b : Nat) := (a <<< 2676640) ||| (a <<< 30988384) ||| (b >>> 30877792) ||| (b >>> 2566048)
def fX41 (a b : Nat) := (a <<< 26190373) ||| (b >>> 7364059)
def fX42 (a b : Nat) := (a <<< 21841671) ||| (b >>> 11712761)
def fX43 (a b : Nat) := (a <<< 17946934) ||| (b >>> 15607498)
def fX44 (a b : Nat) := (a <<< 14510842) ||| (b >>> 19043590)
def fX45 (a b : Nat) := (a <<< 11538099) ||| (b >>> 22016333)
def fX46 (a b : Nat) := (a <<< 9033433) ||| (b >>> 24520999)
def fX47 (a b : Nat) := (a <<< 7001596) ||| (b >>> 26552836)
def fX48 (a b : Nat) := (a <<< 5447364) ||| (b >>> 28107068)
def fX49 (a b : Nat) := (a <<< 4375537) ||| (b >>> 29178895)
def fX50 (a b : Nat) := (a <<< 3790939) ||| (b >>> 29763493)
def fX51 (a b : Nat) := (a <<< 3698418) ||| (b >>> 29856014)
def fX52 (a b : Nat) := (a <<< 4102846) ||| (b >>> 29451586)
def fX53 (a b : Nat) := (a <<< 5009119) ||| (b >>> 28545313)
def fX54 (a b : Nat) := (a <<< 6422157) ||| (b >>> 27132275)
def fX55 (a b : Nat) := (a <<< 8346904) ||| (b >>> 25207528)
def fX56 (a b : Nat) := (a <<< 10788328) ||| (b >>> 22766104)
def fX57 (a b : Nat) := (a <<< 13751421) ||| (b >>> 19803011)
def fX58 (a b : Nat) := (a <<< 17241199) ||| (b >>> 16313233)
def fX59 (a b : Nat) := (a <<< 21262702) ||| (b >>> 12291730)
def fX60 (a b : Nat) := (a <<< 25820994) ||| (b >>> 7733438)
def fX61 (a b : Nat) := (a <<< 30921163) ||| (b >>> 2633269)
def fX63 (a b : Nat) := (a <<< 3013889) ||| (b >>> 30540543)
def fX64 (a b : Nat) := (a <<< 9213172) ||| (b >>> 24341260)
def fX65 (a b : Nat) := (a <<< 15969740) ||| (b >>> 17584692)
def fX66 (a b : Nat) := (a <<< 23288777) ||| (b >>> 10265655)
def fX67 (a b : Nat) := (a <<< 31175491) ||| (b >>> 2378941)
def fX69 (a b : Nat) := (a <<< 6080682) ||| (b >>> 27473750)
def fX70 (a b : Nat) := (a <<< 15118470) ||| (b >>> 18435962)
def fX71 (a b : Nat) := (a <<< 24739703) ||| (b >>> 8814729)
def fX73 (a b : Nat) := (a <<< 1395253) ||| (b >>> 32159179)
def fX74 (a b : Nat) := (a <<< 12199312) ||| (b >>> 21355120)
def fX75 (a b : Nat) := (a <<< 23602800) ||| (b >>> 9951632)
def fX77 (a b : Nat) := (a <<< 2056661) ||| (b >>> 31497771)
def fX78 (a b : Nat) := (a <<< 14675159) ||| (b >>> 18879273)
def fX79 (a b : Nat) := (a <<< 27909286) ||| (b >>> 5645146)
def fX81 (a b : Nat) := (a <<< 8210058) ||| (b >>> 25344374)
def fX82 (a b : Nat) := (a <<< 22691811) ||| (b >>> 10862621)
def fX84 (a b : Nat) := (a <<< 4251177) ||| (b >>> 29303255)
def fX85 (a b : Nat) := (a <<< 20002540) ||| (b >>> 13551892)
def fX87 (a b : Nat) := (a <<< 2842580) ||| (b >>> 30711852)
def fX88 (a b : Nat) := (a <<< 19885729) ||| (b >>> 13668703)
def fX90 (a b : Nat) := (a <<< 4028715) ||| (b >>> 29525717)
def fX91 (a b : Nat) := (a <<< 22386018) ||| (b >>> 11168414)
def fX93 (a b : Nat) := (a <<< 7854414) ||| (b >>> 25700018)
def fX94 (a b : Nat) := (a <<< 27548431) ||| (b >>> 6006001)
def fX96 (a b : Nat) := (a <<< 14364893) ||| (b >>> 19189539)
def fX98 (a b : Nat) := (a <<< 1863944) ||| (b >>> 31690488)
def fX99 (a b : Nat) := (a <<< 23605752) ||| (b >>> 9948680)
def fX101 (a b : Nat) := (a <<< 12487213) ||| (b >>> 21067219)
def fX103 (a b : Nat) := (a <<< 2068543) ||| (b >>> 31485889)
def fX104 (a b : Nat) := (a <<< 25909982) ||| (b >>> 7644450)
def fX106 (a b : Nat) := (a <<< 16908498) ||| (b >>> 16645934)
def fX108 (a b : Nat) := (a <<< 8624379) ||| (b >>> 24930053)
def fX110 (a b : Nat) := (a <<< 1063505) ||| (b >>> 32490927)
def fX111 (a b : Nat) := (a <<< 27786212) ||| (b >>> 5768220)
def fX113 (a b : Nat) := (a <<< 21689564) ||| (b >>> 11864868)
def fX115 (a b : Nat) := (a <<< 16333945) ||| (b >>> 17220487)
def fX117 (a b : Nat) := (a <<< 11725331) ||| (b >>> 21829101)
def fX119 (a b : Nat) := (a <<< 7869722) ||| (b >>> 25684710)
def fX121 (a b : Nat) := (a <<< 4773142) ||| (b >>> 28781290)
def fX123 (a b : Nat) := (a <<< 2441639) ||| (b >>> 31112793)
def fX125 (a b : Nat) := (a <<< 881285) ||| (b >>> 32673147)
def fX127 (a b : Nat) := (a <<< 98176) ||| (b >>> 33456256)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX0 : Nat := (show Entry (keep (fX0 wW0 0)) from by
  dsimp [fX0,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX1 : Nat := (show Entry (keep (fX0 wW1 wW0 ||| fX1 wW0 0)) from by
  dsimp [fX0,fX1,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX2 : Nat := (show Entry (keep (fX0 wW2 wW1 ||| fX1 wW1 wW0 ||| fX2 wW0 0)) from by
  dsimp [fX0,fX1,fX2,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX3 : Nat := (show Entry (keep (fX0 wW3 wW2 ||| fX1 wW2 wW1 ||| fX2 wW1 wW0 ||| fX3 wW0 0)) from by
  dsimp [fX0,fX1,fX2,fX3,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX4 : Nat := (show Entry (keep (fX0 wW4 wW3 ||| fX1 wW3 wW2 ||| fX2 wW2 wW1 ||| fX3 wW1 wW0 ||| fX4 wW0 0)) from by
  dsimp [fX0,fX1,fX2,fX3,fX4,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX5 : Nat := (show Entry (keep (fX0 wW5 wW4 ||| fX1 wW4 wW3 ||| fX2 wW3 wW2 ||| fX3 wW2 wW1 ||| fX4 wW1 wW0 ||| fX5 wW0 0)) from by
  dsimp [fX0,fX1,fX2,fX3,fX4,fX5,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX6 : Nat := (show Entry (keep (fX0 wW6 wW5 ||| fX1 wW5 wW4 ||| fX2 wW4 wW3 ||| fX3 wW3 wW2 ||| fX4 wW2 wW1 ||| fX5 wW1 wW0 ||| fX6 wW0 0)) from by
  dsimp [fX0,fX1,fX2,fX3,fX4,fX5,fX6,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX7 : Nat := (show Entry (keep (fX1 wW6 wW5 ||| fX2 wW5 wW4 ||| fX3 wW4 wW3 ||| fX4 wW3 wW2 ||| fX5 wW2 wW1 ||| fX6 wW1 wW0 ||| fX7 wW0 0)) from by
  dsimp [fX1,fX2,fX3,fX4,fX5,fX6,fX7,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX8 : Nat := (show Entry (keep (fX1 0 wW6 ||| fX2 wW6 wW5 ||| fX3 wW5 wW4 ||| fX4 wW4 wW3 ||| fX5 wW3 wW2 ||| fX6 wW2 wW1 ||| fX7 wW1 wW0 ||| fX8 wW0 0)) from by
  dsimp [fX1,fX2,fX3,fX4,fX5,fX6,fX7,fX8,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX9 : Nat := (show Entry (keep (fX3 wW6 wW5 ||| fX4 wW5 wW4 ||| fX5 wW4 wW3 ||| fX6 wW3 wW2 ||| fX7 wW2 wW1 ||| fX8 wW1 wW0 ||| fX9 wW0 0)) from by
  dsimp [fX3,fX4,fX5,fX6,fX7,fX8,fX9,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX10 : Nat := (show Entry (keep (fX3 0 wW6 ||| fX4 wW6 wW5 ||| fX5 wW5 wW4 ||| fX6 wW4 wW3 ||| fX7 wW3 wW2 ||| fX8 wW2 wW1 ||| fX9 wW1 wW0 ||| fX10 wW0 0)) from by
  dsimp [fX10,fX3,fX4,fX5,fX6,fX7,fX8,fX9,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX11 : Nat := (show Entry (keep (fX5 wW6 wW5 ||| fX6 wW5 wW4 ||| fX7 wW4 wW3 ||| fX8 wW3 wW2 ||| fX9 wW2 wW1 ||| fX10 wW1 wW0 ||| fX11 wW0 0)) from by
  dsimp [fX10,fX11,fX5,fX6,fX7,fX8,fX9,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX12 : Nat := (show Entry (keep (fX6 wW6 wW5 ||| fX7 wW5 wW4 ||| fX8 wW4 wW3 ||| fX9 wW3 wW2 ||| fX10 wW2 wW1 ||| fX11 wW1 wW0 ||| fX12 wW0 0)) from by
  dsimp [fX10,fX11,fX12,fX6,fX7,fX8,fX9,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX13 : Nat := (show Entry (keep (fX7 wW6 wW5 ||| fX8 wW5 wW4 ||| fX9 wW4 wW3 ||| fX10 wW3 wW2 ||| fX11 wW2 wW1 ||| fX12 wW1 wW0 ||| fX13 wW0 0)) from by
  dsimp [fX10,fX11,fX12,fX13,fX7,fX8,fX9,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX14 : Nat := (show Entry (keep (fX8 wW6 wW5 ||| fX9 wW5 wW4 ||| fX10 wW4 wW3 ||| fX11 wW3 wW2 ||| fX12 wW2 wW1 ||| fX13 wW1 wW0 ||| fX14 wW0 0)) from by
  dsimp [fX10,fX11,fX12,fX13,fX14,fX8,fX9,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX15 : Nat := (show Entry (keep (fX9 wW6 wW5 ||| fX10 wW5 wW4 ||| fX11 wW4 wW3 ||| fX12 wW3 wW2 ||| fX13 wW2 wW1 ||| fX14 wW1 wW0 ||| fX15 wW0 0)) from by
  dsimp [fX10,fX11,fX12,fX13,fX14,fX15,fX9,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX16 : Nat := (show Entry (keep (fX10 wW6 wW5 ||| fX11 wW5 wW4 ||| fX12 wW4 wW3 ||| fX13 wW3 wW2 ||| fX14 wW2 wW1 ||| fX15 wW1 wW0 ||| fX16 wW0 0)) from by
  dsimp [fX10,fX11,fX12,fX13,fX14,fX15,fX16,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX17 : Nat := (show Entry (keep (fX11 wW6 wW5 ||| fX12 wW5 wW4 ||| fX13 wW4 wW3 ||| fX14 wW3 wW2 ||| fX15 wW2 wW1 ||| fX16 wW1 wW0 ||| fX17 wW0 0)) from by
  dsimp [fX11,fX12,fX13,fX14,fX15,fX16,fX17,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX18 : Nat := (show Entry (keep (fX12 wW6 wW5 ||| fX13 wW5 wW4 ||| fX14 wW4 wW3 ||| fX15 wW3 wW2 ||| fX16 wW2 wW1 ||| fX17 wW1 wW0 ||| fX18 wW0 0)) from by
  dsimp [fX12,fX13,fX14,fX15,fX16,fX17,fX18,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX19 : Nat := (show Entry (keep (fX12 0 wW6 ||| fX13 wW6 wW5 ||| fX14 wW5 wW4 ||| fX15 wW4 wW3 ||| fX16 wW3 wW2 ||| fX17 wW2 wW1 ||| fX18 wW1 wW0 ||| fX19 wW0 0)) from by
  dsimp [fX12,fX13,fX14,fX15,fX16,fX17,fX18,fX19,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX20 : Nat := (show Entry (keep (fX14 wW6 wW5 ||| fX15 wW5 wW4 ||| fX16 wW4 wW3 ||| fX17 wW3 wW2 ||| fX18 wW2 wW1 ||| fX19 wW1 wW0 ||| fX20 wW0 0)) from by
  dsimp [fX14,fX15,fX16,fX17,fX18,fX19,fX20,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX21 : Nat := (show Entry (keep (fX15 wW6 wW5 ||| fX16 wW5 wW4 ||| fX17 wW4 wW3 ||| fX18 wW3 wW2 ||| fX19 wW2 wW1 ||| fX20 wW1 wW0 ||| fX21 wW0 0)) from by
  dsimp [fX15,fX16,fX17,fX18,fX19,fX20,fX21,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX22 : Nat := (show Entry (keep (fX16 wW6 wW5 ||| fX17 wW5 wW4 ||| fX18 wW4 wW3 ||| fX19 wW3 wW2 ||| fX20 wW2 wW1 ||| fX21 wW1 wW0 ||| fX22 wW0 0)) from by
  dsimp [fX16,fX17,fX18,fX19,fX20,fX21,fX22,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX23 : Nat := (show Entry (keep (fX16 0 wW6 ||| fX17 wW6 wW5 ||| fX18 wW5 wW4 ||| fX19 wW4 wW3 ||| fX20 wW3 wW2 ||| fX21 wW2 wW1 ||| fX22 wW1 wW0 ||| fX23 wW0 0)) from by
  dsimp [fX16,fX17,fX18,fX19,fX20,fX21,fX22,fX23,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX24 : Nat := (show Entry (keep (fX18 wW6 wW5 ||| fX19 wW5 wW4 ||| fX20 wW4 wW3 ||| fX21 wW3 wW2 ||| fX22 wW2 wW1 ||| fX23 wW1 wW0 ||| fX24 wW0 0)) from by
  dsimp [fX18,fX19,fX20,fX21,fX22,fX23,fX24,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX25 : Nat := (show Entry (keep (fX19 wW6 wW5 ||| fX20 wW5 wW4 ||| fX21 wW4 wW3 ||| fX22 wW3 wW2 ||| fX23 wW2 wW1 ||| fX24 wW1 wW0 ||| fX25 wW0 0)) from by
  dsimp [fX19,fX20,fX21,fX22,fX23,fX24,fX25,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX26 : Nat := (show Entry (keep (fX20 wW6 wW5 ||| fX21 wW5 wW4 ||| fX22 wW4 wW3 ||| fX23 wW3 wW2 ||| fX24 wW2 wW1 ||| fX25 wW1 wW0 ||| fX26 wW0 0)) from by
  dsimp [fX20,fX21,fX22,fX23,fX24,fX25,fX26,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX27 : Nat := (show Entry (keep (fX21 wW6 wW5 ||| fX22 wW5 wW4 ||| fX23 wW4 wW3 ||| fX24 wW3 wW2 ||| fX25 wW2 wW1 ||| fX26 wW1 wW0 ||| fX27 wW0 0)) from by
  dsimp [fX21,fX22,fX23,fX24,fX25,fX26,fX27,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX28 : Nat := (show Entry (keep (fX22 wW6 wW5 ||| fX23 wW5 wW4 ||| fX24 wW4 wW3 ||| fX25 wW3 wW2 ||| fX26 wW2 wW1 ||| fX27 wW1 wW0 ||| fX28 wW0 0)) from by
  dsimp [fX22,fX23,fX24,fX25,fX26,fX27,fX28,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX29 : Nat := (show Entry (keep (fX23 wW6 wW5 ||| fX24 wW5 wW4 ||| fX25 wW4 wW3 ||| fX26 wW3 wW2 ||| fX27 wW2 wW1 ||| fX28 wW1 wW0 ||| fX29 wW0 0)) from by
  dsimp [fX23,fX24,fX25,fX26,fX27,fX28,fX29,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX30 : Nat := (show Entry (keep (fX24 wW6 wW5 ||| fX25 wW5 wW4 ||| fX26 wW4 wW3 ||| fX27 wW3 wW2 ||| fX28 wW2 wW1 ||| fX29 wW1 wW0 ||| fX30 wW0 0)) from by
  dsimp [fX24,fX25,fX26,fX27,fX28,fX29,fX30,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX31 : Nat := (show Entry (keep (fX25 wW6 wW5 ||| fX26 wW5 wW4 ||| fX27 wW4 wW3 ||| fX28 wW3 wW2 ||| fX29 wW2 wW1 ||| fX30 wW1 wW0 ||| fX31 wW0 0)) from by
  dsimp [fX25,fX26,fX27,fX28,fX29,fX30,fX31,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX32 : Nat := (show Entry (keep (fX0 wW32 0 ||| fX26 wW6 wW5 ||| fX27 wW5 wW4 ||| fX28 wW4 wW3 ||| fX29 wW3 wW2 ||| fX30 wW2 wW1 ||| fX31 wW1 wW0 ||| fX32 wW0 0)) from by
  dsimp [fX0,fX26,fX27,fX28,fX29,fX30,fX31,fX32,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX33 : Nat := (show Entry (keep (fX0 wW33 wW32 ||| fX1 wW32 0 ||| fX27 wW6 wW5 ||| fX28 wW5 wW4 ||| fX29 wW4 wW3 ||| fX30 wW3 wW2 ||| fX31 wW2 wW1 ||| fX32 wW1 wW0 ||| fX33 wW0 0)) from by
  dsimp [fX0,fX1,fX27,fX28,fX29,fX30,fX31,fX32,fX33,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX34 : Nat := (show Entry (keep (fX0 wW34 wW33 ||| fX1 wW33 wW32 ||| fX2 wW32 0 ||| fX28 wW6 wW5 ||| fX29 wW5 wW4 ||| fX30 wW4 wW3 ||| fX31 wW3 wW2 ||| fX32 wW2 wW1 ||| fX33 wW1 wW0 ||| fX34 wW0 0)) from by
  dsimp [fX0,fX1,fX2,fX28,fX29,fX30,fX31,fX32,fX33,fX34,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX35 : Nat := (show Entry (keep (fX0 wW35 wW34 ||| fX1 wW34 wW33 ||| fX2 wW33 wW32 ||| fX3 wW32 0 ||| fX29 wW6 wW5 ||| fX30 wW5 wW4 ||| fX31 wW4 wW3 ||| fX32 wW3 wW2 ||| fX33 wW2 wW1 ||| fX34 wW1 wW0 ||| fX35 wW0 0)) from by
  dsimp [fX0,fX1,fX2,fX29,fX3,fX30,fX31,fX32,fX33,fX34,fX35,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX36 : Nat := (show Entry (keep (fX0 wW36 wW35 ||| fX1 wW35 wW34 ||| fX2 wW34 wW33 ||| fX3 wW33 wW32 ||| fX4 wW32 0 ||| fX30 wW6 wW5 ||| fX31 wW5 wW4 ||| fX32 wW4 wW3 ||| fX33 wW3 wW2 ||| fX34 wW2 wW1 ||| fX35 wW1 wW0 ||| fX36 wW0 0)) from by
  dsimp [fX0,fX1,fX2,fX3,fX30,fX31,fX32,fX33,fX34,fX35,fX36,fX4,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX37 : Nat := (show Entry (keep (fX0 wW37 wW36 ||| fX1 wW36 wW35 ||| fX2 wW35 wW34 ||| fX3 wW34 wW33 ||| fX4 wW33 wW32 ||| fX5 wW32 0 ||| fX31 wW6 wW5 ||| fX32 wW5 wW4 ||| fX33 wW4 wW3 ||| fX34 wW3 wW2 ||| fX35 wW2 wW1 ||| fX36 wW1 wW0 ||| fX37 wW0 0)) from by
  dsimp [fX0,fX1,fX2,fX3,fX31,fX32,fX33,fX34,fX35,fX36,fX37,fX4,fX5,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX38 : Nat := (show Entry (keep (fX0 wW38 wW37 ||| fX1 wW37 wW36 ||| fX2 wW36 wW35 ||| fX3 wW35 wW34 ||| fX4 wW34 wW33 ||| fX5 wW33 wW32 ||| fX6 wW32 0 ||| fX32 wW6 wW5 ||| fX33 wW5 wW4 ||| fX34 wW4 wW3 ||| fX35 wW3 wW2 ||| fX36 wW2 wW1 ||| fX37 wW1 wW0 ||| fX38 wW0 0)) from by
  dsimp [fX0,fX1,fX2,fX3,fX32,fX33,fX34,fX35,fX36,fX37,fX38,fX4,fX5,fX6,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX39 : Nat := (show Entry (keep (fX1 wW38 wW37 ||| fX2 wW37 wW36 ||| fX3 wW36 wW35 ||| fX4 wW35 wW34 ||| fX5 wW34 wW33 ||| fX6 wW33 wW32 ||| fX7 wW32 0 ||| fX33 wW6 wW5 ||| fX34 wW5 wW4 ||| fX35 wW4 wW3 ||| fX36 wW3 wW2 ||| fX37 wW2 wW1 ||| fX38 wW1 wW0 ||| fX39 wW0 0)) from by
  dsimp [fX1,fX2,fX3,fX33,fX34,fX35,fX36,fX37,fX38,fX39,fX4,fX5,fX6,fX7,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX40 : Nat := (show Entry (keep (fX2 wW38 wW37 ||| fX3 wW37 wW36 ||| fX4 wW36 wW35 ||| fX5 wW35 wW34 ||| fX6 wW34 wW33 ||| fX7 wW33 wW32 ||| fX8 wW32 0 ||| fX34 wW6 wW5 ||| fX35 wW5 wW4 ||| fX36 wW4 wW3 ||| fX37 wW3 wW2 ||| fX38 wW2 wW1 ||| fX39 wW1 wW0 ||| fX40 wW0 0)) from by
  dsimp [fX2,fX3,fX34,fX35,fX36,fX37,fX38,fX39,fX4,fX40,fX5,fX6,fX7,fX8,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX41 : Nat := (show Entry (keep (fX3 wW38 wW37 ||| fX4 wW37 wW36 ||| fX5 wW36 wW35 ||| fX6 wW35 wW34 ||| fX7 wW34 wW33 ||| fX8 wW33 wW32 ||| fX9 wW32 0 ||| fX35 wW6 wW5 ||| fX36 wW5 wW4 ||| fX37 wW4 wW3 ||| fX38 wW3 wW2 ||| fX39 wW2 wW1 ||| fX40 wW1 wW0 ||| fX41 wW0 0)) from by
  dsimp [fX3,fX35,fX36,fX37,fX38,fX39,fX4,fX40,fX41,fX5,fX6,fX7,fX8,fX9,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX42 : Nat := (show Entry (keep (fX4 wW38 wW37 ||| fX5 wW37 wW36 ||| fX6 wW36 wW35 ||| fX7 wW35 wW34 ||| fX8 wW34 wW33 ||| fX9 wW33 wW32 ||| fX10 wW32 0 ||| fX36 wW6 wW5 ||| fX37 wW5 wW4 ||| fX38 wW4 wW3 ||| fX39 wW3 wW2 ||| fX40 wW2 wW1 ||| fX41 wW1 wW0 ||| fX42 wW0 0)) from by
  dsimp [fX10,fX36,fX37,fX38,fX39,fX4,fX40,fX41,fX42,fX5,fX6,fX7,fX8,fX9,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX43 : Nat := (show Entry (keep (fX5 wW38 wW37 ||| fX6 wW37 wW36 ||| fX7 wW36 wW35 ||| fX8 wW35 wW34 ||| fX9 wW34 wW33 ||| fX10 wW33 wW32 ||| fX11 wW32 0 ||| fX37 wW6 wW5 ||| fX38 wW5 wW4 ||| fX39 wW4 wW3 ||| fX40 wW3 wW2 ||| fX41 wW2 wW1 ||| fX42 wW1 wW0 ||| fX43 wW0 0)) from by
  dsimp [fX10,fX11,fX37,fX38,fX39,fX40,fX41,fX42,fX43,fX5,fX6,fX7,fX8,fX9,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX44 : Nat := (show Entry (keep (fX6 wW38 wW37 ||| fX7 wW37 wW36 ||| fX8 wW36 wW35 ||| fX9 wW35 wW34 ||| fX10 wW34 wW33 ||| fX11 wW33 wW32 ||| fX12 wW32 0 ||| fX38 wW6 wW5 ||| fX39 wW5 wW4 ||| fX40 wW4 wW3 ||| fX41 wW3 wW2 ||| fX42 wW2 wW1 ||| fX43 wW1 wW0 ||| fX44 wW0 0)) from by
  dsimp [fX10,fX11,fX12,fX38,fX39,fX40,fX41,fX42,fX43,fX44,fX6,fX7,fX8,fX9,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX45 : Nat := (show Entry (keep (fX7 wW38 wW37 ||| fX8 wW37 wW36 ||| fX9 wW36 wW35 ||| fX10 wW35 wW34 ||| fX11 wW34 wW33 ||| fX12 wW33 wW32 ||| fX13 wW32 0 ||| fX39 wW6 wW5 ||| fX40 wW5 wW4 ||| fX41 wW4 wW3 ||| fX42 wW3 wW2 ||| fX43 wW2 wW1 ||| fX44 wW1 wW0 ||| fX45 wW0 0)) from by
  dsimp [fX10,fX11,fX12,fX13,fX39,fX40,fX41,fX42,fX43,fX44,fX45,fX7,fX8,fX9,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX46 : Nat := (show Entry (keep (fX8 wW38 wW37 ||| fX9 wW37 wW36 ||| fX10 wW36 wW35 ||| fX11 wW35 wW34 ||| fX12 wW34 wW33 ||| fX13 wW33 wW32 ||| fX14 wW32 0 ||| fX40 wW6 wW5 ||| fX41 wW5 wW4 ||| fX42 wW4 wW3 ||| fX43 wW3 wW2 ||| fX44 wW2 wW1 ||| fX45 wW1 wW0 ||| fX46 wW0 0)) from by
  dsimp [fX10,fX11,fX12,fX13,fX14,fX40,fX41,fX42,fX43,fX44,fX45,fX46,fX8,fX9,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX47 : Nat := (show Entry (keep (fX9 wW38 wW37 ||| fX10 wW37 wW36 ||| fX11 wW36 wW35 ||| fX12 wW35 wW34 ||| fX13 wW34 wW33 ||| fX14 wW33 wW32 ||| fX15 wW32 0 ||| fX41 wW6 wW5 ||| fX42 wW5 wW4 ||| fX43 wW4 wW3 ||| fX44 wW3 wW2 ||| fX45 wW2 wW1 ||| fX46 wW1 wW0 ||| fX47 wW0 0)) from by
  dsimp [fX10,fX11,fX12,fX13,fX14,fX15,fX41,fX42,fX43,fX44,fX45,fX46,fX47,fX9,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX48 : Nat := (show Entry (keep (fX10 wW38 wW37 ||| fX11 wW37 wW36 ||| fX12 wW36 wW35 ||| fX13 wW35 wW34 ||| fX14 wW34 wW33 ||| fX15 wW33 wW32 ||| fX16 wW32 0 ||| fX42 wW6 wW5 ||| fX43 wW5 wW4 ||| fX44 wW4 wW3 ||| fX45 wW3 wW2 ||| fX46 wW2 wW1 ||| fX47 wW1 wW0 ||| fX48 wW0 0)) from by
  dsimp [fX10,fX11,fX12,fX13,fX14,fX15,fX16,fX42,fX43,fX44,fX45,fX46,fX47,fX48,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX49 : Nat := (show Entry (keep (fX11 wW38 wW37 ||| fX12 wW37 wW36 ||| fX13 wW36 wW35 ||| fX14 wW35 wW34 ||| fX15 wW34 wW33 ||| fX16 wW33 wW32 ||| fX17 wW32 0 ||| fX43 wW6 wW5 ||| fX44 wW5 wW4 ||| fX45 wW4 wW3 ||| fX46 wW3 wW2 ||| fX47 wW2 wW1 ||| fX48 wW1 wW0 ||| fX49 wW0 0)) from by
  dsimp [fX11,fX12,fX13,fX14,fX15,fX16,fX17,fX43,fX44,fX45,fX46,fX47,fX48,fX49,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX50 : Nat := (show Entry (keep (fX12 wW38 wW37 ||| fX13 wW37 wW36 ||| fX14 wW36 wW35 ||| fX15 wW35 wW34 ||| fX16 wW34 wW33 ||| fX17 wW33 wW32 ||| fX18 wW32 0 ||| fX44 wW6 wW5 ||| fX45 wW5 wW4 ||| fX46 wW4 wW3 ||| fX47 wW3 wW2 ||| fX48 wW2 wW1 ||| fX49 wW1 wW0 ||| fX50 wW0 0)) from by
  dsimp [fX12,fX13,fX14,fX15,fX16,fX17,fX18,fX44,fX45,fX46,fX47,fX48,fX49,fX50,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX51 : Nat := (show Entry (keep (fX13 wW38 wW37 ||| fX14 wW37 wW36 ||| fX15 wW36 wW35 ||| fX16 wW35 wW34 ||| fX17 wW34 wW33 ||| fX18 wW33 wW32 ||| fX19 wW32 0 ||| fX45 wW6 wW5 ||| fX46 wW5 wW4 ||| fX47 wW4 wW3 ||| fX48 wW3 wW2 ||| fX49 wW2 wW1 ||| fX50 wW1 wW0 ||| fX51 wW0 0)) from by
  dsimp [fX13,fX14,fX15,fX16,fX17,fX18,fX19,fX45,fX46,fX47,fX48,fX49,fX50,fX51,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX52 : Nat := (show Entry (keep (fX14 wW38 wW37 ||| fX15 wW37 wW36 ||| fX16 wW36 wW35 ||| fX17 wW35 wW34 ||| fX18 wW34 wW33 ||| fX19 wW33 wW32 ||| fX20 wW32 0 ||| fX46 wW6 wW5 ||| fX47 wW5 wW4 ||| fX48 wW4 wW3 ||| fX49 wW3 wW2 ||| fX50 wW2 wW1 ||| fX51 wW1 wW0 ||| fX52 wW0 0)) from by
  dsimp [fX14,fX15,fX16,fX17,fX18,fX19,fX20,fX46,fX47,fX48,fX49,fX50,fX51,fX52,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX53 : Nat := (show Entry (keep (fX15 wW38 wW37 ||| fX16 wW37 wW36 ||| fX17 wW36 wW35 ||| fX18 wW35 wW34 ||| fX19 wW34 wW33 ||| fX20 wW33 wW32 ||| fX21 wW32 0 ||| fX47 wW6 wW5 ||| fX48 wW5 wW4 ||| fX49 wW4 wW3 ||| fX50 wW3 wW2 ||| fX51 wW2 wW1 ||| fX52 wW1 wW0 ||| fX53 wW0 0)) from by
  dsimp [fX15,fX16,fX17,fX18,fX19,fX20,fX21,fX47,fX48,fX49,fX50,fX51,fX52,fX53,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX54 : Nat := (show Entry (keep (fX16 wW38 wW37 ||| fX17 wW37 wW36 ||| fX18 wW36 wW35 ||| fX19 wW35 wW34 ||| fX20 wW34 wW33 ||| fX21 wW33 wW32 ||| fX22 wW32 0 ||| fX48 wW6 wW5 ||| fX49 wW5 wW4 ||| fX50 wW4 wW3 ||| fX51 wW3 wW2 ||| fX52 wW2 wW1 ||| fX53 wW1 wW0 ||| fX54 wW0 0)) from by
  dsimp [fX16,fX17,fX18,fX19,fX20,fX21,fX22,fX48,fX49,fX50,fX51,fX52,fX53,fX54,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX55 : Nat := (show Entry (keep (fX17 wW38 wW37 ||| fX18 wW37 wW36 ||| fX19 wW36 wW35 ||| fX20 wW35 wW34 ||| fX21 wW34 wW33 ||| fX22 wW33 wW32 ||| fX23 wW32 0 ||| fX49 wW6 wW5 ||| fX50 wW5 wW4 ||| fX51 wW4 wW3 ||| fX52 wW3 wW2 ||| fX53 wW2 wW1 ||| fX54 wW1 wW0 ||| fX55 wW0 0)) from by
  dsimp [fX17,fX18,fX19,fX20,fX21,fX22,fX23,fX49,fX50,fX51,fX52,fX53,fX54,fX55,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX56 : Nat := (show Entry (keep (fX18 wW38 wW37 ||| fX19 wW37 wW36 ||| fX20 wW36 wW35 ||| fX21 wW35 wW34 ||| fX22 wW34 wW33 ||| fX23 wW33 wW32 ||| fX24 wW32 0 ||| fX50 wW6 wW5 ||| fX51 wW5 wW4 ||| fX52 wW4 wW3 ||| fX53 wW3 wW2 ||| fX54 wW2 wW1 ||| fX55 wW1 wW0 ||| fX56 wW0 0)) from by
  dsimp [fX18,fX19,fX20,fX21,fX22,fX23,fX24,fX50,fX51,fX52,fX53,fX54,fX55,fX56,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX57 : Nat := (show Entry (keep (fX19 wW38 wW37 ||| fX20 wW37 wW36 ||| fX21 wW36 wW35 ||| fX22 wW35 wW34 ||| fX23 wW34 wW33 ||| fX24 wW33 wW32 ||| fX25 wW32 0 ||| fX51 wW6 wW5 ||| fX52 wW5 wW4 ||| fX53 wW4 wW3 ||| fX54 wW3 wW2 ||| fX55 wW2 wW1 ||| fX56 wW1 wW0 ||| fX57 wW0 0)) from by
  dsimp [fX19,fX20,fX21,fX22,fX23,fX24,fX25,fX51,fX52,fX53,fX54,fX55,fX56,fX57,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX58 : Nat := (show Entry (keep (fX20 wW38 wW37 ||| fX21 wW37 wW36 ||| fX22 wW36 wW35 ||| fX23 wW35 wW34 ||| fX24 wW34 wW33 ||| fX25 wW33 wW32 ||| fX26 wW32 0 ||| fX52 wW6 wW5 ||| fX53 wW5 wW4 ||| fX54 wW4 wW3 ||| fX55 wW3 wW2 ||| fX56 wW2 wW1 ||| fX57 wW1 wW0 ||| fX58 wW0 0)) from by
  dsimp [fX20,fX21,fX22,fX23,fX24,fX25,fX26,fX52,fX53,fX54,fX55,fX56,fX57,fX58,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX59 : Nat := (show Entry (keep (fX21 wW38 wW37 ||| fX22 wW37 wW36 ||| fX23 wW36 wW35 ||| fX24 wW35 wW34 ||| fX25 wW34 wW33 ||| fX26 wW33 wW32 ||| fX27 wW32 0 ||| fX53 wW6 wW5 ||| fX54 wW5 wW4 ||| fX55 wW4 wW3 ||| fX56 wW3 wW2 ||| fX57 wW2 wW1 ||| fX58 wW1 wW0 ||| fX59 wW0 0)) from by
  dsimp [fX21,fX22,fX23,fX24,fX25,fX26,fX27,fX53,fX54,fX55,fX56,fX57,fX58,fX59,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX60 : Nat := (show Entry (keep (fX22 wW38 wW37 ||| fX23 wW37 wW36 ||| fX24 wW36 wW35 ||| fX25 wW35 wW34 ||| fX26 wW34 wW33 ||| fX27 wW33 wW32 ||| fX28 wW32 0 ||| fX54 wW6 wW5 ||| fX55 wW5 wW4 ||| fX56 wW4 wW3 ||| fX57 wW3 wW2 ||| fX58 wW2 wW1 ||| fX59 wW1 wW0 ||| fX60 wW0 0)) from by
  dsimp [fX22,fX23,fX24,fX25,fX26,fX27,fX28,fX54,fX55,fX56,fX57,fX58,fX59,fX60,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX61 : Nat := (show Entry (keep (fX23 wW38 wW37 ||| fX24 wW37 wW36 ||| fX25 wW36 wW35 ||| fX26 wW35 wW34 ||| fX27 wW34 wW33 ||| fX28 wW33 wW32 ||| fX29 wW32 0 ||| fX55 wW6 wW5 ||| fX56 wW5 wW4 ||| fX57 wW4 wW3 ||| fX58 wW3 wW2 ||| fX59 wW2 wW1 ||| fX60 wW1 wW0 ||| fX61 wW0 0)) from by
  dsimp [fX23,fX24,fX25,fX26,fX27,fX28,fX29,fX55,fX56,fX57,fX58,fX59,fX60,fX61,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX62 : Nat := (show Entry (keep (fX24 wW38 wW37 ||| fX25 wW37 wW36 ||| fX26 wW36 wW35 ||| fX27 wW35 wW34 ||| fX28 wW34 wW33 ||| fX29 wW33 wW32 ||| fX30 wW32 0 ||| fX56 wW6 wW5 ||| fX57 wW5 wW4 ||| fX58 wW4 wW3 ||| fX59 wW3 wW2 ||| fX60 wW2 wW1 ||| fX61 wW1 wW0)) from by
  dsimp [fX24,fX25,fX26,fX27,fX28,fX29,fX30,fX56,fX57,fX58,fX59,fX60,fX61,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX63 : Nat := (show Entry (keep (fX25 wW38 wW37 ||| fX26 wW37 wW36 ||| fX27 wW36 wW35 ||| fX28 wW35 wW34 ||| fX29 wW34 wW33 ||| fX30 wW33 wW32 ||| fX31 wW32 0 ||| fX57 wW6 wW5 ||| fX58 wW5 wW4 ||| fX59 wW4 wW3 ||| fX60 wW3 wW2 ||| fX61 wW2 wW1 ||| fX63 wW0 0)) from by
  dsimp [fX25,fX26,fX27,fX28,fX29,fX30,fX31,fX57,fX58,fX59,fX60,fX61,fX63,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX64 : Nat := (show Entry (keep (fX0 wW64 0 ||| fX26 wW38 wW37 ||| fX27 wW37 wW36 ||| fX28 wW36 wW35 ||| fX29 wW35 wW34 ||| fX30 wW34 wW33 ||| fX31 wW33 wW32 ||| fX32 wW32 0 ||| fX58 wW6 wW5 ||| fX59 wW5 wW4 ||| fX60 wW4 wW3 ||| fX61 wW3 wW2 ||| fX63 wW1 wW0 ||| fX64 wW0 0)) from by
  dsimp [fX0,fX26,fX27,fX28,fX29,fX30,fX31,fX32,fX58,fX59,fX60,fX61,fX63,fX64,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX65 : Nat := (show Entry (keep (fX0 wW65 wW64 ||| fX1 wW64 0 ||| fX27 wW38 wW37 ||| fX28 wW37 wW36 ||| fX29 wW36 wW35 ||| fX30 wW35 wW34 ||| fX31 wW34 wW33 ||| fX32 wW33 wW32 ||| fX33 wW32 0 ||| fX59 wW6 wW5 ||| fX60 wW5 wW4 ||| fX61 wW4 wW3 ||| fX63 wW2 wW1 ||| fX64 wW1 wW0 ||| fX65 wW0 0)) from by
  dsimp [fX0,fX1,fX27,fX28,fX29,fX30,fX31,fX32,fX33,fX59,fX60,fX61,fX63,fX64,fX65,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX66 : Nat := (show Entry (keep (fX0 wW66 wW65 ||| fX1 wW65 wW64 ||| fX2 wW64 0 ||| fX28 wW38 wW37 ||| fX29 wW37 wW36 ||| fX30 wW36 wW35 ||| fX31 wW35 wW34 ||| fX32 wW34 wW33 ||| fX33 wW33 wW32 ||| fX34 wW32 0 ||| fX60 wW6 wW5 ||| fX61 wW5 wW4 ||| fX63 wW3 wW2 ||| fX64 wW2 wW1 ||| fX65 wW1 wW0 ||| fX66 wW0 0)) from by
  dsimp [fX0,fX1,fX2,fX28,fX29,fX30,fX31,fX32,fX33,fX34,fX60,fX61,fX63,fX64,fX65,fX66,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX67 : Nat := (show Entry (keep (fX0 wW67 wW66 ||| fX1 wW66 wW65 ||| fX2 wW65 wW64 ||| fX3 wW64 0 ||| fX29 wW38 wW37 ||| fX30 wW37 wW36 ||| fX31 wW36 wW35 ||| fX32 wW35 wW34 ||| fX33 wW34 wW33 ||| fX34 wW33 wW32 ||| fX35 wW32 0 ||| fX61 wW6 wW5 ||| fX63 wW4 wW3 ||| fX64 wW3 wW2 ||| fX65 wW2 wW1 ||| fX66 wW1 wW0 ||| fX67 wW0 0)) from by
  dsimp [fX0,fX1,fX2,fX29,fX3,fX30,fX31,fX32,fX33,fX34,fX35,fX61,fX63,fX64,fX65,fX66,fX67,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX68 : Nat := (show Entry (keep (fX0 wW68 wW67 ||| fX1 wW67 wW66 ||| fX2 wW66 wW65 ||| fX3 wW65 wW64 ||| fX4 wW64 0 ||| fX30 wW38 wW37 ||| fX31 wW37 wW36 ||| fX32 wW36 wW35 ||| fX33 wW35 wW34 ||| fX34 wW34 wW33 ||| fX35 wW33 wW32 ||| fX36 wW32 0 ||| fX63 wW5 wW4 ||| fX64 wW4 wW3 ||| fX65 wW3 wW2 ||| fX66 wW2 wW1 ||| fX67 wW1 wW0)) from by
  dsimp [fX0,fX1,fX2,fX3,fX30,fX31,fX32,fX33,fX34,fX35,fX36,fX4,fX63,fX64,fX65,fX66,fX67,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX69 : Nat := (show Entry (keep (fX0 wW69 wW68 ||| fX1 wW68 wW67 ||| fX2 wW67 wW66 ||| fX3 wW66 wW65 ||| fX4 wW65 wW64 ||| fX5 wW64 0 ||| fX31 wW38 wW37 ||| fX32 wW37 wW36 ||| fX33 wW36 wW35 ||| fX34 wW35 wW34 ||| fX35 wW34 wW33 ||| fX36 wW33 wW32 ||| fX37 wW32 0 ||| fX63 wW6 wW5 ||| fX64 wW5 wW4 ||| fX65 wW4 wW3 ||| fX66 wW3 wW2 ||| fX67 wW2 wW1 ||| fX69 wW0 0)) from by
  dsimp [fX0,fX1,fX2,fX3,fX31,fX32,fX33,fX34,fX35,fX36,fX37,fX4,fX5,fX63,fX64,fX65,fX66,fX67,fX69,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX70 : Nat := (show Entry (keep (fX0 0 wW69 ||| fX1 wW69 wW68 ||| fX2 wW68 wW67 ||| fX3 wW67 wW66 ||| fX4 wW66 wW65 ||| fX5 wW65 wW64 ||| fX6 wW64 0 ||| fX32 wW38 wW37 ||| fX33 wW37 wW36 ||| fX34 wW36 wW35 ||| fX35 wW35 wW34 ||| fX36 wW34 wW33 ||| fX37 wW33 wW32 ||| fX38 wW32 0 ||| fX64 wW6 wW5 ||| fX65 wW5 wW4 ||| fX66 wW4 wW3 ||| fX67 wW3 wW2 ||| fX69 wW1 wW0 ||| fX70 wW0 0)) from by
  dsimp [fX0,fX1,fX2,fX3,fX32,fX33,fX34,fX35,fX36,fX37,fX38,fX4,fX5,fX6,fX64,fX65,fX66,fX67,fX69,fX70,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX71 : Nat := (show Entry (keep (fX1 0 wW69 ||| fX2 wW69 wW68 ||| fX3 wW68 wW67 ||| fX4 wW67 wW66 ||| fX5 wW66 wW65 ||| fX6 wW65 wW64 ||| fX7 wW64 0 ||| fX33 wW38 wW37 ||| fX34 wW37 wW36 ||| fX35 wW36 wW35 ||| fX36 wW35 wW34 ||| fX37 wW34 wW33 ||| fX38 wW33 wW32 ||| fX39 wW32 0 ||| fX65 wW6 wW5 ||| fX66 wW5 wW4 ||| fX67 wW4 wW3 ||| fX69 wW2 wW1 ||| fX70 wW1 wW0 ||| fX71 wW0 0)) from by
  dsimp [fX1,fX2,fX3,fX33,fX34,fX35,fX36,fX37,fX38,fX39,fX4,fX5,fX6,fX65,fX66,fX67,fX69,fX7,fX70,fX71,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX72 : Nat := (show Entry (keep (fX2 0 wW69 ||| fX3 wW69 wW68 ||| fX4 wW68 wW67 ||| fX5 wW67 wW66 ||| fX6 wW66 wW65 ||| fX7 wW65 wW64 ||| fX8 wW64 0 ||| fX34 wW38 wW37 ||| fX35 wW37 wW36 ||| fX36 wW36 wW35 ||| fX37 wW35 wW34 ||| fX38 wW34 wW33 ||| fX39 wW33 wW32 ||| fX40 wW32 0 ||| fX66 wW6 wW5 ||| fX67 wW5 wW4 ||| fX69 wW3 wW2 ||| fX70 wW2 wW1 ||| fX71 wW1 wW0)) from by
  dsimp [fX2,fX3,fX34,fX35,fX36,fX37,fX38,fX39,fX4,fX40,fX5,fX6,fX66,fX67,fX69,fX7,fX70,fX71,fX8,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX73 : Nat := (show Entry (keep (fX3 0 wW69 ||| fX4 wW69 wW68 ||| fX5 wW68 wW67 ||| fX6 wW67 wW66 ||| fX7 wW66 wW65 ||| fX8 wW65 wW64 ||| fX9 wW64 0 ||| fX35 wW38 wW37 ||| fX36 wW37 wW36 ||| fX37 wW36 wW35 ||| fX38 wW35 wW34 ||| fX39 wW34 wW33 ||| fX40 wW33 wW32 ||| fX41 wW32 0 ||| fX67 wW6 wW5 ||| fX69 wW4 wW3 ||| fX70 wW3 wW2 ||| fX71 wW2 wW1 ||| fX73 wW0 0)) from by
  dsimp [fX3,fX35,fX36,fX37,fX38,fX39,fX4,fX40,fX41,fX5,fX6,fX67,fX69,fX7,fX70,fX71,fX73,fX8,fX9,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX74 : Nat := (show Entry (keep (fX4 0 wW69 ||| fX5 wW69 wW68 ||| fX6 wW68 wW67 ||| fX7 wW67 wW66 ||| fX8 wW66 wW65 ||| fX9 wW65 wW64 ||| fX10 wW64 0 ||| fX36 wW38 wW37 ||| fX37 wW37 wW36 ||| fX38 wW36 wW35 ||| fX39 wW35 wW34 ||| fX40 wW34 wW33 ||| fX41 wW33 wW32 ||| fX42 wW32 0 ||| fX69 wW5 wW4 ||| fX70 wW4 wW3 ||| fX71 wW3 wW2 ||| fX73 wW1 wW0 ||| fX74 wW0 0)) from by
  dsimp [fX10,fX36,fX37,fX38,fX39,fX4,fX40,fX41,fX42,fX5,fX6,fX69,fX7,fX70,fX71,fX73,fX74,fX8,fX9,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX75 : Nat := (show Entry (keep (fX5 0 wW69 ||| fX6 wW69 wW68 ||| fX7 wW68 wW67 ||| fX8 wW67 wW66 ||| fX9 wW66 wW65 ||| fX10 wW65 wW64 ||| fX11 wW64 0 ||| fX37 wW38 wW37 ||| fX38 wW37 wW36 ||| fX39 wW36 wW35 ||| fX40 wW35 wW34 ||| fX41 wW34 wW33 ||| fX42 wW33 wW32 ||| fX43 wW32 0 ||| fX69 wW6 wW5 ||| fX70 wW5 wW4 ||| fX71 wW4 wW3 ||| fX73 wW2 wW1 ||| fX74 wW1 wW0 ||| fX75 wW0 0)) from by
  dsimp [fX10,fX11,fX37,fX38,fX39,fX40,fX41,fX42,fX43,fX5,fX6,fX69,fX7,fX70,fX71,fX73,fX74,fX75,fX8,fX9,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX76 : Nat := (show Entry (keep (fX6 0 wW69 ||| fX7 wW69 wW68 ||| fX8 wW68 wW67 ||| fX9 wW67 wW66 ||| fX10 wW66 wW65 ||| fX11 wW65 wW64 ||| fX12 wW64 0 ||| fX38 wW38 wW37 ||| fX39 wW37 wW36 ||| fX40 wW36 wW35 ||| fX41 wW35 wW34 ||| fX42 wW34 wW33 ||| fX43 wW33 wW32 ||| fX44 wW32 0 ||| fX70 wW6 wW5 ||| fX71 wW5 wW4 ||| fX73 wW3 wW2 ||| fX74 wW2 wW1 ||| fX75 wW1 wW0)) from by
  dsimp [fX10,fX11,fX12,fX38,fX39,fX40,fX41,fX42,fX43,fX44,fX6,fX7,fX70,fX71,fX73,fX74,fX75,fX8,fX9,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX77 : Nat := (show Entry (keep (fX7 0 wW69 ||| fX8 wW69 wW68 ||| fX9 wW68 wW67 ||| fX10 wW67 wW66 ||| fX11 wW66 wW65 ||| fX12 wW65 wW64 ||| fX13 wW64 0 ||| fX39 wW38 wW37 ||| fX40 wW37 wW36 ||| fX41 wW36 wW35 ||| fX42 wW35 wW34 ||| fX43 wW34 wW33 ||| fX44 wW33 wW32 ||| fX45 wW32 0 ||| fX71 wW6 wW5 ||| fX73 wW4 wW3 ||| fX74 wW3 wW2 ||| fX75 wW2 wW1 ||| fX77 wW0 0)) from by
  dsimp [fX10,fX11,fX12,fX13,fX39,fX40,fX41,fX42,fX43,fX44,fX45,fX7,fX71,fX73,fX74,fX75,fX77,fX8,fX9,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX78 : Nat := (show Entry (keep (fX8 0 wW69 ||| fX9 wW69 wW68 ||| fX10 wW68 wW67 ||| fX11 wW67 wW66 ||| fX12 wW66 wW65 ||| fX13 wW65 wW64 ||| fX14 wW64 0 ||| fX40 wW38 wW37 ||| fX41 wW37 wW36 ||| fX42 wW36 wW35 ||| fX43 wW35 wW34 ||| fX44 wW34 wW33 ||| fX45 wW33 wW32 ||| fX46 wW32 0 ||| fX73 wW5 wW4 ||| fX74 wW4 wW3 ||| fX75 wW3 wW2 ||| fX77 wW1 wW0 ||| fX78 wW0 0)) from by
  dsimp [fX10,fX11,fX12,fX13,fX14,fX40,fX41,fX42,fX43,fX44,fX45,fX46,fX73,fX74,fX75,fX77,fX78,fX8,fX9,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX79 : Nat := (show Entry (keep (fX9 0 wW69 ||| fX10 wW69 wW68 ||| fX11 wW68 wW67 ||| fX12 wW67 wW66 ||| fX13 wW66 wW65 ||| fX14 wW65 wW64 ||| fX15 wW64 0 ||| fX41 wW38 wW37 ||| fX42 wW37 wW36 ||| fX43 wW36 wW35 ||| fX44 wW35 wW34 ||| fX45 wW34 wW33 ||| fX46 wW33 wW32 ||| fX47 wW32 0 ||| fX73 wW6 wW5 ||| fX74 wW5 wW4 ||| fX75 wW4 wW3 ||| fX77 wW2 wW1 ||| fX78 wW1 wW0 ||| fX79 wW0 0)) from by
  dsimp [fX10,fX11,fX12,fX13,fX14,fX15,fX41,fX42,fX43,fX44,fX45,fX46,fX47,fX73,fX74,fX75,fX77,fX78,fX79,fX9,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX80 : Nat := (show Entry (keep (fX10 0 wW69 ||| fX11 wW69 wW68 ||| fX12 wW68 wW67 ||| fX13 wW67 wW66 ||| fX14 wW66 wW65 ||| fX15 wW65 wW64 ||| fX16 wW64 0 ||| fX42 wW38 wW37 ||| fX43 wW37 wW36 ||| fX44 wW36 wW35 ||| fX45 wW35 wW34 ||| fX46 wW34 wW33 ||| fX47 wW33 wW32 ||| fX48 wW32 0 ||| fX74 wW6 wW5 ||| fX75 wW5 wW4 ||| fX77 wW3 wW2 ||| fX78 wW2 wW1 ||| fX79 wW1 wW0)) from by
  dsimp [fX10,fX11,fX12,fX13,fX14,fX15,fX16,fX42,fX43,fX44,fX45,fX46,fX47,fX48,fX74,fX75,fX77,fX78,fX79,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX81 : Nat := (show Entry (keep (fX11 0 wW69 ||| fX12 wW69 wW68 ||| fX13 wW68 wW67 ||| fX14 wW67 wW66 ||| fX15 wW66 wW65 ||| fX16 wW65 wW64 ||| fX17 wW64 0 ||| fX43 wW38 wW37 ||| fX44 wW37 wW36 ||| fX45 wW36 wW35 ||| fX46 wW35 wW34 ||| fX47 wW34 wW33 ||| fX48 wW33 wW32 ||| fX49 wW32 0 ||| fX75 wW6 wW5 ||| fX77 wW4 wW3 ||| fX78 wW3 wW2 ||| fX79 wW2 wW1 ||| fX81 wW0 0)) from by
  dsimp [fX11,fX12,fX13,fX14,fX15,fX16,fX17,fX43,fX44,fX45,fX46,fX47,fX48,fX49,fX75,fX77,fX78,fX79,fX81,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX82 : Nat := (show Entry (keep (fX12 0 wW69 ||| fX13 wW69 wW68 ||| fX14 wW68 wW67 ||| fX15 wW67 wW66 ||| fX16 wW66 wW65 ||| fX17 wW65 wW64 ||| fX18 wW64 0 ||| fX44 wW38 wW37 ||| fX45 wW37 wW36 ||| fX46 wW36 wW35 ||| fX47 wW35 wW34 ||| fX48 wW34 wW33 ||| fX49 wW33 wW32 ||| fX50 wW32 0 ||| fX77 wW5 wW4 ||| fX78 wW4 wW3 ||| fX79 wW3 wW2 ||| fX81 wW1 wW0 ||| fX82 wW0 0)) from by
  dsimp [fX12,fX13,fX14,fX15,fX16,fX17,fX18,fX44,fX45,fX46,fX47,fX48,fX49,fX50,fX77,fX78,fX79,fX81,fX82,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX83 : Nat := (show Entry (keep (fX13 0 wW69 ||| fX14 wW69 wW68 ||| fX15 wW68 wW67 ||| fX16 wW67 wW66 ||| fX17 wW66 wW65 ||| fX18 wW65 wW64 ||| fX19 wW64 0 ||| fX45 wW38 wW37 ||| fX46 wW37 wW36 ||| fX47 wW36 wW35 ||| fX48 wW35 wW34 ||| fX49 wW34 wW33 ||| fX50 wW33 wW32 ||| fX51 wW32 0 ||| fX77 wW6 wW5 ||| fX78 wW5 wW4 ||| fX79 wW4 wW3 ||| fX81 wW2 wW1 ||| fX82 wW1 wW0)) from by
  dsimp [fX13,fX14,fX15,fX16,fX17,fX18,fX19,fX45,fX46,fX47,fX48,fX49,fX50,fX51,fX77,fX78,fX79,fX81,fX82,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX84 : Nat := (show Entry (keep (fX14 0 wW69 ||| fX15 wW69 wW68 ||| fX16 wW68 wW67 ||| fX17 wW67 wW66 ||| fX18 wW66 wW65 ||| fX19 wW65 wW64 ||| fX20 wW64 0 ||| fX46 wW38 wW37 ||| fX47 wW37 wW36 ||| fX48 wW36 wW35 ||| fX49 wW35 wW34 ||| fX50 wW34 wW33 ||| fX51 wW33 wW32 ||| fX52 wW32 0 ||| fX78 wW6 wW5 ||| fX79 wW5 wW4 ||| fX81 wW3 wW2 ||| fX82 wW2 wW1 ||| fX84 wW0 0)) from by
  dsimp [fX14,fX15,fX16,fX17,fX18,fX19,fX20,fX46,fX47,fX48,fX49,fX50,fX51,fX52,fX78,fX79,fX81,fX82,fX84,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX85 : Nat := (show Entry (keep (fX15 0 wW69 ||| fX16 wW69 wW68 ||| fX17 wW68 wW67 ||| fX18 wW67 wW66 ||| fX19 wW66 wW65 ||| fX20 wW65 wW64 ||| fX21 wW64 0 ||| fX47 wW38 wW37 ||| fX48 wW37 wW36 ||| fX49 wW36 wW35 ||| fX50 wW35 wW34 ||| fX51 wW34 wW33 ||| fX52 wW33 wW32 ||| fX53 wW32 0 ||| fX79 wW6 wW5 ||| fX81 wW4 wW3 ||| fX82 wW3 wW2 ||| fX84 wW1 wW0 ||| fX85 wW0 0)) from by
  dsimp [fX15,fX16,fX17,fX18,fX19,fX20,fX21,fX47,fX48,fX49,fX50,fX51,fX52,fX53,fX79,fX81,fX82,fX84,fX85,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX86 : Nat := (show Entry (keep (fX16 0 wW69 ||| fX17 wW69 wW68 ||| fX18 wW68 wW67 ||| fX19 wW67 wW66 ||| fX20 wW66 wW65 ||| fX21 wW65 wW64 ||| fX22 wW64 0 ||| fX48 wW38 wW37 ||| fX49 wW37 wW36 ||| fX50 wW36 wW35 ||| fX51 wW35 wW34 ||| fX52 wW34 wW33 ||| fX53 wW33 wW32 ||| fX54 wW32 0 ||| fX81 wW5 wW4 ||| fX82 wW4 wW3 ||| fX84 wW2 wW1 ||| fX85 wW1 wW0)) from by
  dsimp [fX16,fX17,fX18,fX19,fX20,fX21,fX22,fX48,fX49,fX50,fX51,fX52,fX53,fX54,fX81,fX82,fX84,fX85,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX87 : Nat := (show Entry (keep (fX17 0 wW69 ||| fX18 wW69 wW68 ||| fX19 wW68 wW67 ||| fX20 wW67 wW66 ||| fX21 wW66 wW65 ||| fX22 wW65 wW64 ||| fX23 wW64 0 ||| fX49 wW38 wW37 ||| fX50 wW37 wW36 ||| fX51 wW36 wW35 ||| fX52 wW35 wW34 ||| fX53 wW34 wW33 ||| fX54 wW33 wW32 ||| fX55 wW32 0 ||| fX81 wW6 wW5 ||| fX82 wW5 wW4 ||| fX84 wW3 wW2 ||| fX85 wW2 wW1 ||| fX87 wW0 0)) from by
  dsimp [fX17,fX18,fX19,fX20,fX21,fX22,fX23,fX49,fX50,fX51,fX52,fX53,fX54,fX55,fX81,fX82,fX84,fX85,fX87,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX88 : Nat := (show Entry (keep (fX18 0 wW69 ||| fX19 wW69 wW68 ||| fX20 wW68 wW67 ||| fX21 wW67 wW66 ||| fX22 wW66 wW65 ||| fX23 wW65 wW64 ||| fX24 wW64 0 ||| fX50 wW38 wW37 ||| fX51 wW37 wW36 ||| fX52 wW36 wW35 ||| fX53 wW35 wW34 ||| fX54 wW34 wW33 ||| fX55 wW33 wW32 ||| fX56 wW32 0 ||| fX82 wW6 wW5 ||| fX84 wW4 wW3 ||| fX85 wW3 wW2 ||| fX87 wW1 wW0 ||| fX88 wW0 0)) from by
  dsimp [fX18,fX19,fX20,fX21,fX22,fX23,fX24,fX50,fX51,fX52,fX53,fX54,fX55,fX56,fX82,fX84,fX85,fX87,fX88,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX89 : Nat := (show Entry (keep (fX19 0 wW69 ||| fX20 wW69 wW68 ||| fX21 wW68 wW67 ||| fX22 wW67 wW66 ||| fX23 wW66 wW65 ||| fX24 wW65 wW64 ||| fX25 wW64 0 ||| fX51 wW38 wW37 ||| fX52 wW37 wW36 ||| fX53 wW36 wW35 ||| fX54 wW35 wW34 ||| fX55 wW34 wW33 ||| fX56 wW33 wW32 ||| fX57 wW32 0 ||| fX84 wW5 wW4 ||| fX85 wW4 wW3 ||| fX87 wW2 wW1 ||| fX88 wW1 wW0)) from by
  dsimp [fX19,fX20,fX21,fX22,fX23,fX24,fX25,fX51,fX52,fX53,fX54,fX55,fX56,fX57,fX84,fX85,fX87,fX88,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX90 : Nat := (show Entry (keep (fX20 0 wW69 ||| fX21 wW69 wW68 ||| fX22 wW68 wW67 ||| fX23 wW67 wW66 ||| fX24 wW66 wW65 ||| fX25 wW65 wW64 ||| fX26 wW64 0 ||| fX52 wW38 wW37 ||| fX53 wW37 wW36 ||| fX54 wW36 wW35 ||| fX55 wW35 wW34 ||| fX56 wW34 wW33 ||| fX57 wW33 wW32 ||| fX58 wW32 0 ||| fX84 wW6 wW5 ||| fX85 wW5 wW4 ||| fX87 wW3 wW2 ||| fX88 wW2 wW1 ||| fX90 wW0 0)) from by
  dsimp [fX20,fX21,fX22,fX23,fX24,fX25,fX26,fX52,fX53,fX54,fX55,fX56,fX57,fX58,fX84,fX85,fX87,fX88,fX90,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX91 : Nat := (show Entry (keep (fX21 0 wW69 ||| fX22 wW69 wW68 ||| fX23 wW68 wW67 ||| fX24 wW67 wW66 ||| fX25 wW66 wW65 ||| fX26 wW65 wW64 ||| fX27 wW64 0 ||| fX53 wW38 wW37 ||| fX54 wW37 wW36 ||| fX55 wW36 wW35 ||| fX56 wW35 wW34 ||| fX57 wW34 wW33 ||| fX58 wW33 wW32 ||| fX59 wW32 0 ||| fX85 wW6 wW5 ||| fX87 wW4 wW3 ||| fX88 wW3 wW2 ||| fX90 wW1 wW0 ||| fX91 wW0 0)) from by
  dsimp [fX21,fX22,fX23,fX24,fX25,fX26,fX27,fX53,fX54,fX55,fX56,fX57,fX58,fX59,fX85,fX87,fX88,fX90,fX91,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX92 : Nat := (show Entry (keep (fX22 0 wW69 ||| fX23 wW69 wW68 ||| fX24 wW68 wW67 ||| fX25 wW67 wW66 ||| fX26 wW66 wW65 ||| fX27 wW65 wW64 ||| fX28 wW64 0 ||| fX54 wW38 wW37 ||| fX55 wW37 wW36 ||| fX56 wW36 wW35 ||| fX57 wW35 wW34 ||| fX58 wW34 wW33 ||| fX59 wW33 wW32 ||| fX60 wW32 0 ||| fX87 wW5 wW4 ||| fX88 wW4 wW3 ||| fX90 wW2 wW1 ||| fX91 wW1 wW0)) from by
  dsimp [fX22,fX23,fX24,fX25,fX26,fX27,fX28,fX54,fX55,fX56,fX57,fX58,fX59,fX60,fX87,fX88,fX90,fX91,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX93 : Nat := (show Entry (keep (fX24 wW69 wW68 ||| fX25 wW68 wW67 ||| fX26 wW67 wW66 ||| fX27 wW66 wW65 ||| fX28 wW65 wW64 ||| fX29 wW64 0 ||| fX55 wW38 wW37 ||| fX56 wW37 wW36 ||| fX57 wW36 wW35 ||| fX58 wW35 wW34 ||| fX59 wW34 wW33 ||| fX60 wW33 wW32 ||| fX61 wW32 0 ||| fX87 wW6 wW5 ||| fX88 wW5 wW4 ||| fX90 wW3 wW2 ||| fX91 wW2 wW1 ||| fX93 wW0 0)) from by
  dsimp [fX24,fX25,fX26,fX27,fX28,fX29,fX55,fX56,fX57,fX58,fX59,fX60,fX61,fX87,fX88,fX90,fX91,fX93,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX94 : Nat := (show Entry (keep (fX24 0 wW69 ||| fX25 wW69 wW68 ||| fX26 wW68 wW67 ||| fX27 wW67 wW66 ||| fX28 wW66 wW65 ||| fX29 wW65 wW64 ||| fX30 wW64 0 ||| fX56 wW38 wW37 ||| fX57 wW37 wW36 ||| fX58 wW36 wW35 ||| fX59 wW35 wW34 ||| fX60 wW34 wW33 ||| fX61 wW33 wW32 ||| fX88 wW6 wW5 ||| fX90 wW4 wW3 ||| fX91 wW3 wW2 ||| fX93 wW1 wW0 ||| fX94 wW0 0)) from by
  dsimp [fX24,fX25,fX26,fX27,fX28,fX29,fX30,fX56,fX57,fX58,fX59,fX60,fX61,fX88,fX90,fX91,fX93,fX94,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX95 : Nat := (show Entry (keep (fX25 0 wW69 ||| fX26 wW69 wW68 ||| fX27 wW68 wW67 ||| fX28 wW67 wW66 ||| fX29 wW66 wW65 ||| fX30 wW65 wW64 ||| fX31 wW64 0 ||| fX57 wW38 wW37 ||| fX58 wW37 wW36 ||| fX59 wW36 wW35 ||| fX60 wW35 wW34 ||| fX61 wW34 wW33 ||| fX63 wW32 0 ||| fX90 wW5 wW4 ||| fX91 wW4 wW3 ||| fX93 wW2 wW1 ||| fX94 wW1 wW0)) from by
  dsimp [fX25,fX26,fX27,fX28,fX29,fX30,fX31,fX57,fX58,fX59,fX60,fX61,fX63,fX90,fX91,fX93,fX94,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX96 : Nat := (show Entry (keep (fX0 wW96 0 ||| fX27 wW69 wW68 ||| fX28 wW68 wW67 ||| fX29 wW67 wW66 ||| fX30 wW66 wW65 ||| fX31 wW65 wW64 ||| fX32 wW64 0 ||| fX58 wW38 wW37 ||| fX59 wW37 wW36 ||| fX60 wW36 wW35 ||| fX61 wW35 wW34 ||| fX63 wW33 wW32 ||| fX64 wW32 0 ||| fX90 wW6 wW5 ||| fX91 wW5 wW4 ||| fX93 wW3 wW2 ||| fX94 wW2 wW1 ||| fX96 wW0 0)) from by
  dsimp [fX0,fX27,fX28,fX29,fX30,fX31,fX32,fX58,fX59,fX60,fX61,fX63,fX64,fX90,fX91,fX93,fX94,fX96,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX97 : Nat := (show Entry (keep (fX0 wW97 wW96 ||| fX1 wW96 0 ||| fX27 0 wW69 ||| fX28 wW69 wW68 ||| fX29 wW68 wW67 ||| fX30 wW67 wW66 ||| fX31 wW66 wW65 ||| fX32 wW65 wW64 ||| fX33 wW64 0 ||| fX59 wW38 wW37 ||| fX60 wW37 wW36 ||| fX61 wW36 wW35 ||| fX63 wW34 wW33 ||| fX64 wW33 wW32 ||| fX65 wW32 0 ||| fX91 wW6 wW5 ||| fX93 wW4 wW3 ||| fX94 wW3 wW2 ||| fX96 wW1 wW0)) from by
  dsimp [fX0,fX1,fX27,fX28,fX29,fX30,fX31,fX32,fX33,fX59,fX60,fX61,fX63,fX64,fX65,fX91,fX93,fX94,fX96,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX98 : Nat := (show Entry (keep (fX0 wW98 wW97 ||| fX1 wW97 wW96 ||| fX2 wW96 0 ||| fX28 0 wW69 ||| fX29 wW69 wW68 ||| fX30 wW68 wW67 ||| fX31 wW67 wW66 ||| fX32 wW66 wW65 ||| fX33 wW65 wW64 ||| fX34 wW64 0 ||| fX60 wW38 wW37 ||| fX61 wW37 wW36 ||| fX63 wW35 wW34 ||| fX64 wW34 wW33 ||| fX65 wW33 wW32 ||| fX66 wW32 0 ||| fX93 wW5 wW4 ||| fX94 wW4 wW3 ||| fX96 wW2 wW1 ||| fX98 wW0 0)) from by
  dsimp [fX0,fX1,fX2,fX28,fX29,fX30,fX31,fX32,fX33,fX34,fX60,fX61,fX63,fX64,fX65,fX66,fX93,fX94,fX96,fX98,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX99 : Nat := (show Entry (keep (fX0 wW99 wW98 ||| fX1 wW98 wW97 ||| fX2 wW97 wW96 ||| fX3 wW96 0 ||| fX29 0 wW69 ||| fX30 wW69 wW68 ||| fX31 wW68 wW67 ||| fX32 wW67 wW66 ||| fX33 wW66 wW65 ||| fX34 wW65 wW64 ||| fX35 wW64 0 ||| fX61 wW38 wW37 ||| fX63 wW36 wW35 ||| fX64 wW35 wW34 ||| fX65 wW34 wW33 ||| fX66 wW33 wW32 ||| fX67 wW32 0 ||| fX93 wW6 wW5 ||| fX94 wW5 wW4 ||| fX96 wW3 wW2 ||| fX98 wW1 wW0 ||| fX99 wW0 0)) from by
  dsimp [fX0,fX1,fX2,fX29,fX3,fX30,fX31,fX32,fX33,fX34,fX35,fX61,fX63,fX64,fX65,fX66,fX67,fX93,fX94,fX96,fX98,fX99,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX100 : Nat := (show Entry (keep (fX0 wW100 wW99 ||| fX1 wW99 wW98 ||| fX2 wW98 wW97 ||| fX3 wW97 wW96 ||| fX4 wW96 0 ||| fX30 0 wW69 ||| fX31 wW69 wW68 ||| fX32 wW68 wW67 ||| fX33 wW67 wW66 ||| fX34 wW66 wW65 ||| fX35 wW65 wW64 ||| fX36 wW64 0 ||| fX63 wW37 wW36 ||| fX64 wW36 wW35 ||| fX65 wW35 wW34 ||| fX66 wW34 wW33 ||| fX67 wW33 wW32 ||| fX94 wW6 wW5 ||| fX96 wW4 wW3 ||| fX98 wW2 wW1 ||| fX99 wW1 wW0)) from by
  dsimp [fX0,fX1,fX2,fX3,fX30,fX31,fX32,fX33,fX34,fX35,fX36,fX4,fX63,fX64,fX65,fX66,fX67,fX94,fX96,fX98,fX99,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX101 : Nat := (show Entry (keep (fX0 wW101 wW100 ||| fX1 wW100 wW99 ||| fX2 wW99 wW98 ||| fX3 wW98 wW97 ||| fX4 wW97 wW96 ||| fX5 wW96 0 ||| fX31 0 wW69 ||| fX32 wW69 wW68 ||| fX33 wW68 wW67 ||| fX34 wW67 wW66 ||| fX35 wW66 wW65 ||| fX36 wW65 wW64 ||| fX37 wW64 0 ||| fX63 wW38 wW37 ||| fX64 wW37 wW36 ||| fX65 wW36 wW35 ||| fX66 wW35 wW34 ||| fX67 wW34 wW33 ||| fX69 wW32 0 ||| fX96 wW5 wW4 ||| fX98 wW3 wW2 ||| fX99 wW2 wW1 ||| fX101 wW0 0)) from by
  dsimp [fX0,fX1,fX101,fX2,fX3,fX31,fX32,fX33,fX34,fX35,fX36,fX37,fX4,fX5,fX63,fX64,fX65,fX66,fX67,fX69,fX96,fX98,fX99,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX102 : Nat := (show Entry (keep (fX0 0 wW101 ||| fX1 wW101 wW100 ||| fX2 wW100 wW99 ||| fX3 wW99 wW98 ||| fX4 wW98 wW97 ||| fX5 wW97 wW96 ||| fX6 wW96 0 ||| fX33 wW69 wW68 ||| fX34 wW68 wW67 ||| fX35 wW67 wW66 ||| fX36 wW66 wW65 ||| fX37 wW65 wW64 ||| fX38 wW64 0 ||| fX64 wW38 wW37 ||| fX65 wW37 wW36 ||| fX66 wW36 wW35 ||| fX67 wW35 wW34 ||| fX69 wW33 wW32 ||| fX70 wW32 0 ||| fX96 wW6 wW5 ||| fX98 wW4 wW3 ||| fX99 wW3 wW2 ||| fX101 wW1 wW0)) from by
  dsimp [fX0,fX1,fX101,fX2,fX3,fX33,fX34,fX35,fX36,fX37,fX38,fX4,fX5,fX6,fX64,fX65,fX66,fX67,fX69,fX70,fX96,fX98,fX99,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX103 : Nat := (show Entry (keep (fX1 0 wW101 ||| fX2 wW101 wW100 ||| fX3 wW100 wW99 ||| fX4 wW99 wW98 ||| fX5 wW98 wW97 ||| fX6 wW97 wW96 ||| fX7 wW96 0 ||| fX33 0 wW69 ||| fX34 wW69 wW68 ||| fX35 wW68 wW67 ||| fX36 wW67 wW66 ||| fX37 wW66 wW65 ||| fX38 wW65 wW64 ||| fX39 wW64 0 ||| fX65 wW38 wW37 ||| fX66 wW37 wW36 ||| fX67 wW36 wW35 ||| fX69 wW34 wW33 ||| fX70 wW33 wW32 ||| fX71 wW32 0 ||| fX98 wW5 wW4 ||| fX99 wW4 wW3 ||| fX101 wW2 wW1 ||| fX103 wW0 0)) from by
  dsimp [fX1,fX101,fX103,fX2,fX3,fX33,fX34,fX35,fX36,fX37,fX38,fX39,fX4,fX5,fX6,fX65,fX66,fX67,fX69,fX7,fX70,fX71,fX98,fX99,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX104 : Nat := (show Entry (keep (fX2 0 wW101 ||| fX3 wW101 wW100 ||| fX4 wW100 wW99 ||| fX5 wW99 wW98 ||| fX6 wW98 wW97 ||| fX7 wW97 wW96 ||| fX8 wW96 0 ||| fX34 0 wW69 ||| fX35 wW69 wW68 ||| fX36 wW68 wW67 ||| fX37 wW67 wW66 ||| fX38 wW66 wW65 ||| fX39 wW65 wW64 ||| fX40 wW64 0 ||| fX66 wW38 wW37 ||| fX67 wW37 wW36 ||| fX69 wW35 wW34 ||| fX70 wW34 wW33 ||| fX71 wW33 wW32 ||| fX98 wW6 wW5 ||| fX99 wW5 wW4 ||| fX101 wW3 wW2 ||| fX103 wW1 wW0 ||| fX104 wW0 0)) from by
  dsimp [fX101,fX103,fX104,fX2,fX3,fX34,fX35,fX36,fX37,fX38,fX39,fX4,fX40,fX5,fX6,fX66,fX67,fX69,fX7,fX70,fX71,fX8,fX98,fX99,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX105 : Nat := (show Entry (keep (fX3 0 wW101 ||| fX4 wW101 wW100 ||| fX5 wW100 wW99 ||| fX6 wW99 wW98 ||| fX7 wW98 wW97 ||| fX8 wW97 wW96 ||| fX9 wW96 0 ||| fX36 wW69 wW68 ||| fX37 wW68 wW67 ||| fX38 wW67 wW66 ||| fX39 wW66 wW65 ||| fX40 wW65 wW64 ||| fX41 wW64 0 ||| fX67 wW38 wW37 ||| fX69 wW36 wW35 ||| fX70 wW35 wW34 ||| fX71 wW34 wW33 ||| fX73 wW32 0 ||| fX99 wW6 wW5 ||| fX101 wW4 wW3 ||| fX103 wW2 wW1 ||| fX104 wW1 wW0)) from by
  dsimp [fX101,fX103,fX104,fX3,fX36,fX37,fX38,fX39,fX4,fX40,fX41,fX5,fX6,fX67,fX69,fX7,fX70,fX71,fX73,fX8,fX9,fX99,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX106 : Nat := (show Entry (keep (fX4 0 wW101 ||| fX5 wW101 wW100 ||| fX6 wW100 wW99 ||| fX7 wW99 wW98 ||| fX8 wW98 wW97 ||| fX9 wW97 wW96 ||| fX10 wW96 0 ||| fX36 0 wW69 ||| fX37 wW69 wW68 ||| fX38 wW68 wW67 ||| fX39 wW67 wW66 ||| fX40 wW66 wW65 ||| fX41 wW65 wW64 ||| fX42 wW64 0 ||| fX69 wW37 wW36 ||| fX70 wW36 wW35 ||| fX71 wW35 wW34 ||| fX73 wW33 wW32 ||| fX74 wW32 0 ||| fX101 wW5 wW4 ||| fX103 wW3 wW2 ||| fX104 wW2 wW1 ||| fX106 wW0 0)) from by
  dsimp [fX10,fX101,fX103,fX104,fX106,fX36,fX37,fX38,fX39,fX4,fX40,fX41,fX42,fX5,fX6,fX69,fX7,fX70,fX71,fX73,fX74,fX8,fX9,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX107 : Nat := (show Entry (keep (fX5 0 wW101 ||| fX6 wW101 wW100 ||| fX7 wW100 wW99 ||| fX8 wW99 wW98 ||| fX9 wW98 wW97 ||| fX10 wW97 wW96 ||| fX11 wW96 0 ||| fX37 0 wW69 ||| fX38 wW69 wW68 ||| fX39 wW68 wW67 ||| fX40 wW67 wW66 ||| fX41 wW66 wW65 ||| fX42 wW65 wW64 ||| fX43 wW64 0 ||| fX69 wW38 wW37 ||| fX70 wW37 wW36 ||| fX71 wW36 wW35 ||| fX73 wW34 wW33 ||| fX74 wW33 wW32 ||| fX75 wW32 0 ||| fX101 wW6 wW5 ||| fX103 wW4 wW3 ||| fX104 wW3 wW2 ||| fX106 wW1 wW0)) from by
  dsimp [fX10,fX101,fX103,fX104,fX106,fX11,fX37,fX38,fX39,fX40,fX41,fX42,fX43,fX5,fX6,fX69,fX7,fX70,fX71,fX73,fX74,fX75,fX8,fX9,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX108 : Nat := (show Entry (keep (fX6 0 wW101 ||| fX7 wW101 wW100 ||| fX8 wW100 wW99 ||| fX9 wW99 wW98 ||| fX10 wW98 wW97 ||| fX11 wW97 wW96 ||| fX12 wW96 0 ||| fX39 wW69 wW68 ||| fX40 wW68 wW67 ||| fX41 wW67 wW66 ||| fX42 wW66 wW65 ||| fX43 wW65 wW64 ||| fX44 wW64 0 ||| fX70 wW38 wW37 ||| fX71 wW37 wW36 ||| fX73 wW35 wW34 ||| fX74 wW34 wW33 ||| fX75 wW33 wW32 ||| fX103 wW5 wW4 ||| fX104 wW4 wW3 ||| fX106 wW2 wW1 ||| fX108 wW0 0)) from by
  dsimp [fX10,fX103,fX104,fX106,fX108,fX11,fX12,fX39,fX40,fX41,fX42,fX43,fX44,fX6,fX7,fX70,fX71,fX73,fX74,fX75,fX8,fX9,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX109 : Nat := (show Entry (keep (fX7 0 wW101 ||| fX8 wW101 wW100 ||| fX9 wW100 wW99 ||| fX10 wW99 wW98 ||| fX11 wW98 wW97 ||| fX12 wW97 wW96 ||| fX13 wW96 0 ||| fX40 wW69 wW68 ||| fX41 wW68 wW67 ||| fX42 wW67 wW66 ||| fX43 wW66 wW65 ||| fX44 wW65 wW64 ||| fX45 wW64 0 ||| fX71 wW38 wW37 ||| fX73 wW36 wW35 ||| fX74 wW35 wW34 ||| fX75 wW34 wW33 ||| fX77 wW32 0 ||| fX103 wW6 wW5 ||| fX104 wW5 wW4 ||| fX106 wW3 wW2 ||| fX108 wW1 wW0)) from by
  dsimp [fX10,fX103,fX104,fX106,fX108,fX11,fX12,fX13,fX40,fX41,fX42,fX43,fX44,fX45,fX7,fX71,fX73,fX74,fX75,fX77,fX8,fX9,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX110 : Nat := (show Entry (keep (fX8 0 wW101 ||| fX9 wW101 wW100 ||| fX10 wW100 wW99 ||| fX11 wW99 wW98 ||| fX12 wW98 wW97 ||| fX13 wW97 wW96 ||| fX14 wW96 0 ||| fX40 0 wW69 ||| fX41 wW69 wW68 ||| fX42 wW68 wW67 ||| fX43 wW67 wW66 ||| fX44 wW66 wW65 ||| fX45 wW65 wW64 ||| fX46 wW64 0 ||| fX73 wW37 wW36 ||| fX74 wW36 wW35 ||| fX75 wW35 wW34 ||| fX77 wW33 wW32 ||| fX78 wW32 0 ||| fX104 wW6 wW5 ||| fX106 wW4 wW3 ||| fX108 wW2 wW1 ||| fX110 wW0 0)) from by
  dsimp [fX10,fX104,fX106,fX108,fX11,fX110,fX12,fX13,fX14,fX40,fX41,fX42,fX43,fX44,fX45,fX46,fX73,fX74,fX75,fX77,fX78,fX8,fX9,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX111 : Nat := (show Entry (keep (fX9 0 wW101 ||| fX10 wW101 wW100 ||| fX11 wW100 wW99 ||| fX12 wW99 wW98 ||| fX13 wW98 wW97 ||| fX14 wW97 wW96 ||| fX15 wW96 0 ||| fX41 0 wW69 ||| fX42 wW69 wW68 ||| fX43 wW68 wW67 ||| fX44 wW67 wW66 ||| fX45 wW66 wW65 ||| fX46 wW65 wW64 ||| fX47 wW64 0 ||| fX73 wW38 wW37 ||| fX74 wW37 wW36 ||| fX75 wW36 wW35 ||| fX77 wW34 wW33 ||| fX78 wW33 wW32 ||| fX79 wW32 0 ||| fX106 wW5 wW4 ||| fX108 wW3 wW2 ||| fX110 wW1 wW0 ||| fX111 wW0 0)) from by
  dsimp [fX10,fX106,fX108,fX11,fX110,fX111,fX12,fX13,fX14,fX15,fX41,fX42,fX43,fX44,fX45,fX46,fX47,fX73,fX74,fX75,fX77,fX78,fX79,fX9,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX112 : Nat := (show Entry (keep (fX10 0 wW101 ||| fX11 wW101 wW100 ||| fX12 wW100 wW99 ||| fX13 wW99 wW98 ||| fX14 wW98 wW97 ||| fX15 wW97 wW96 ||| fX16 wW96 0 ||| fX42 0 wW69 ||| fX43 wW69 wW68 ||| fX44 wW68 wW67 ||| fX45 wW67 wW66 ||| fX46 wW66 wW65 ||| fX47 wW65 wW64 ||| fX48 wW64 0 ||| fX74 wW38 wW37 ||| fX75 wW37 wW36 ||| fX77 wW35 wW34 ||| fX78 wW34 wW33 ||| fX79 wW33 wW32 ||| fX106 wW6 wW5 ||| fX108 wW4 wW3 ||| fX110 wW2 wW1 ||| fX111 wW1 wW0)) from by
  dsimp [fX10,fX106,fX108,fX11,fX110,fX111,fX12,fX13,fX14,fX15,fX16,fX42,fX43,fX44,fX45,fX46,fX47,fX48,fX74,fX75,fX77,fX78,fX79,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX113 : Nat := (show Entry (keep (fX11 0 wW101 ||| fX12 wW101 wW100 ||| fX13 wW100 wW99 ||| fX14 wW99 wW98 ||| fX15 wW98 wW97 ||| fX16 wW97 wW96 ||| fX17 wW96 0 ||| fX43 0 wW69 ||| fX44 wW69 wW68 ||| fX45 wW68 wW67 ||| fX46 wW67 wW66 ||| fX47 wW66 wW65 ||| fX48 wW65 wW64 ||| fX49 wW64 0 ||| fX75 wW38 wW37 ||| fX77 wW36 wW35 ||| fX78 wW35 wW34 ||| fX79 wW34 wW33 ||| fX81 wW32 0 ||| fX108 wW5 wW4 ||| fX110 wW3 wW2 ||| fX111 wW2 wW1 ||| fX113 wW0 0)) from by
  dsimp [fX108,fX11,fX110,fX111,fX113,fX12,fX13,fX14,fX15,fX16,fX17,fX43,fX44,fX45,fX46,fX47,fX48,fX49,fX75,fX77,fX78,fX79,fX81,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX114 : Nat := (show Entry (keep (fX12 0 wW101 ||| fX13 wW101 wW100 ||| fX14 wW100 wW99 ||| fX15 wW99 wW98 ||| fX16 wW98 wW97 ||| fX17 wW97 wW96 ||| fX18 wW96 0 ||| fX45 wW69 wW68 ||| fX46 wW68 wW67 ||| fX47 wW67 wW66 ||| fX48 wW66 wW65 ||| fX49 wW65 wW64 ||| fX50 wW64 0 ||| fX77 wW37 wW36 ||| fX78 wW36 wW35 ||| fX79 wW35 wW34 ||| fX81 wW33 wW32 ||| fX82 wW32 0 ||| fX108 wW6 wW5 ||| fX110 wW4 wW3 ||| fX111 wW3 wW2 ||| fX113 wW1 wW0)) from by
  dsimp [fX108,fX110,fX111,fX113,fX12,fX13,fX14,fX15,fX16,fX17,fX18,fX45,fX46,fX47,fX48,fX49,fX50,fX77,fX78,fX79,fX81,fX82,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX115 : Nat := (show Entry (keep (fX13 0 wW101 ||| fX14 wW101 wW100 ||| fX15 wW100 wW99 ||| fX16 wW99 wW98 ||| fX17 wW98 wW97 ||| fX18 wW97 wW96 ||| fX19 wW96 0 ||| fX46 wW69 wW68 ||| fX47 wW68 wW67 ||| fX48 wW67 wW66 ||| fX49 wW66 wW65 ||| fX50 wW65 wW64 ||| fX51 wW64 0 ||| fX77 wW38 wW37 ||| fX78 wW37 wW36 ||| fX79 wW36 wW35 ||| fX81 wW34 wW33 ||| fX82 wW33 wW32 ||| fX110 wW5 wW4 ||| fX111 wW4 wW3 ||| fX113 wW2 wW1 ||| fX115 wW0 0)) from by
  dsimp [fX110,fX111,fX113,fX115,fX13,fX14,fX15,fX16,fX17,fX18,fX19,fX46,fX47,fX48,fX49,fX50,fX51,fX77,fX78,fX79,fX81,fX82,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX116 : Nat := (show Entry (keep (fX14 0 wW101 ||| fX15 wW101 wW100 ||| fX16 wW100 wW99 ||| fX17 wW99 wW98 ||| fX18 wW98 wW97 ||| fX19 wW97 wW96 ||| fX20 wW96 0 ||| fX47 wW69 wW68 ||| fX48 wW68 wW67 ||| fX49 wW67 wW66 ||| fX50 wW66 wW65 ||| fX51 wW65 wW64 ||| fX52 wW64 0 ||| fX78 wW38 wW37 ||| fX79 wW37 wW36 ||| fX81 wW35 wW34 ||| fX82 wW34 wW33 ||| fX84 wW32 0 ||| fX110 wW6 wW5 ||| fX111 wW5 wW4 ||| fX113 wW3 wW2 ||| fX115 wW1 wW0)) from by
  dsimp [fX110,fX111,fX113,fX115,fX14,fX15,fX16,fX17,fX18,fX19,fX20,fX47,fX48,fX49,fX50,fX51,fX52,fX78,fX79,fX81,fX82,fX84,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX117 : Nat := (show Entry (keep (fX15 0 wW101 ||| fX16 wW101 wW100 ||| fX17 wW100 wW99 ||| fX18 wW99 wW98 ||| fX19 wW98 wW97 ||| fX20 wW97 wW96 ||| fX21 wW96 0 ||| fX48 wW69 wW68 ||| fX49 wW68 wW67 ||| fX50 wW67 wW66 ||| fX51 wW66 wW65 ||| fX52 wW65 wW64 ||| fX53 wW64 0 ||| fX79 wW38 wW37 ||| fX81 wW36 wW35 ||| fX82 wW35 wW34 ||| fX84 wW33 wW32 ||| fX85 wW32 0 ||| fX111 wW6 wW5 ||| fX113 wW4 wW3 ||| fX115 wW2 wW1 ||| fX117 wW0 0)) from by
  dsimp [fX111,fX113,fX115,fX117,fX15,fX16,fX17,fX18,fX19,fX20,fX21,fX48,fX49,fX50,fX51,fX52,fX53,fX79,fX81,fX82,fX84,fX85,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX118 : Nat := (show Entry (keep (fX16 0 wW101 ||| fX17 wW101 wW100 ||| fX18 wW100 wW99 ||| fX19 wW99 wW98 ||| fX20 wW98 wW97 ||| fX21 wW97 wW96 ||| fX22 wW96 0 ||| fX49 wW69 wW68 ||| fX50 wW68 wW67 ||| fX51 wW67 wW66 ||| fX52 wW66 wW65 ||| fX53 wW65 wW64 ||| fX54 wW64 0 ||| fX81 wW37 wW36 ||| fX82 wW36 wW35 ||| fX84 wW34 wW33 ||| fX85 wW33 wW32 ||| fX113 wW5 wW4 ||| fX115 wW3 wW2 ||| fX117 wW1 wW0)) from by
  dsimp [fX113,fX115,fX117,fX16,fX17,fX18,fX19,fX20,fX21,fX22,fX49,fX50,fX51,fX52,fX53,fX54,fX81,fX82,fX84,fX85,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX119 : Nat := (show Entry (keep (fX17 0 wW101 ||| fX18 wW101 wW100 ||| fX19 wW100 wW99 ||| fX20 wW99 wW98 ||| fX21 wW98 wW97 ||| fX22 wW97 wW96 ||| fX23 wW96 0 ||| fX50 wW69 wW68 ||| fX51 wW68 wW67 ||| fX52 wW67 wW66 ||| fX53 wW66 wW65 ||| fX54 wW65 wW64 ||| fX55 wW64 0 ||| fX81 wW38 wW37 ||| fX82 wW37 wW36 ||| fX84 wW35 wW34 ||| fX85 wW34 wW33 ||| fX87 wW32 0 ||| fX113 wW6 wW5 ||| fX115 wW4 wW3 ||| fX117 wW2 wW1 ||| fX119 wW0 0)) from by
  dsimp [fX113,fX115,fX117,fX119,fX17,fX18,fX19,fX20,fX21,fX22,fX23,fX50,fX51,fX52,fX53,fX54,fX55,fX81,fX82,fX84,fX85,fX87,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX120 : Nat := (show Entry (keep (fX18 0 wW101 ||| fX19 wW101 wW100 ||| fX20 wW100 wW99 ||| fX21 wW99 wW98 ||| fX22 wW98 wW97 ||| fX23 wW97 wW96 ||| fX24 wW96 0 ||| fX51 wW69 wW68 ||| fX52 wW68 wW67 ||| fX53 wW67 wW66 ||| fX54 wW66 wW65 ||| fX55 wW65 wW64 ||| fX56 wW64 0 ||| fX82 wW38 wW37 ||| fX84 wW36 wW35 ||| fX85 wW35 wW34 ||| fX87 wW33 wW32 ||| fX88 wW32 0 ||| fX115 wW5 wW4 ||| fX117 wW3 wW2 ||| fX119 wW1 wW0)) from by
  dsimp [fX115,fX117,fX119,fX18,fX19,fX20,fX21,fX22,fX23,fX24,fX51,fX52,fX53,fX54,fX55,fX56,fX82,fX84,fX85,fX87,fX88,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX121 : Nat := (show Entry (keep (fX19 0 wW101 ||| fX20 wW101 wW100 ||| fX21 wW100 wW99 ||| fX22 wW99 wW98 ||| fX23 wW98 wW97 ||| fX24 wW97 wW96 ||| fX25 wW96 0 ||| fX52 wW69 wW68 ||| fX53 wW68 wW67 ||| fX54 wW67 wW66 ||| fX55 wW66 wW65 ||| fX56 wW65 wW64 ||| fX57 wW64 0 ||| fX84 wW37 wW36 ||| fX85 wW36 wW35 ||| fX87 wW34 wW33 ||| fX88 wW33 wW32 ||| fX115 wW6 wW5 ||| fX117 wW4 wW3 ||| fX119 wW2 wW1 ||| fX121 wW0 0)) from by
  dsimp [fX115,fX117,fX119,fX121,fX19,fX20,fX21,fX22,fX23,fX24,fX25,fX52,fX53,fX54,fX55,fX56,fX57,fX84,fX85,fX87,fX88,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX122 : Nat := (show Entry (keep (fX20 0 wW101 ||| fX21 wW101 wW100 ||| fX22 wW100 wW99 ||| fX23 wW99 wW98 ||| fX24 wW98 wW97 ||| fX25 wW97 wW96 ||| fX26 wW96 0 ||| fX53 wW69 wW68 ||| fX54 wW68 wW67 ||| fX55 wW67 wW66 ||| fX56 wW66 wW65 ||| fX57 wW65 wW64 ||| fX58 wW64 0 ||| fX84 wW38 wW37 ||| fX85 wW37 wW36 ||| fX87 wW35 wW34 ||| fX88 wW34 wW33 ||| fX90 wW32 0 ||| fX117 wW5 wW4 ||| fX119 wW3 wW2 ||| fX121 wW1 wW0)) from by
  dsimp [fX117,fX119,fX121,fX20,fX21,fX22,fX23,fX24,fX25,fX26,fX53,fX54,fX55,fX56,fX57,fX58,fX84,fX85,fX87,fX88,fX90,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX123 : Nat := (show Entry (keep (fX21 0 wW101 ||| fX22 wW101 wW100 ||| fX23 wW100 wW99 ||| fX24 wW99 wW98 ||| fX25 wW98 wW97 ||| fX26 wW97 wW96 ||| fX27 wW96 0 ||| fX54 wW69 wW68 ||| fX55 wW68 wW67 ||| fX56 wW67 wW66 ||| fX57 wW66 wW65 ||| fX58 wW65 wW64 ||| fX59 wW64 0 ||| fX85 wW38 wW37 ||| fX87 wW36 wW35 ||| fX88 wW35 wW34 ||| fX90 wW33 wW32 ||| fX91 wW32 0 ||| fX117 wW6 wW5 ||| fX119 wW4 wW3 ||| fX121 wW2 wW1 ||| fX123 wW0 0)) from by
  dsimp [fX117,fX119,fX121,fX123,fX21,fX22,fX23,fX24,fX25,fX26,fX27,fX54,fX55,fX56,fX57,fX58,fX59,fX85,fX87,fX88,fX90,fX91,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX124 : Nat := (show Entry (keep (fX22 0 wW101 ||| fX23 wW101 wW100 ||| fX24 wW100 wW99 ||| fX25 wW99 wW98 ||| fX26 wW98 wW97 ||| fX27 wW97 wW96 ||| fX28 wW96 0 ||| fX55 wW69 wW68 ||| fX56 wW68 wW67 ||| fX57 wW67 wW66 ||| fX58 wW66 wW65 ||| fX59 wW65 wW64 ||| fX60 wW64 0 ||| fX87 wW37 wW36 ||| fX88 wW36 wW35 ||| fX90 wW34 wW33 ||| fX91 wW33 wW32 ||| fX119 wW5 wW4 ||| fX121 wW3 wW2 ||| fX123 wW1 wW0)) from by
  dsimp [fX119,fX121,fX123,fX22,fX23,fX24,fX25,fX26,fX27,fX28,fX55,fX56,fX57,fX58,fX59,fX60,fX87,fX88,fX90,fX91,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX125 : Nat := (show Entry (keep (fX24 wW101 wW100 ||| fX25 wW100 wW99 ||| fX26 wW99 wW98 ||| fX27 wW98 wW97 ||| fX28 wW97 wW96 ||| fX29 wW96 0 ||| fX56 wW69 wW68 ||| fX57 wW68 wW67 ||| fX58 wW67 wW66 ||| fX59 wW66 wW65 ||| fX60 wW65 wW64 ||| fX61 wW64 0 ||| fX87 wW38 wW37 ||| fX88 wW37 wW36 ||| fX90 wW35 wW34 ||| fX91 wW34 wW33 ||| fX93 wW32 0 ||| fX119 wW6 wW5 ||| fX121 wW4 wW3 ||| fX123 wW2 wW1 ||| fX125 wW0 0)) from by
  dsimp [fX119,fX121,fX123,fX125,fX24,fX25,fX26,fX27,fX28,fX29,fX56,fX57,fX58,fX59,fX60,fX61,fX87,fX88,fX90,fX91,fX93,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX126 : Nat := (show Entry (keep (fX24 0 wW101 ||| fX25 wW101 wW100 ||| fX26 wW100 wW99 ||| fX27 wW99 wW98 ||| fX28 wW98 wW97 ||| fX29 wW97 wW96 ||| fX30 wW96 0 ||| fX57 wW69 wW68 ||| fX58 wW68 wW67 ||| fX59 wW67 wW66 ||| fX60 wW66 wW65 ||| fX61 wW65 wW64 ||| fX88 wW38 wW37 ||| fX90 wW36 wW35 ||| fX91 wW35 wW34 ||| fX93 wW33 wW32 ||| fX94 wW32 0 ||| fX121 wW5 wW4 ||| fX123 wW3 wW2 ||| fX125 wW1 wW0)) from by
  dsimp [fX121,fX123,fX125,fX24,fX25,fX26,fX27,fX28,fX29,fX30,fX57,fX58,fX59,fX60,fX61,fX88,fX90,fX91,fX93,fX94,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW38,wW37,wW36,wW35,wW34,wW33,wW32,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wX127 : Nat := (show Entry (keep (fX25 0 wW101 ||| fX26 wW101 wW100 ||| fX27 wW100 wW99 ||| fX28 wW99 wW98 ||| fX29 wW98 wW97 ||| fX30 wW97 wW96 ||| fX31 wW96 0 ||| fX58 wW69 wW68 ||| fX59 wW68 wW67 ||| fX60 wW67 wW66 ||| fX61 wW66 wW65 ||| fX63 wW64 0 ||| fX90 wW37 wW36 ||| fX91 wW36 wW35 ||| fX93 wW34 wW33 ||| fX94 wW33 wW32 ||| fX121 wW6 wW5 ||| fX123 wW4 wW3 ||| fX125 wW2 wW1 ||| fX127 wW0 0)) from by
  dsimp [fX121,fX123,fX125,fX127,fX25,fX26,fX27,fX28,fX29,fX30,fX31,fX58,fX59,fX60,fX61,fX63,fX90,fX91,fX93,fX94,wW101,wW100,wW99,wW98,wW97,wW96,wW69,wW68,wW67,wW66,wW65,wW64,wW37,wW36,wW35,wW34,wW33,wW32,wW6,wW5,wW4,wW3,wW2,wW1,wW0,id,save,keep]
  exact save _).val
def rX : List Nat := [wX0,wX1,wX2,wX3,wX4,wX5,wX6,wX7,wX8,wX9,wX10,wX11,wX12,wX13,wX14,wX15,wX16,wX17,wX18,wX19,wX20,wX21,wX22,wX23,wX24,wX25,wX26,wX27,wX28,wX29,wX30,wX31,wX32,wX33,wX34,wX35,wX36,wX37,wX38,wX39,wX40,wX41,wX42,wX43,wX44,wX45,wX46,wX47,wX48,wX49,wX50,wX51,wX52,wX53,wX54,wX55,wX56,wX57,wX58,wX59,wX60,wX61,wX62,wX63,wX64,wX65,wX66,wX67,wX68,wX69,wX70,wX71,wX72,wX73,wX74,wX75,wX76,wX77,wX78,wX79,wX80,wX81,wX82,wX83,wX84,wX85,wX86,wX87,wX88,wX89,wX90,wX91,wX92,wX93,wX94,wX95,wX96,wX97,wX98,wX99,wX100,wX101,wX102,wX103,wX104,wX105,wX106,wX107,wX108,wX109,wX110,wX111,wX112,wX113,wX114,wX115,wX116,wX117,wX118,wX119,wX120,wX121,wX122,wX123,wX124,wX125,wX126,wX127]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tX : Segment 33554432 rW m0 rX 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hX : Holds 33554432 128 [m0,m14,m11,m5,m7,m6,m10,m9,m12,m8] rX := stage _ _ (by decide) _ _ _ _ hW tX
#print axioms hX
def fY0 (a b : Nat) := (a <<< 1) ||| (a <<< 16) ||| (a <<< 81) ||| (a <<< 256) ||| (a <<< 625) ||| (a <<< 1296) ||| (a <<< 2401) ||| (a <<< 4096) ||| (a <<< 6561) ||| (a <<< 10000) ||| (a <<< 14641) ||| (a <<< 20736) ||| (a <<< 28561) ||| (a <<< 38416) ||| (a <<< 50625) ||| (a <<< 65536) ||| (a <<< 83521) ||| (a <<< 104976) ||| (a <<< 130321) ||| (a <<< 160000) ||| (a <<< 194481) ||| (a <<< 234256) ||| (a <<< 279841) ||| (a <<< 331776) ||| (a <<< 390625) ||| (a <<< 456976) ||| (a <<< 531441) ||| (a <<< 614656) ||| (a <<< 707281) ||| (a <<< 810000) ||| (a <<< 923521) ||| (a <<< 1048576) ||| (a <<< 1185921) ||| (a <<< 1336336) ||| (a <<< 1500625) ||| (a <<< 1679616) ||| (a <<< 1874161) ||| (a <<< 2085136) ||| (a <<< 2313441) ||| (a <<< 2560000) ||| (a <<< 2825761) ||| (a <<< 3111696) ||| (a <<< 3418801) ||| (a <<< 3748096) ||| (a <<< 4100625) ||| (a <<< 4477456) ||| (a <<< 4879681) ||| (a <<< 5308416) ||| (a <<< 5764801) ||| (a <<< 6250000) ||| (a <<< 6765201) ||| (a <<< 7311616) ||| (a <<< 7890481) ||| (a <<< 8503056) ||| (a <<< 9150625) ||| (a <<< 9834496) ||| (a <<< 10556001) ||| (a <<< 11316496) ||| (a <<< 12117361) ||| (a <<< 12960000) ||| (a <<< 13845841) ||| (a <<< 14776336) ||| (a <<< 15752961) ||| (a <<< 16777216) ||| (a <<< 17850625) ||| (a <<< 18974736) ||| (a <<< 20151121) ||| (a <<< 21381376) ||| (a <<< 22667121) ||| (a <<< 24010000) ||| (a <<< 25411681) ||| (a <<< 26873856) ||| (a <<< 28398241) ||| (a <<< 29986576) ||| (a <<< 31640625) ||| (a <<< 33362176) ||| (b >>> 33554431) ||| (b >>> 33554416) ||| (b >>> 33554351) ||| (b >>> 33554176) ||| (b >>> 33553807) ||| (b >>> 33553136) ||| (b >>> 33552031) ||| (b >>> 33550336) ||| (b >>> 33547871) ||| (b >>> 33544432) ||| (b >>> 33539791) ||| (b >>> 33533696) ||| (b >>> 33525871) ||| (b >>> 33516016) ||| (b >>> 33503807) ||| (b >>> 33488896) ||| (b >>> 33470911) ||| (b >>> 33449456) ||| (b >>> 33424111) ||| (b >>> 33394432) ||| (b >>> 33359951) ||| (b >>> 33320176) ||| (b >>> 33274591) ||| (b >>> 33222656) ||| (b >>> 33163807) ||| (b >>> 33097456) ||| (b >>> 33022991) ||| (b >>> 32939776) ||| (b >>> 32847151) ||| (b >>> 32744432) ||| (b >>> 32630911) ||| (b >>> 32505856) ||| (b >>> 32368511) ||| (b >>> 32218096) ||| (b >>> 32053807) ||| (b >>> 31874816) ||| (b >>> 31680271) ||| (b >>> 31469296) ||| (b >>> 31240991) ||| (b >>> 30994432) ||| (b >>> 30728671) ||| (b >>> 30442736) ||| (b >>> 30135631) ||| (b >>> 29806336) ||| (b >>> 29453807) ||| (b >>> 29076976) ||| (b >>> 28674751) ||| (b >>> 28246016) ||| (b >>> 27789631) ||| (b >>> 27304432) ||| (b >>> 26789231) ||| (b >>> 26242816) ||| (b >>> 25663951) ||| (b >>> 25051376) ||| (b >>> 24403807) ||| (b >>> 23719936) ||| (b >>> 22998431) ||| (b >>> 22237936) ||| (b >>> 21437071) ||| (b >>> 20594432) ||| (b >>> 19708591) ||| (b >>> 18778096) ||| (b >>> 17801471) ||| (b >>> 16777216) ||| (b >>> 15703807) ||| (b >>> 14579696) ||| (b >>> 13403311) ||| (b >>> 12173056) ||| (b >>> 10887311) ||| (b >>> 9544432) ||| (b >>> 8142751) ||| (b >>> 6680576) ||| (b >>> 5156191) ||| (b >>> 3567856) ||| (b >>> 1913807) ||| (b >>> 192256)
def fY1 (a b : Nat) := (a <<< 1598609) ||| (a <<< 3460624) ||| (a <<< 5395649) ||| (a <<< 7405568) ||| (a <<< 9492289) ||| (a <<< 11657744) ||| (a <<< 13903889) ||| (a <<< 16232704) ||| (a <<< 18646193) ||| (a <<< 21146384) ||| (a <<< 23735329) ||| (a <<< 26415104) ||| (a <<< 29187809) ||| (a <<< 32055568) ||| (b >>> 31955823) ||| (b >>> 30093808) ||| (b >>> 28158783) ||| (b >>> 26148864) ||| (b >>> 24062143) ||| (b >>> 21896688) ||| (b >>> 19650543) ||| (b >>> 17321728) ||| (b >>> 14908239) ||| (b >>> 12408048) ||| (b >>> 9819103) ||| (b >>> 7139328) ||| (b >>> 4366623) ||| (b >>> 1498864)
def fY2 (a b : Nat) := (a <<< 1466097) ||| (a <<< 4530432) ||| (a <<< 7696337) ||| (a <<< 10966032) ||| (a <<< 14341761) ||| (a <<< 17825792) ||| (a <<< 21420417) ||| (a <<< 25127952) ||| (a <<< 28950737) ||| (a <<< 32891136) ||| (b >>> 32088335) ||| (b >>> 29024000) ||| (b >>> 25858095) ||| (b >>> 22588400) ||| (b >>> 19212671) ||| (b >>> 15728640) ||| (b >>> 12134015) ||| (b >>> 8426480) ||| (b >>> 4603695) ||| (b >>> 663296)
def fY3 (a b : Nat) := (a <<< 3397105) ||| (a <<< 7579920) ||| (a <<< 11887585) ||| (a <<< 16322560) ||| (a <<< 20887329) ||| (a <<< 25584400) ||| (a <<< 30416305) ||| (b >>> 30157327) ||| (b >>> 25974512) ||| (b >>> 21666847) ||| (b >>> 17231872) ||| (b >>> 12667103) ||| (b >>> 7970032) ||| (b >>> 3138127)
def fY4 (a b : Nat) := (a <<< 1831168) ||| (a <<< 6940433) ||| (a <<< 12192272) ||| (a <<< 17589313) ||| (a <<< 23134208) ||| (a <<< 28829633) ||| (b >>> 31723264) ||| (b >>> 26613999) ||| (b >>> 21362160) ||| (b >>> 15965119) ||| (b >>> 10420224) ||| (b >>> 4724799)
def fY5 (a b : Nat) := (a <<< 1123856) ||| (a <<< 7128465) ||| (a <<< 13291776) ||| (a <<< 19616561) ||| (a <<< 26105616) ||| (a <<< 32761761) ||| (b >>> 32430576) ||| (b >>> 26425967) ||| (b >>> 20262656) ||| (b >>> 13937871) ||| (b >>> 7448816) ||| (b >>> 792671)
def fY6 (a b : Nat) := (a <<< 6033408) ||| (a <<< 13032289) ||| (a <<< 20206864) ||| (a <<< 27560049) ||| (b >>> 27521024) ||| (b >>> 20522143) ||| (b >>> 13347568) ||| (b >>> 5994383)
def fY7 (a b : Nat) := (a <<< 1540352) ||| (a <<< 9259601) ||| (a <<< 17166352) ||| (a <<< 25263617) ||| (b >>> 32014080) ||| (b >>> 24294831) ||| (b >>> 16388080) ||| (b >>> 8290815)
def fY8 (a b : Nat) := a ||| (a <<< 8487425) ||| (a <<< 17174544) ||| (a <<< 26064465) ||| (b >>> 25067007) ||| (b >>> 16379888) ||| (b >>> 7489967)
def fY9 (a b : Nat) := (a <<< 1605888) ||| (a <<< 10910833) ||| (a <<< 20428048) ||| (a <<< 30160737) ||| (b >>> 31948544) ||| (b >>> 22643599) ||| (b >>> 13126384) ||| (b >>> 3393695)
def fY10 (a b : Nat) := (a <<< 6557696) ||| (a <<< 16731041) ||| (a <<< 27129616) ||| (b >>> 26996736) ||| (b >>> 16823391) ||| (b >>> 6424816)
def fY11 (a b : Nat) := (a <<< 4202289) ||| (a <<< 15061248) ||| (a <<< 26155409) ||| (b >>> 29352143) ||| (b >>> 18493184) ||| (b >>> 7399023)
def fY12 (a b : Nat) := (a <<< 3933712) ||| (a <<< 15508417) ||| (a <<< 27328512) ||| (b >>> 29620720) ||| (b >>> 18046015) ||| (b >>> 6225920)
def fY13 (a b : Nat) := (a <<< 5843009) ||| (a <<< 18164240) ||| (a <<< 30741265) ||| (b >>> 27711423) ||| (b >>> 15390192) ||| (b >>> 2813167)
def fY14 (a b : Nat) := (a <<< 10023168) ||| (a <<< 23122353) ||| (b >>> 23531264) ||| (b >>> 10432079)
def fY15 (a b : Nat) := (a <<< 2933520) ||| (a <<< 16569121) ||| (a <<< 30478336) ||| (b >>> 30620912) ||| (b >>> 16985311) ||| (b >>> 3076096)
def fY16 (a b : Nat) := (a <<< 11110369) ||| (a <<< 25577744) ||| (b >>> 22444063) ||| (b >>> 7976688)
def fY17 (a b : Nat) := (a <<< 6775281) ||| (a <<< 21815552) ||| (b >>> 26779151) ||| (b >>> 11738880)
def fY18 (a b : Nat) := (a <<< 3593425) ||| (a <<< 19221520) ||| (b >>> 29961007) ||| (b >>> 14332912)
def fY19 (a b : Nat) := (a <<< 1594753) ||| (a <<< 17825792) ||| (b >>> 31959679) ||| (b >>> 15728640)
def fY20 (a b : Nat) := (a <<< 809601) ||| (a <<< 17658896) ||| (b >>> 32744831) ||| (b >>> 15895536)
def fY21 (a b : Nat) := (a <<< 1268689) ||| (a <<< 18751744) ||| (b >>> 32285743) ||| (b >>> 14802688)
def fY22 (a b : Nat) := (a <<< 3003121) ||| (a <<< 21135632) ||| (b >>> 30551311) ||| (b >>> 12418800)
def fY23 (a b : Nat) := (a <<< 6044385) ||| (a <<< 24842240) ||| (b >>> 27510047) ||| (b >>> 8712192)
def fY24 (a b : Nat) := (a <<< 10424353) ||| (a <<< 29903632) ||| (b >>> 23130079) ||| (b >>> 3650800)
def fY25 (a b : Nat) := (a <<< 16175281) ||| (b >>> 17379151)
def fY26 (a b : Nat) := (a <<< 2797824) ||| (a <<< 23329809) ||| (b >>> 30756608) ||| (b >>> 10224623)
def fY27 (a b : Nat) := (a <<< 10666512) ||| (a <<< 31920961) ||| (b >>> 22887920) ||| (b >>> 1633471)
def fY28 (a b : Nat) := (a <<< 19988480) ||| (b >>> 13565952)
def fY29 (a b : Nat) := (a <<< 8427713) ||| (a <<< 30797328) ||| (b >>> 25126719) ||| (b >>> 2757104)
def fY30 (a b : Nat) := (a <<< 19992721) ||| (b >>> 13561711)
def fY31 (a b : Nat) := (a <<< 9572608) ||| (a <<< 33095729) ||| (b >>> 23981824) ||| (b >>> 458703)
def fY32 (a b : Nat) := (a <<< 23457552) ||| (b >>> 10096880)
def fY33 (a b : Nat) := (a <<< 14216865) ||| (b >>> 19337567)
def fY34 (a b : Nat) := (a <<< 5378048) ||| (a <<< 30499937) ||| (b >>> 28176384) ||| (b >>> 3054495)
def fY35 (a b : Nat) := (a <<< 22478096) ||| (b >>> 11076336)
def fY36 (a b : Nat) := (a <<< 14871409) ||| (b >>> 18683023)
def fY37 (a b : Nat) := (a <<< 7684352) ||| (b >>> 25870080)
def fY38 (a b : Nat) := (a <<< 921425) ||| (a <<< 28141584) ||| (b >>> 32633007) ||| (b >>> 5412848)
def fY39 (a b : Nat) := (a <<< 22240513) ||| (b >>> 11313919)
def fY40 (a b : Nat) := (a <<< 16777216) ||| (b >>> 16777216)
def fY41 (a b : Nat) := (a <<< 11756289) ||| (b >>> 21798143)
def fY42 (a b : Nat) := (a <<< 7182352) ||| (b >>> 26372080)
def fY43 (a b : Nat) := (a <<< 3060049) ||| (a <<< 32948480) ||| (b >>> 30494383) ||| (b >>> 605952)
def fY44 (a b : Nat) := (a <<< 29743473) ||| (b >>> 3810959)
def fY45 (a b : Nat) := (a <<< 27004176) ||| (b >>> 6550256)
def fY46 (a b : Nat) := (a <<< 24735329) ||| (b >>> 8819103)
def fY47 (a b : Nat) := (a <<< 22941696) ||| (b >>> 10612736)
def fY48 (a b : Nat) := (a <<< 21628065) ||| (b >>> 11926367)
def fY49 (a b : Nat) := (a <<< 20799248) ||| (b >>> 12755184)
def fY50 (a b : Nat) := (a <<< 20460081) ||| (b >>> 13094351)
def fY51 (a b : Nat) := (a <<< 20615424) ||| (b >>> 12939008)
def fY52 (a b : Nat) := (a <<< 21270161) ||| (b >>> 12284271)
def fY53 (a b : Nat) := (a <<< 22429200) ||| (b >>> 11125232)
def fY54 (a b : Nat) := (a <<< 24097473) ||| (b >>> 9456959)
def fY55 (a b : Nat) := (a <<< 26279936) ||| (b >>> 7274496)
def fY56 (a b : Nat) := (a <<< 28981569) ||| (b >>> 4572863)
def fY57 (a b : Nat) := (a <<< 32207376) ||| (b >>> 1347056)
def fY59 (a b : Nat) := (a <<< 2407953) ||| (b >>> 31146479)
def fY60 (a b : Nat) := (a <<< 6697216) ||| (b >>> 26857216)
def fY61 (a b : Nat) := (a <<< 11525809) ||| (b >>> 22028623)
def fY62 (a b : Nat) := (a <<< 16898832) ||| (b >>> 16655600)
def fY63 (a b : Nat) := (a <<< 22821409) ||| (b >>> 10733023)
def fY64 (a b : Nat) := (a <<< 29298688) ||| (b >>> 4255744)
def fY66 (a b : Nat) := (a <<< 2781409) ||| (b >>> 30773023)
def fY67 (a b : Nat) := (a <<< 10383632) ||| (b >>> 23170800)
def fY68 (a b : Nat) := (a <<< 18556145) ||| (b >>> 14998287)
def fY69 (a b : Nat) := (a <<< 27304192) ||| (b >>> 6250240)
def fY71 (a b : Nat) := (a <<< 3078609) ||| (b >>> 30475823)
def fY72 (a b : Nat) := (a <<< 12993552) ||| (b >>> 20560880)
def fY73 (a b : Nat) := (a <<< 23499905) ||| (b >>> 10054527)
def fY75 (a b : Nat) := (a <<< 1048576) ||| (b >>> 32505856)
def fY76 (a b : Nat) := (a <<< 12753793) ||| (b >>> 20800639)
def fY77 (a b : Nat) := (a <<< 25066512) ||| (b >>> 8487920)
def fY79 (a b : Nat) := (a <<< 4437713) ||| (b >>> 29116719)
def fY80 (a b : Nat) := (a <<< 17981696) ||| (b >>> 15572736)
def fY81 (a b : Nat) := (a <<< 32149489) ||| (b >>> 1404943)
def fY83 (a b : Nat) := (a <<< 13392144) ||| (b >>> 20162288)
def fY84 (a b : Nat) := (a <<< 28824033) ||| (b >>> 4730399)
def fY86 (a b : Nat) := (a <<< 11341824) ||| (b >>> 22212608)
def fY87 (a b : Nat) := (a <<< 28059937) ||| (b >>> 5494495)
def fY89 (a b : Nat) := (a <<< 11875088) ||| (b >>> 21679344)
def fY90 (a b : Nat) := (a <<< 29901745) ||| (b >>> 3652687)
def fY92 (a b : Nat) := (a <<< 15036672) ||| (b >>> 18517760)
def fY94 (a b : Nat) := (a <<< 839953) ||| (b >>> 32714479)
def fY95 (a b : Nat) := (a <<< 20871696) ||| (b >>> 12682736)
def fY97 (a b : Nat) := (a <<< 8028737) ||| (b >>> 25525695)
def fY98 (a b : Nat) := (a <<< 29425664) ||| (b >>> 4128768)
def fY100 (a b : Nat) := (a <<< 17959361) ||| (b >>> 15595071)
def fY102 (a b : Nat) := (a <<< 7190032) ||| (b >>> 26364400)
def fY103 (a b : Nat) := (a <<< 30677905) ||| (b >>> 2876527)
def fY105 (a b : Nat) := (a <<< 21319936) ||| (b >>> 12234496)
def fY107 (a b : Nat) := (a <<< 12676401) ||| (b >>> 20878031)
def fY109 (a b : Nat) := (a <<< 4753168) ||| (b >>> 28801264)
def fY110 (a b : Nat) := (a <<< 31110561) ||| (b >>> 2443871)
def fY112 (a b : Nat) := (a <<< 24645632) ||| (b >>> 8908800)
def fY114 (a b : Nat) := (a <<< 18918753) ||| (b >>> 14635679)
def fY116 (a b : Nat) := (a <<< 13935888) ||| (b >>> 19618544)
def fY118 (a b : Nat) := (a <<< 9703025) ||| (b >>> 23851407)
def fY120 (a b : Nat) := (a <<< 6226176) ||| (b >>> 27328256)
def fY122 (a b : Nat) := (a <<< 3511377) ||| (b >>> 30043055)
def fY124 (a b : Nat) := (a <<< 1564688) ||| (b >>> 31989744)
def fY126 (a b : Nat) := (a <<< 392193) ||| (b >>> 33162239)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY0 : Nat := (show Entry (keep (fY0 wI0 0)) from by
  dsimp [fY0,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY1 : Nat := (show Entry (keep (fY0 wI1 wI0 ||| fY1 wI0 0)) from by
  dsimp [fY0,fY1,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY2 : Nat := (show Entry (keep (fY0 wI2 wI1 ||| fY1 wI1 wI0 ||| fY2 wI0 0)) from by
  dsimp [fY0,fY1,fY2,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY3 : Nat := (show Entry (keep (fY0 wI3 wI2 ||| fY1 wI2 wI1 ||| fY2 wI1 wI0 ||| fY3 wI0 0)) from by
  dsimp [fY0,fY1,fY2,fY3,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY4 : Nat := (show Entry (keep (fY0 wI4 wI3 ||| fY1 wI3 wI2 ||| fY2 wI2 wI1 ||| fY3 wI1 wI0 ||| fY4 wI0 0)) from by
  dsimp [fY0,fY1,fY2,fY3,fY4,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY5 : Nat := (show Entry (keep (fY0 wI5 wI4 ||| fY1 wI4 wI3 ||| fY2 wI3 wI2 ||| fY3 wI2 wI1 ||| fY4 wI1 wI0 ||| fY5 wI0 0)) from by
  dsimp [fY0,fY1,fY2,fY3,fY4,fY5,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY6 : Nat := (show Entry (keep (fY0 0 wI5 ||| fY1 wI5 wI4 ||| fY2 wI4 wI3 ||| fY3 wI3 wI2 ||| fY4 wI2 wI1 ||| fY5 wI1 wI0 ||| fY6 wI0 0)) from by
  dsimp [fY0,fY1,fY2,fY3,fY4,fY5,fY6,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY7 : Nat := (show Entry (keep (fY1 0 wI5 ||| fY2 wI5 wI4 ||| fY3 wI4 wI3 ||| fY4 wI3 wI2 ||| fY5 wI2 wI1 ||| fY6 wI1 wI0 ||| fY7 wI0 0)) from by
  dsimp [fY1,fY2,fY3,fY4,fY5,fY6,fY7,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY8 : Nat := (show Entry (keep (fY2 0 wI5 ||| fY3 wI5 wI4 ||| fY4 wI4 wI3 ||| fY5 wI3 wI2 ||| fY6 wI2 wI1 ||| fY7 wI1 wI0 ||| fY8 wI0 0)) from by
  dsimp [fY2,fY3,fY4,fY5,fY6,fY7,fY8,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY9 : Nat := (show Entry (keep (fY3 0 wI5 ||| fY4 wI5 wI4 ||| fY5 wI4 wI3 ||| fY6 wI3 wI2 ||| fY7 wI2 wI1 ||| fY8 wI1 wI0 ||| fY9 wI0 0)) from by
  dsimp [fY3,fY4,fY5,fY6,fY7,fY8,fY9,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY10 : Nat := (show Entry (keep (fY4 0 wI5 ||| fY5 wI5 wI4 ||| fY6 wI4 wI3 ||| fY7 wI3 wI2 ||| fY8 wI2 wI1 ||| fY9 wI1 wI0 ||| fY10 wI0 0)) from by
  dsimp [fY10,fY4,fY5,fY6,fY7,fY8,fY9,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY11 : Nat := (show Entry (keep (fY5 0 wI5 ||| fY6 wI5 wI4 ||| fY7 wI4 wI3 ||| fY8 wI3 wI2 ||| fY9 wI2 wI1 ||| fY10 wI1 wI0 ||| fY11 wI0 0)) from by
  dsimp [fY10,fY11,fY5,fY6,fY7,fY8,fY9,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY12 : Nat := (show Entry (keep (fY6 0 wI5 ||| fY7 wI5 wI4 ||| fY8 wI4 wI3 ||| fY9 wI3 wI2 ||| fY10 wI2 wI1 ||| fY11 wI1 wI0 ||| fY12 wI0 0)) from by
  dsimp [fY10,fY11,fY12,fY6,fY7,fY8,fY9,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY13 : Nat := (show Entry (keep (fY7 0 wI5 ||| fY8 wI5 wI4 ||| fY9 wI4 wI3 ||| fY10 wI3 wI2 ||| fY11 wI2 wI1 ||| fY12 wI1 wI0 ||| fY13 wI0 0)) from by
  dsimp [fY10,fY11,fY12,fY13,fY7,fY8,fY9,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY14 : Nat := (show Entry (keep (fY8 0 wI5 ||| fY9 wI5 wI4 ||| fY10 wI4 wI3 ||| fY11 wI3 wI2 ||| fY12 wI2 wI1 ||| fY13 wI1 wI0 ||| fY14 wI0 0)) from by
  dsimp [fY10,fY11,fY12,fY13,fY14,fY8,fY9,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY15 : Nat := (show Entry (keep (fY9 0 wI5 ||| fY10 wI5 wI4 ||| fY11 wI4 wI3 ||| fY12 wI3 wI2 ||| fY13 wI2 wI1 ||| fY14 wI1 wI0 ||| fY15 wI0 0)) from by
  dsimp [fY10,fY11,fY12,fY13,fY14,fY15,fY9,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY16 : Nat := (show Entry (keep (fY10 0 wI5 ||| fY11 wI5 wI4 ||| fY12 wI4 wI3 ||| fY13 wI3 wI2 ||| fY14 wI2 wI1 ||| fY15 wI1 wI0 ||| fY16 wI0 0)) from by
  dsimp [fY10,fY11,fY12,fY13,fY14,fY15,fY16,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY17 : Nat := (show Entry (keep (fY11 0 wI5 ||| fY12 wI5 wI4 ||| fY13 wI4 wI3 ||| fY14 wI3 wI2 ||| fY15 wI2 wI1 ||| fY16 wI1 wI0 ||| fY17 wI0 0)) from by
  dsimp [fY11,fY12,fY13,fY14,fY15,fY16,fY17,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY18 : Nat := (show Entry (keep (fY12 0 wI5 ||| fY13 wI5 wI4 ||| fY14 wI4 wI3 ||| fY15 wI3 wI2 ||| fY16 wI2 wI1 ||| fY17 wI1 wI0 ||| fY18 wI0 0)) from by
  dsimp [fY12,fY13,fY14,fY15,fY16,fY17,fY18,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY19 : Nat := (show Entry (keep (fY13 0 wI5 ||| fY14 wI5 wI4 ||| fY15 wI4 wI3 ||| fY16 wI3 wI2 ||| fY17 wI2 wI1 ||| fY18 wI1 wI0 ||| fY19 wI0 0)) from by
  dsimp [fY13,fY14,fY15,fY16,fY17,fY18,fY19,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY20 : Nat := (show Entry (keep (fY14 0 wI5 ||| fY15 wI5 wI4 ||| fY16 wI4 wI3 ||| fY17 wI3 wI2 ||| fY18 wI2 wI1 ||| fY19 wI1 wI0 ||| fY20 wI0 0)) from by
  dsimp [fY14,fY15,fY16,fY17,fY18,fY19,fY20,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY21 : Nat := (show Entry (keep (fY15 0 wI5 ||| fY16 wI5 wI4 ||| fY17 wI4 wI3 ||| fY18 wI3 wI2 ||| fY19 wI2 wI1 ||| fY20 wI1 wI0 ||| fY21 wI0 0)) from by
  dsimp [fY15,fY16,fY17,fY18,fY19,fY20,fY21,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY22 : Nat := (show Entry (keep (fY16 0 wI5 ||| fY17 wI5 wI4 ||| fY18 wI4 wI3 ||| fY19 wI3 wI2 ||| fY20 wI2 wI1 ||| fY21 wI1 wI0 ||| fY22 wI0 0)) from by
  dsimp [fY16,fY17,fY18,fY19,fY20,fY21,fY22,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY23 : Nat := (show Entry (keep (fY17 0 wI5 ||| fY18 wI5 wI4 ||| fY19 wI4 wI3 ||| fY20 wI3 wI2 ||| fY21 wI2 wI1 ||| fY22 wI1 wI0 ||| fY23 wI0 0)) from by
  dsimp [fY17,fY18,fY19,fY20,fY21,fY22,fY23,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY24 : Nat := (show Entry (keep (fY18 0 wI5 ||| fY19 wI5 wI4 ||| fY20 wI4 wI3 ||| fY21 wI3 wI2 ||| fY22 wI2 wI1 ||| fY23 wI1 wI0 ||| fY24 wI0 0)) from by
  dsimp [fY18,fY19,fY20,fY21,fY22,fY23,fY24,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY25 : Nat := (show Entry (keep (fY19 0 wI5 ||| fY20 wI5 wI4 ||| fY21 wI4 wI3 ||| fY22 wI3 wI2 ||| fY23 wI2 wI1 ||| fY24 wI1 wI0 ||| fY25 wI0 0)) from by
  dsimp [fY19,fY20,fY21,fY22,fY23,fY24,fY25,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY26 : Nat := (show Entry (keep (fY20 0 wI5 ||| fY21 wI5 wI4 ||| fY22 wI4 wI3 ||| fY23 wI3 wI2 ||| fY24 wI2 wI1 ||| fY25 wI1 wI0 ||| fY26 wI0 0)) from by
  dsimp [fY20,fY21,fY22,fY23,fY24,fY25,fY26,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY27 : Nat := (show Entry (keep (fY21 0 wI5 ||| fY22 wI5 wI4 ||| fY23 wI4 wI3 ||| fY24 wI3 wI2 ||| fY25 wI2 wI1 ||| fY26 wI1 wI0 ||| fY27 wI0 0)) from by
  dsimp [fY21,fY22,fY23,fY24,fY25,fY26,fY27,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY28 : Nat := (show Entry (keep (fY22 0 wI5 ||| fY23 wI5 wI4 ||| fY24 wI4 wI3 ||| fY25 wI3 wI2 ||| fY26 wI2 wI1 ||| fY27 wI1 wI0 ||| fY28 wI0 0)) from by
  dsimp [fY22,fY23,fY24,fY25,fY26,fY27,fY28,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY29 : Nat := (show Entry (keep (fY23 0 wI5 ||| fY24 wI5 wI4 ||| fY25 wI4 wI3 ||| fY26 wI3 wI2 ||| fY27 wI2 wI1 ||| fY28 wI1 wI0 ||| fY29 wI0 0)) from by
  dsimp [fY23,fY24,fY25,fY26,fY27,fY28,fY29,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY30 : Nat := (show Entry (keep (fY24 0 wI5 ||| fY25 wI5 wI4 ||| fY26 wI4 wI3 ||| fY27 wI3 wI2 ||| fY28 wI2 wI1 ||| fY29 wI1 wI0 ||| fY30 wI0 0)) from by
  dsimp [fY24,fY25,fY26,fY27,fY28,fY29,fY30,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY31 : Nat := (show Entry (keep (fY25 0 wI5 ||| fY26 wI5 wI4 ||| fY27 wI4 wI3 ||| fY28 wI3 wI2 ||| fY29 wI2 wI1 ||| fY30 wI1 wI0 ||| fY31 wI0 0)) from by
  dsimp [fY25,fY26,fY27,fY28,fY29,fY30,fY31,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY32 : Nat := (show Entry (keep (fY0 wI32 0 ||| fY26 0 wI5 ||| fY27 wI5 wI4 ||| fY28 wI4 wI3 ||| fY29 wI3 wI2 ||| fY30 wI2 wI1 ||| fY31 wI1 wI0 ||| fY32 wI0 0)) from by
  dsimp [fY0,fY26,fY27,fY28,fY29,fY30,fY31,fY32,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY33 : Nat := (show Entry (keep (fY0 wI33 wI32 ||| fY1 wI32 0 ||| fY27 0 wI5 ||| fY28 wI5 wI4 ||| fY29 wI4 wI3 ||| fY30 wI3 wI2 ||| fY31 wI2 wI1 ||| fY32 wI1 wI0 ||| fY33 wI0 0)) from by
  dsimp [fY0,fY1,fY27,fY28,fY29,fY30,fY31,fY32,fY33,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY34 : Nat := (show Entry (keep (fY0 wI34 wI33 ||| fY1 wI33 wI32 ||| fY2 wI32 0 ||| fY28 0 wI5 ||| fY29 wI5 wI4 ||| fY30 wI4 wI3 ||| fY31 wI3 wI2 ||| fY32 wI2 wI1 ||| fY33 wI1 wI0 ||| fY34 wI0 0)) from by
  dsimp [fY0,fY1,fY2,fY28,fY29,fY30,fY31,fY32,fY33,fY34,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY35 : Nat := (show Entry (keep (fY0 wI35 wI34 ||| fY1 wI34 wI33 ||| fY2 wI33 wI32 ||| fY3 wI32 0 ||| fY29 0 wI5 ||| fY30 wI5 wI4 ||| fY31 wI4 wI3 ||| fY32 wI3 wI2 ||| fY33 wI2 wI1 ||| fY34 wI1 wI0 ||| fY35 wI0 0)) from by
  dsimp [fY0,fY1,fY2,fY29,fY3,fY30,fY31,fY32,fY33,fY34,fY35,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY36 : Nat := (show Entry (keep (fY0 wI36 wI35 ||| fY1 wI35 wI34 ||| fY2 wI34 wI33 ||| fY3 wI33 wI32 ||| fY4 wI32 0 ||| fY30 0 wI5 ||| fY31 wI5 wI4 ||| fY32 wI4 wI3 ||| fY33 wI3 wI2 ||| fY34 wI2 wI1 ||| fY35 wI1 wI0 ||| fY36 wI0 0)) from by
  dsimp [fY0,fY1,fY2,fY3,fY30,fY31,fY32,fY33,fY34,fY35,fY36,fY4,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY37 : Nat := (show Entry (keep (fY0 wI37 wI36 ||| fY1 wI36 wI35 ||| fY2 wI35 wI34 ||| fY3 wI34 wI33 ||| fY4 wI33 wI32 ||| fY5 wI32 0 ||| fY31 0 wI5 ||| fY32 wI5 wI4 ||| fY33 wI4 wI3 ||| fY34 wI3 wI2 ||| fY35 wI2 wI1 ||| fY36 wI1 wI0 ||| fY37 wI0 0)) from by
  dsimp [fY0,fY1,fY2,fY3,fY31,fY32,fY33,fY34,fY35,fY36,fY37,fY4,fY5,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY38 : Nat := (show Entry (keep (fY0 0 wI37 ||| fY1 wI37 wI36 ||| fY2 wI36 wI35 ||| fY3 wI35 wI34 ||| fY4 wI34 wI33 ||| fY5 wI33 wI32 ||| fY6 wI32 0 ||| fY32 0 wI5 ||| fY33 wI5 wI4 ||| fY34 wI4 wI3 ||| fY35 wI3 wI2 ||| fY36 wI2 wI1 ||| fY37 wI1 wI0 ||| fY38 wI0 0)) from by
  dsimp [fY0,fY1,fY2,fY3,fY32,fY33,fY34,fY35,fY36,fY37,fY38,fY4,fY5,fY6,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY39 : Nat := (show Entry (keep (fY1 0 wI37 ||| fY2 wI37 wI36 ||| fY3 wI36 wI35 ||| fY4 wI35 wI34 ||| fY5 wI34 wI33 ||| fY6 wI33 wI32 ||| fY7 wI32 0 ||| fY34 wI5 wI4 ||| fY35 wI4 wI3 ||| fY36 wI3 wI2 ||| fY37 wI2 wI1 ||| fY38 wI1 wI0 ||| fY39 wI0 0)) from by
  dsimp [fY1,fY2,fY3,fY34,fY35,fY36,fY37,fY38,fY39,fY4,fY5,fY6,fY7,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY40 : Nat := (show Entry (keep (fY2 0 wI37 ||| fY3 wI37 wI36 ||| fY4 wI36 wI35 ||| fY5 wI35 wI34 ||| fY6 wI34 wI33 ||| fY7 wI33 wI32 ||| fY8 wI32 0 ||| fY34 0 wI5 ||| fY35 wI5 wI4 ||| fY36 wI4 wI3 ||| fY37 wI3 wI2 ||| fY38 wI2 wI1 ||| fY39 wI1 wI0 ||| fY40 wI0 0)) from by
  dsimp [fY2,fY3,fY34,fY35,fY36,fY37,fY38,fY39,fY4,fY40,fY5,fY6,fY7,fY8,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY41 : Nat := (show Entry (keep (fY3 0 wI37 ||| fY4 wI37 wI36 ||| fY5 wI36 wI35 ||| fY6 wI35 wI34 ||| fY7 wI34 wI33 ||| fY8 wI33 wI32 ||| fY9 wI32 0 ||| fY35 0 wI5 ||| fY36 wI5 wI4 ||| fY37 wI4 wI3 ||| fY38 wI3 wI2 ||| fY39 wI2 wI1 ||| fY40 wI1 wI0 ||| fY41 wI0 0)) from by
  dsimp [fY3,fY35,fY36,fY37,fY38,fY39,fY4,fY40,fY41,fY5,fY6,fY7,fY8,fY9,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY42 : Nat := (show Entry (keep (fY4 0 wI37 ||| fY5 wI37 wI36 ||| fY6 wI36 wI35 ||| fY7 wI35 wI34 ||| fY8 wI34 wI33 ||| fY9 wI33 wI32 ||| fY10 wI32 0 ||| fY37 wI5 wI4 ||| fY38 wI4 wI3 ||| fY39 wI3 wI2 ||| fY40 wI2 wI1 ||| fY41 wI1 wI0 ||| fY42 wI0 0)) from by
  dsimp [fY10,fY37,fY38,fY39,fY4,fY40,fY41,fY42,fY5,fY6,fY7,fY8,fY9,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY43 : Nat := (show Entry (keep (fY5 0 wI37 ||| fY6 wI37 wI36 ||| fY7 wI36 wI35 ||| fY8 wI35 wI34 ||| fY9 wI34 wI33 ||| fY10 wI33 wI32 ||| fY11 wI32 0 ||| fY38 wI5 wI4 ||| fY39 wI4 wI3 ||| fY40 wI3 wI2 ||| fY41 wI2 wI1 ||| fY42 wI1 wI0 ||| fY43 wI0 0)) from by
  dsimp [fY10,fY11,fY38,fY39,fY40,fY41,fY42,fY43,fY5,fY6,fY7,fY8,fY9,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY44 : Nat := (show Entry (keep (fY6 0 wI37 ||| fY7 wI37 wI36 ||| fY8 wI36 wI35 ||| fY9 wI35 wI34 ||| fY10 wI34 wI33 ||| fY11 wI33 wI32 ||| fY12 wI32 0 ||| fY38 0 wI5 ||| fY39 wI5 wI4 ||| fY40 wI4 wI3 ||| fY41 wI3 wI2 ||| fY42 wI2 wI1 ||| fY43 wI1 wI0 ||| fY44 wI0 0)) from by
  dsimp [fY10,fY11,fY12,fY38,fY39,fY40,fY41,fY42,fY43,fY44,fY6,fY7,fY8,fY9,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY45 : Nat := (show Entry (keep (fY7 0 wI37 ||| fY8 wI37 wI36 ||| fY9 wI36 wI35 ||| fY10 wI35 wI34 ||| fY11 wI34 wI33 ||| fY12 wI33 wI32 ||| fY13 wI32 0 ||| fY39 0 wI5 ||| fY40 wI5 wI4 ||| fY41 wI4 wI3 ||| fY42 wI3 wI2 ||| fY43 wI2 wI1 ||| fY44 wI1 wI0 ||| fY45 wI0 0)) from by
  dsimp [fY10,fY11,fY12,fY13,fY39,fY40,fY41,fY42,fY43,fY44,fY45,fY7,fY8,fY9,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY46 : Nat := (show Entry (keep (fY8 0 wI37 ||| fY9 wI37 wI36 ||| fY10 wI36 wI35 ||| fY11 wI35 wI34 ||| fY12 wI34 wI33 ||| fY13 wI33 wI32 ||| fY14 wI32 0 ||| fY40 0 wI5 ||| fY41 wI5 wI4 ||| fY42 wI4 wI3 ||| fY43 wI3 wI2 ||| fY44 wI2 wI1 ||| fY45 wI1 wI0 ||| fY46 wI0 0)) from by
  dsimp [fY10,fY11,fY12,fY13,fY14,fY40,fY41,fY42,fY43,fY44,fY45,fY46,fY8,fY9,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY47 : Nat := (show Entry (keep (fY9 0 wI37 ||| fY10 wI37 wI36 ||| fY11 wI36 wI35 ||| fY12 wI35 wI34 ||| fY13 wI34 wI33 ||| fY14 wI33 wI32 ||| fY15 wI32 0 ||| fY42 wI5 wI4 ||| fY43 wI4 wI3 ||| fY44 wI3 wI2 ||| fY45 wI2 wI1 ||| fY46 wI1 wI0 ||| fY47 wI0 0)) from by
  dsimp [fY10,fY11,fY12,fY13,fY14,fY15,fY42,fY43,fY44,fY45,fY46,fY47,fY9,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY48 : Nat := (show Entry (keep (fY10 0 wI37 ||| fY11 wI37 wI36 ||| fY12 wI36 wI35 ||| fY13 wI35 wI34 ||| fY14 wI34 wI33 ||| fY15 wI33 wI32 ||| fY16 wI32 0 ||| fY43 wI5 wI4 ||| fY44 wI4 wI3 ||| fY45 wI3 wI2 ||| fY46 wI2 wI1 ||| fY47 wI1 wI0 ||| fY48 wI0 0)) from by
  dsimp [fY10,fY11,fY12,fY13,fY14,fY15,fY16,fY43,fY44,fY45,fY46,fY47,fY48,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY49 : Nat := (show Entry (keep (fY11 0 wI37 ||| fY12 wI37 wI36 ||| fY13 wI36 wI35 ||| fY14 wI35 wI34 ||| fY15 wI34 wI33 ||| fY16 wI33 wI32 ||| fY17 wI32 0 ||| fY43 0 wI5 ||| fY44 wI5 wI4 ||| fY45 wI4 wI3 ||| fY46 wI3 wI2 ||| fY47 wI2 wI1 ||| fY48 wI1 wI0 ||| fY49 wI0 0)) from by
  dsimp [fY11,fY12,fY13,fY14,fY15,fY16,fY17,fY43,fY44,fY45,fY46,fY47,fY48,fY49,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY50 : Nat := (show Entry (keep (fY12 0 wI37 ||| fY13 wI37 wI36 ||| fY14 wI36 wI35 ||| fY15 wI35 wI34 ||| fY16 wI34 wI33 ||| fY17 wI33 wI32 ||| fY18 wI32 0 ||| fY44 0 wI5 ||| fY45 wI5 wI4 ||| fY46 wI4 wI3 ||| fY47 wI3 wI2 ||| fY48 wI2 wI1 ||| fY49 wI1 wI0 ||| fY50 wI0 0)) from by
  dsimp [fY12,fY13,fY14,fY15,fY16,fY17,fY18,fY44,fY45,fY46,fY47,fY48,fY49,fY50,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY51 : Nat := (show Entry (keep (fY13 0 wI37 ||| fY14 wI37 wI36 ||| fY15 wI36 wI35 ||| fY16 wI35 wI34 ||| fY17 wI34 wI33 ||| fY18 wI33 wI32 ||| fY19 wI32 0 ||| fY45 0 wI5 ||| fY46 wI5 wI4 ||| fY47 wI4 wI3 ||| fY48 wI3 wI2 ||| fY49 wI2 wI1 ||| fY50 wI1 wI0 ||| fY51 wI0 0)) from by
  dsimp [fY13,fY14,fY15,fY16,fY17,fY18,fY19,fY45,fY46,fY47,fY48,fY49,fY50,fY51,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY52 : Nat := (show Entry (keep (fY14 0 wI37 ||| fY15 wI37 wI36 ||| fY16 wI36 wI35 ||| fY17 wI35 wI34 ||| fY18 wI34 wI33 ||| fY19 wI33 wI32 ||| fY20 wI32 0 ||| fY46 0 wI5 ||| fY47 wI5 wI4 ||| fY48 wI4 wI3 ||| fY49 wI3 wI2 ||| fY50 wI2 wI1 ||| fY51 wI1 wI0 ||| fY52 wI0 0)) from by
  dsimp [fY14,fY15,fY16,fY17,fY18,fY19,fY20,fY46,fY47,fY48,fY49,fY50,fY51,fY52,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY53 : Nat := (show Entry (keep (fY15 0 wI37 ||| fY16 wI37 wI36 ||| fY17 wI36 wI35 ||| fY18 wI35 wI34 ||| fY19 wI34 wI33 ||| fY20 wI33 wI32 ||| fY21 wI32 0 ||| fY47 0 wI5 ||| fY48 wI5 wI4 ||| fY49 wI4 wI3 ||| fY50 wI3 wI2 ||| fY51 wI2 wI1 ||| fY52 wI1 wI0 ||| fY53 wI0 0)) from by
  dsimp [fY15,fY16,fY17,fY18,fY19,fY20,fY21,fY47,fY48,fY49,fY50,fY51,fY52,fY53,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY54 : Nat := (show Entry (keep (fY16 0 wI37 ||| fY17 wI37 wI36 ||| fY18 wI36 wI35 ||| fY19 wI35 wI34 ||| fY20 wI34 wI33 ||| fY21 wI33 wI32 ||| fY22 wI32 0 ||| fY48 0 wI5 ||| fY49 wI5 wI4 ||| fY50 wI4 wI3 ||| fY51 wI3 wI2 ||| fY52 wI2 wI1 ||| fY53 wI1 wI0 ||| fY54 wI0 0)) from by
  dsimp [fY16,fY17,fY18,fY19,fY20,fY21,fY22,fY48,fY49,fY50,fY51,fY52,fY53,fY54,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY55 : Nat := (show Entry (keep (fY17 0 wI37 ||| fY18 wI37 wI36 ||| fY19 wI36 wI35 ||| fY20 wI35 wI34 ||| fY21 wI34 wI33 ||| fY22 wI33 wI32 ||| fY23 wI32 0 ||| fY49 0 wI5 ||| fY50 wI5 wI4 ||| fY51 wI4 wI3 ||| fY52 wI3 wI2 ||| fY53 wI2 wI1 ||| fY54 wI1 wI0 ||| fY55 wI0 0)) from by
  dsimp [fY17,fY18,fY19,fY20,fY21,fY22,fY23,fY49,fY50,fY51,fY52,fY53,fY54,fY55,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY56 : Nat := (show Entry (keep (fY18 0 wI37 ||| fY19 wI37 wI36 ||| fY20 wI36 wI35 ||| fY21 wI35 wI34 ||| fY22 wI34 wI33 ||| fY23 wI33 wI32 ||| fY24 wI32 0 ||| fY50 0 wI5 ||| fY51 wI5 wI4 ||| fY52 wI4 wI3 ||| fY53 wI3 wI2 ||| fY54 wI2 wI1 ||| fY55 wI1 wI0 ||| fY56 wI0 0)) from by
  dsimp [fY18,fY19,fY20,fY21,fY22,fY23,fY24,fY50,fY51,fY52,fY53,fY54,fY55,fY56,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY57 : Nat := (show Entry (keep (fY19 0 wI37 ||| fY20 wI37 wI36 ||| fY21 wI36 wI35 ||| fY22 wI35 wI34 ||| fY23 wI34 wI33 ||| fY24 wI33 wI32 ||| fY25 wI32 0 ||| fY51 0 wI5 ||| fY52 wI5 wI4 ||| fY53 wI4 wI3 ||| fY54 wI3 wI2 ||| fY55 wI2 wI1 ||| fY56 wI1 wI0 ||| fY57 wI0 0)) from by
  dsimp [fY19,fY20,fY21,fY22,fY23,fY24,fY25,fY51,fY52,fY53,fY54,fY55,fY56,fY57,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY58 : Nat := (show Entry (keep (fY20 0 wI37 ||| fY21 wI37 wI36 ||| fY22 wI36 wI35 ||| fY23 wI35 wI34 ||| fY24 wI34 wI33 ||| fY25 wI33 wI32 ||| fY26 wI32 0 ||| fY52 0 wI5 ||| fY53 wI5 wI4 ||| fY54 wI4 wI3 ||| fY55 wI3 wI2 ||| fY56 wI2 wI1 ||| fY57 wI1 wI0)) from by
  dsimp [fY20,fY21,fY22,fY23,fY24,fY25,fY26,fY52,fY53,fY54,fY55,fY56,fY57,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY59 : Nat := (show Entry (keep (fY21 0 wI37 ||| fY22 wI37 wI36 ||| fY23 wI36 wI35 ||| fY24 wI35 wI34 ||| fY25 wI34 wI33 ||| fY26 wI33 wI32 ||| fY27 wI32 0 ||| fY53 0 wI5 ||| fY54 wI5 wI4 ||| fY55 wI4 wI3 ||| fY56 wI3 wI2 ||| fY57 wI2 wI1 ||| fY59 wI0 0)) from by
  dsimp [fY21,fY22,fY23,fY24,fY25,fY26,fY27,fY53,fY54,fY55,fY56,fY57,fY59,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY60 : Nat := (show Entry (keep (fY22 0 wI37 ||| fY23 wI37 wI36 ||| fY24 wI36 wI35 ||| fY25 wI35 wI34 ||| fY26 wI34 wI33 ||| fY27 wI33 wI32 ||| fY28 wI32 0 ||| fY54 0 wI5 ||| fY55 wI5 wI4 ||| fY56 wI4 wI3 ||| fY57 wI3 wI2 ||| fY59 wI1 wI0 ||| fY60 wI0 0)) from by
  dsimp [fY22,fY23,fY24,fY25,fY26,fY27,fY28,fY54,fY55,fY56,fY57,fY59,fY60,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY61 : Nat := (show Entry (keep (fY23 0 wI37 ||| fY24 wI37 wI36 ||| fY25 wI36 wI35 ||| fY26 wI35 wI34 ||| fY27 wI34 wI33 ||| fY28 wI33 wI32 ||| fY29 wI32 0 ||| fY55 0 wI5 ||| fY56 wI5 wI4 ||| fY57 wI4 wI3 ||| fY59 wI2 wI1 ||| fY60 wI1 wI0 ||| fY61 wI0 0)) from by
  dsimp [fY23,fY24,fY25,fY26,fY27,fY28,fY29,fY55,fY56,fY57,fY59,fY60,fY61,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY62 : Nat := (show Entry (keep (fY24 0 wI37 ||| fY25 wI37 wI36 ||| fY26 wI36 wI35 ||| fY27 wI35 wI34 ||| fY28 wI34 wI33 ||| fY29 wI33 wI32 ||| fY30 wI32 0 ||| fY56 0 wI5 ||| fY57 wI5 wI4 ||| fY59 wI3 wI2 ||| fY60 wI2 wI1 ||| fY61 wI1 wI0 ||| fY62 wI0 0)) from by
  dsimp [fY24,fY25,fY26,fY27,fY28,fY29,fY30,fY56,fY57,fY59,fY60,fY61,fY62,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY63 : Nat := (show Entry (keep (fY26 wI37 wI36 ||| fY27 wI36 wI35 ||| fY28 wI35 wI34 ||| fY29 wI34 wI33 ||| fY30 wI33 wI32 ||| fY31 wI32 0 ||| fY57 0 wI5 ||| fY59 wI4 wI3 ||| fY60 wI3 wI2 ||| fY61 wI2 wI1 ||| fY62 wI1 wI0 ||| fY63 wI0 0)) from by
  dsimp [fY26,fY27,fY28,fY29,fY30,fY31,fY57,fY59,fY60,fY61,fY62,fY63,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY64 : Nat := (show Entry (keep (fY0 wI64 0 ||| fY26 0 wI37 ||| fY27 wI37 wI36 ||| fY28 wI36 wI35 ||| fY29 wI35 wI34 ||| fY30 wI34 wI33 ||| fY31 wI33 wI32 ||| fY32 wI32 0 ||| fY59 wI5 wI4 ||| fY60 wI4 wI3 ||| fY61 wI3 wI2 ||| fY62 wI2 wI1 ||| fY63 wI1 wI0 ||| fY64 wI0 0)) from by
  dsimp [fY0,fY26,fY27,fY28,fY29,fY30,fY31,fY32,fY59,fY60,fY61,fY62,fY63,fY64,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY65 : Nat := (show Entry (keep (fY0 wI65 wI64 ||| fY1 wI64 0 ||| fY27 0 wI37 ||| fY28 wI37 wI36 ||| fY29 wI36 wI35 ||| fY30 wI35 wI34 ||| fY31 wI34 wI33 ||| fY32 wI33 wI32 ||| fY33 wI32 0 ||| fY60 wI5 wI4 ||| fY61 wI4 wI3 ||| fY62 wI3 wI2 ||| fY63 wI2 wI1 ||| fY64 wI1 wI0)) from by
  dsimp [fY0,fY1,fY27,fY28,fY29,fY30,fY31,fY32,fY33,fY60,fY61,fY62,fY63,fY64,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY66 : Nat := (show Entry (keep (fY0 wI66 wI65 ||| fY1 wI65 wI64 ||| fY2 wI64 0 ||| fY28 0 wI37 ||| fY29 wI37 wI36 ||| fY30 wI36 wI35 ||| fY31 wI35 wI34 ||| fY32 wI34 wI33 ||| fY33 wI33 wI32 ||| fY34 wI32 0 ||| fY61 wI5 wI4 ||| fY62 wI4 wI3 ||| fY63 wI3 wI2 ||| fY64 wI2 wI1 ||| fY66 wI0 0)) from by
  dsimp [fY0,fY1,fY2,fY28,fY29,fY30,fY31,fY32,fY33,fY34,fY61,fY62,fY63,fY64,fY66,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY67 : Nat := (show Entry (keep (fY0 wI67 wI66 ||| fY1 wI66 wI65 ||| fY2 wI65 wI64 ||| fY3 wI64 0 ||| fY29 0 wI37 ||| fY30 wI37 wI36 ||| fY31 wI36 wI35 ||| fY32 wI35 wI34 ||| fY33 wI34 wI33 ||| fY34 wI33 wI32 ||| fY35 wI32 0 ||| fY62 wI5 wI4 ||| fY63 wI4 wI3 ||| fY64 wI3 wI2 ||| fY66 wI1 wI0 ||| fY67 wI0 0)) from by
  dsimp [fY0,fY1,fY2,fY29,fY3,fY30,fY31,fY32,fY33,fY34,fY35,fY62,fY63,fY64,fY66,fY67,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY68 : Nat := (show Entry (keep (fY0 wI68 wI67 ||| fY1 wI67 wI66 ||| fY2 wI66 wI65 ||| fY3 wI65 wI64 ||| fY4 wI64 0 ||| fY30 0 wI37 ||| fY31 wI37 wI36 ||| fY32 wI36 wI35 ||| fY33 wI35 wI34 ||| fY34 wI34 wI33 ||| fY35 wI33 wI32 ||| fY36 wI32 0 ||| fY62 0 wI5 ||| fY63 wI5 wI4 ||| fY64 wI4 wI3 ||| fY66 wI2 wI1 ||| fY67 wI1 wI0 ||| fY68 wI0 0)) from by
  dsimp [fY0,fY1,fY2,fY3,fY30,fY31,fY32,fY33,fY34,fY35,fY36,fY4,fY62,fY63,fY64,fY66,fY67,fY68,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY69 : Nat := (show Entry (keep (fY0 wI69 wI68 ||| fY1 wI68 wI67 ||| fY2 wI67 wI66 ||| fY3 wI66 wI65 ||| fY4 wI65 wI64 ||| fY5 wI64 0 ||| fY31 0 wI37 ||| fY32 wI37 wI36 ||| fY33 wI36 wI35 ||| fY34 wI35 wI34 ||| fY35 wI34 wI33 ||| fY36 wI33 wI32 ||| fY37 wI32 0 ||| fY63 0 wI5 ||| fY64 wI5 wI4 ||| fY66 wI3 wI2 ||| fY67 wI2 wI1 ||| fY68 wI1 wI0 ||| fY69 wI0 0)) from by
  dsimp [fY0,fY1,fY2,fY3,fY31,fY32,fY33,fY34,fY35,fY36,fY37,fY4,fY5,fY63,fY64,fY66,fY67,fY68,fY69,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY70 : Nat := (show Entry (keep (fY0 0 wI69 ||| fY1 wI69 wI68 ||| fY2 wI68 wI67 ||| fY3 wI67 wI66 ||| fY4 wI66 wI65 ||| fY5 wI65 wI64 ||| fY6 wI64 0 ||| fY32 0 wI37 ||| fY33 wI37 wI36 ||| fY34 wI36 wI35 ||| fY35 wI35 wI34 ||| fY36 wI34 wI33 ||| fY37 wI33 wI32 ||| fY38 wI32 0 ||| fY64 0 wI5 ||| fY66 wI4 wI3 ||| fY67 wI3 wI2 ||| fY68 wI2 wI1 ||| fY69 wI1 wI0)) from by
  dsimp [fY0,fY1,fY2,fY3,fY32,fY33,fY34,fY35,fY36,fY37,fY38,fY4,fY5,fY6,fY64,fY66,fY67,fY68,fY69,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY71 : Nat := (show Entry (keep (fY2 wI69 wI68 ||| fY3 wI68 wI67 ||| fY4 wI67 wI66 ||| fY5 wI66 wI65 ||| fY6 wI65 wI64 ||| fY7 wI64 0 ||| fY34 wI37 wI36 ||| fY35 wI36 wI35 ||| fY36 wI35 wI34 ||| fY37 wI34 wI33 ||| fY38 wI33 wI32 ||| fY39 wI32 0 ||| fY66 wI5 wI4 ||| fY67 wI4 wI3 ||| fY68 wI3 wI2 ||| fY69 wI2 wI1 ||| fY71 wI0 0)) from by
  dsimp [fY2,fY3,fY34,fY35,fY36,fY37,fY38,fY39,fY4,fY5,fY6,fY66,fY67,fY68,fY69,fY7,fY71,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY72 : Nat := (show Entry (keep (fY2 0 wI69 ||| fY3 wI69 wI68 ||| fY4 wI68 wI67 ||| fY5 wI67 wI66 ||| fY6 wI66 wI65 ||| fY7 wI65 wI64 ||| fY8 wI64 0 ||| fY34 0 wI37 ||| fY35 wI37 wI36 ||| fY36 wI36 wI35 ||| fY37 wI35 wI34 ||| fY38 wI34 wI33 ||| fY39 wI33 wI32 ||| fY40 wI32 0 ||| fY67 wI5 wI4 ||| fY68 wI4 wI3 ||| fY69 wI3 wI2 ||| fY71 wI1 wI0 ||| fY72 wI0 0)) from by
  dsimp [fY2,fY3,fY34,fY35,fY36,fY37,fY38,fY39,fY4,fY40,fY5,fY6,fY67,fY68,fY69,fY7,fY71,fY72,fY8,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY73 : Nat := (show Entry (keep (fY4 wI69 wI68 ||| fY5 wI68 wI67 ||| fY6 wI67 wI66 ||| fY7 wI66 wI65 ||| fY8 wI65 wI64 ||| fY9 wI64 0 ||| fY35 0 wI37 ||| fY36 wI37 wI36 ||| fY37 wI36 wI35 ||| fY38 wI35 wI34 ||| fY39 wI34 wI33 ||| fY40 wI33 wI32 ||| fY41 wI32 0 ||| fY68 wI5 wI4 ||| fY69 wI4 wI3 ||| fY71 wI2 wI1 ||| fY72 wI1 wI0 ||| fY73 wI0 0)) from by
  dsimp [fY35,fY36,fY37,fY38,fY39,fY4,fY40,fY41,fY5,fY6,fY68,fY69,fY7,fY71,fY72,fY73,fY8,fY9,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY74 : Nat := (show Entry (keep (fY5 wI69 wI68 ||| fY6 wI68 wI67 ||| fY7 wI67 wI66 ||| fY8 wI66 wI65 ||| fY9 wI65 wI64 ||| fY10 wI64 0 ||| fY37 wI37 wI36 ||| fY38 wI36 wI35 ||| fY39 wI35 wI34 ||| fY40 wI34 wI33 ||| fY41 wI33 wI32 ||| fY42 wI32 0 ||| fY68 0 wI5 ||| fY69 wI5 wI4 ||| fY71 wI3 wI2 ||| fY72 wI2 wI1 ||| fY73 wI1 wI0)) from by
  dsimp [fY10,fY37,fY38,fY39,fY40,fY41,fY42,fY5,fY6,fY68,fY69,fY7,fY71,fY72,fY73,fY8,fY9,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY75 : Nat := (show Entry (keep (fY5 0 wI69 ||| fY6 wI69 wI68 ||| fY7 wI68 wI67 ||| fY8 wI67 wI66 ||| fY9 wI66 wI65 ||| fY10 wI65 wI64 ||| fY11 wI64 0 ||| fY38 wI37 wI36 ||| fY39 wI36 wI35 ||| fY40 wI35 wI34 ||| fY41 wI34 wI33 ||| fY42 wI33 wI32 ||| fY43 wI32 0 ||| fY69 0 wI5 ||| fY71 wI4 wI3 ||| fY72 wI3 wI2 ||| fY73 wI2 wI1 ||| fY75 wI0 0)) from by
  dsimp [fY10,fY11,fY38,fY39,fY40,fY41,fY42,fY43,fY5,fY6,fY69,fY7,fY71,fY72,fY73,fY75,fY8,fY9,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY76 : Nat := (show Entry (keep (fY7 wI69 wI68 ||| fY8 wI68 wI67 ||| fY9 wI67 wI66 ||| fY10 wI66 wI65 ||| fY11 wI65 wI64 ||| fY12 wI64 0 ||| fY38 0 wI37 ||| fY39 wI37 wI36 ||| fY40 wI36 wI35 ||| fY41 wI35 wI34 ||| fY42 wI34 wI33 ||| fY43 wI33 wI32 ||| fY44 wI32 0 ||| fY71 wI5 wI4 ||| fY72 wI4 wI3 ||| fY73 wI3 wI2 ||| fY75 wI1 wI0 ||| fY76 wI0 0)) from by
  dsimp [fY10,fY11,fY12,fY38,fY39,fY40,fY41,fY42,fY43,fY44,fY7,fY71,fY72,fY73,fY75,fY76,fY8,fY9,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY77 : Nat := (show Entry (keep (fY8 wI69 wI68 ||| fY9 wI68 wI67 ||| fY10 wI67 wI66 ||| fY11 wI66 wI65 ||| fY12 wI65 wI64 ||| fY13 wI64 0 ||| fY39 0 wI37 ||| fY40 wI37 wI36 ||| fY41 wI36 wI35 ||| fY42 wI35 wI34 ||| fY43 wI34 wI33 ||| fY44 wI33 wI32 ||| fY45 wI32 0 ||| fY72 wI5 wI4 ||| fY73 wI4 wI3 ||| fY75 wI2 wI1 ||| fY76 wI1 wI0 ||| fY77 wI0 0)) from by
  dsimp [fY10,fY11,fY12,fY13,fY39,fY40,fY41,fY42,fY43,fY44,fY45,fY72,fY73,fY75,fY76,fY77,fY8,fY9,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY78 : Nat := (show Entry (keep (fY9 wI69 wI68 ||| fY10 wI68 wI67 ||| fY11 wI67 wI66 ||| fY12 wI66 wI65 ||| fY13 wI65 wI64 ||| fY14 wI64 0 ||| fY40 0 wI37 ||| fY41 wI37 wI36 ||| fY42 wI36 wI35 ||| fY43 wI35 wI34 ||| fY44 wI34 wI33 ||| fY45 wI33 wI32 ||| fY46 wI32 0 ||| fY73 wI5 wI4 ||| fY75 wI3 wI2 ||| fY76 wI2 wI1 ||| fY77 wI1 wI0)) from by
  dsimp [fY10,fY11,fY12,fY13,fY14,fY40,fY41,fY42,fY43,fY44,fY45,fY46,fY73,fY75,fY76,fY77,fY9,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY79 : Nat := (show Entry (keep (fY10 wI69 wI68 ||| fY11 wI68 wI67 ||| fY12 wI67 wI66 ||| fY13 wI66 wI65 ||| fY14 wI65 wI64 ||| fY15 wI64 0 ||| fY42 wI37 wI36 ||| fY43 wI36 wI35 ||| fY44 wI35 wI34 ||| fY45 wI34 wI33 ||| fY46 wI33 wI32 ||| fY47 wI32 0 ||| fY73 0 wI5 ||| fY75 wI4 wI3 ||| fY76 wI3 wI2 ||| fY77 wI2 wI1 ||| fY79 wI0 0)) from by
  dsimp [fY10,fY11,fY12,fY13,fY14,fY15,fY42,fY43,fY44,fY45,fY46,fY47,fY73,fY75,fY76,fY77,fY79,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY80 : Nat := (show Entry (keep (fY11 wI69 wI68 ||| fY12 wI68 wI67 ||| fY13 wI67 wI66 ||| fY14 wI66 wI65 ||| fY15 wI65 wI64 ||| fY16 wI64 0 ||| fY43 wI37 wI36 ||| fY44 wI36 wI35 ||| fY45 wI35 wI34 ||| fY46 wI34 wI33 ||| fY47 wI33 wI32 ||| fY48 wI32 0 ||| fY75 wI5 wI4 ||| fY76 wI4 wI3 ||| fY77 wI3 wI2 ||| fY79 wI1 wI0 ||| fY80 wI0 0)) from by
  dsimp [fY11,fY12,fY13,fY14,fY15,fY16,fY43,fY44,fY45,fY46,fY47,fY48,fY75,fY76,fY77,fY79,fY80,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY81 : Nat := (show Entry (keep (fY12 wI69 wI68 ||| fY13 wI68 wI67 ||| fY14 wI67 wI66 ||| fY15 wI66 wI65 ||| fY16 wI65 wI64 ||| fY17 wI64 0 ||| fY43 0 wI37 ||| fY44 wI37 wI36 ||| fY45 wI36 wI35 ||| fY46 wI35 wI34 ||| fY47 wI34 wI33 ||| fY48 wI33 wI32 ||| fY49 wI32 0 ||| fY76 wI5 wI4 ||| fY77 wI4 wI3 ||| fY79 wI2 wI1 ||| fY80 wI1 wI0 ||| fY81 wI0 0)) from by
  dsimp [fY12,fY13,fY14,fY15,fY16,fY17,fY43,fY44,fY45,fY46,fY47,fY48,fY49,fY76,fY77,fY79,fY80,fY81,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY82 : Nat := (show Entry (keep (fY13 wI69 wI68 ||| fY14 wI68 wI67 ||| fY15 wI67 wI66 ||| fY16 wI66 wI65 ||| fY17 wI65 wI64 ||| fY18 wI64 0 ||| fY44 0 wI37 ||| fY45 wI37 wI36 ||| fY46 wI36 wI35 ||| fY47 wI35 wI34 ||| fY48 wI34 wI33 ||| fY49 wI33 wI32 ||| fY50 wI32 0 ||| fY77 wI5 wI4 ||| fY79 wI3 wI2 ||| fY80 wI2 wI1 ||| fY81 wI1 wI0)) from by
  dsimp [fY13,fY14,fY15,fY16,fY17,fY18,fY44,fY45,fY46,fY47,fY48,fY49,fY50,fY77,fY79,fY80,fY81,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY83 : Nat := (show Entry (keep (fY14 wI69 wI68 ||| fY15 wI68 wI67 ||| fY16 wI67 wI66 ||| fY17 wI66 wI65 ||| fY18 wI65 wI64 ||| fY19 wI64 0 ||| fY45 0 wI37 ||| fY46 wI37 wI36 ||| fY47 wI36 wI35 ||| fY48 wI35 wI34 ||| fY49 wI34 wI33 ||| fY50 wI33 wI32 ||| fY51 wI32 0 ||| fY77 0 wI5 ||| fY79 wI4 wI3 ||| fY80 wI3 wI2 ||| fY81 wI2 wI1 ||| fY83 wI0 0)) from by
  dsimp [fY14,fY15,fY16,fY17,fY18,fY19,fY45,fY46,fY47,fY48,fY49,fY50,fY51,fY77,fY79,fY80,fY81,fY83,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY84 : Nat := (show Entry (keep (fY15 wI69 wI68 ||| fY16 wI68 wI67 ||| fY17 wI67 wI66 ||| fY18 wI66 wI65 ||| fY19 wI65 wI64 ||| fY20 wI64 0 ||| fY46 0 wI37 ||| fY47 wI37 wI36 ||| fY48 wI36 wI35 ||| fY49 wI35 wI34 ||| fY50 wI34 wI33 ||| fY51 wI33 wI32 ||| fY52 wI32 0 ||| fY79 wI5 wI4 ||| fY80 wI4 wI3 ||| fY81 wI3 wI2 ||| fY83 wI1 wI0 ||| fY84 wI0 0)) from by
  dsimp [fY15,fY16,fY17,fY18,fY19,fY20,fY46,fY47,fY48,fY49,fY50,fY51,fY52,fY79,fY80,fY81,fY83,fY84,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY85 : Nat := (show Entry (keep (fY16 wI69 wI68 ||| fY17 wI68 wI67 ||| fY18 wI67 wI66 ||| fY19 wI66 wI65 ||| fY20 wI65 wI64 ||| fY21 wI64 0 ||| fY47 0 wI37 ||| fY48 wI37 wI36 ||| fY49 wI36 wI35 ||| fY50 wI35 wI34 ||| fY51 wI34 wI33 ||| fY52 wI33 wI32 ||| fY53 wI32 0 ||| fY80 wI5 wI4 ||| fY81 wI4 wI3 ||| fY83 wI2 wI1 ||| fY84 wI1 wI0)) from by
  dsimp [fY16,fY17,fY18,fY19,fY20,fY21,fY47,fY48,fY49,fY50,fY51,fY52,fY53,fY80,fY81,fY83,fY84,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY86 : Nat := (show Entry (keep (fY17 wI69 wI68 ||| fY18 wI68 wI67 ||| fY19 wI67 wI66 ||| fY20 wI66 wI65 ||| fY21 wI65 wI64 ||| fY22 wI64 0 ||| fY48 0 wI37 ||| fY49 wI37 wI36 ||| fY50 wI36 wI35 ||| fY51 wI35 wI34 ||| fY52 wI34 wI33 ||| fY53 wI33 wI32 ||| fY54 wI32 0 ||| fY80 0 wI5 ||| fY81 wI5 wI4 ||| fY83 wI3 wI2 ||| fY84 wI2 wI1 ||| fY86 wI0 0)) from by
  dsimp [fY17,fY18,fY19,fY20,fY21,fY22,fY48,fY49,fY50,fY51,fY52,fY53,fY54,fY80,fY81,fY83,fY84,fY86,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY87 : Nat := (show Entry (keep (fY18 wI69 wI68 ||| fY19 wI68 wI67 ||| fY20 wI67 wI66 ||| fY21 wI66 wI65 ||| fY22 wI65 wI64 ||| fY23 wI64 0 ||| fY49 0 wI37 ||| fY50 wI37 wI36 ||| fY51 wI36 wI35 ||| fY52 wI35 wI34 ||| fY53 wI34 wI33 ||| fY54 wI33 wI32 ||| fY55 wI32 0 ||| fY81 0 wI5 ||| fY83 wI4 wI3 ||| fY84 wI3 wI2 ||| fY86 wI1 wI0 ||| fY87 wI0 0)) from by
  dsimp [fY18,fY19,fY20,fY21,fY22,fY23,fY49,fY50,fY51,fY52,fY53,fY54,fY55,fY81,fY83,fY84,fY86,fY87,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY88 : Nat := (show Entry (keep (fY19 wI69 wI68 ||| fY20 wI68 wI67 ||| fY21 wI67 wI66 ||| fY22 wI66 wI65 ||| fY23 wI65 wI64 ||| fY24 wI64 0 ||| fY50 0 wI37 ||| fY51 wI37 wI36 ||| fY52 wI36 wI35 ||| fY53 wI35 wI34 ||| fY54 wI34 wI33 ||| fY55 wI33 wI32 ||| fY56 wI32 0 ||| fY83 wI5 wI4 ||| fY84 wI4 wI3 ||| fY86 wI2 wI1 ||| fY87 wI1 wI0)) from by
  dsimp [fY19,fY20,fY21,fY22,fY23,fY24,fY50,fY51,fY52,fY53,fY54,fY55,fY56,fY83,fY84,fY86,fY87,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY89 : Nat := (show Entry (keep (fY20 wI69 wI68 ||| fY21 wI68 wI67 ||| fY22 wI67 wI66 ||| fY23 wI66 wI65 ||| fY24 wI65 wI64 ||| fY25 wI64 0 ||| fY51 0 wI37 ||| fY52 wI37 wI36 ||| fY53 wI36 wI35 ||| fY54 wI35 wI34 ||| fY55 wI34 wI33 ||| fY56 wI33 wI32 ||| fY57 wI32 0 ||| fY84 wI5 wI4 ||| fY86 wI3 wI2 ||| fY87 wI2 wI1 ||| fY89 wI0 0)) from by
  dsimp [fY20,fY21,fY22,fY23,fY24,fY25,fY51,fY52,fY53,fY54,fY55,fY56,fY57,fY84,fY86,fY87,fY89,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY90 : Nat := (show Entry (keep (fY21 wI69 wI68 ||| fY22 wI68 wI67 ||| fY23 wI67 wI66 ||| fY24 wI66 wI65 ||| fY25 wI65 wI64 ||| fY26 wI64 0 ||| fY52 0 wI37 ||| fY53 wI37 wI36 ||| fY54 wI36 wI35 ||| fY55 wI35 wI34 ||| fY56 wI34 wI33 ||| fY57 wI33 wI32 ||| fY84 0 wI5 ||| fY86 wI4 wI3 ||| fY87 wI3 wI2 ||| fY89 wI1 wI0 ||| fY90 wI0 0)) from by
  dsimp [fY21,fY22,fY23,fY24,fY25,fY26,fY52,fY53,fY54,fY55,fY56,fY57,fY84,fY86,fY87,fY89,fY90,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY91 : Nat := (show Entry (keep (fY22 wI69 wI68 ||| fY23 wI68 wI67 ||| fY24 wI67 wI66 ||| fY25 wI66 wI65 ||| fY26 wI65 wI64 ||| fY27 wI64 0 ||| fY53 0 wI37 ||| fY54 wI37 wI36 ||| fY55 wI36 wI35 ||| fY56 wI35 wI34 ||| fY57 wI34 wI33 ||| fY59 wI32 0 ||| fY86 wI5 wI4 ||| fY87 wI4 wI3 ||| fY89 wI2 wI1 ||| fY90 wI1 wI0)) from by
  dsimp [fY22,fY23,fY24,fY25,fY26,fY27,fY53,fY54,fY55,fY56,fY57,fY59,fY86,fY87,fY89,fY90,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY92 : Nat := (show Entry (keep (fY23 wI69 wI68 ||| fY24 wI68 wI67 ||| fY25 wI67 wI66 ||| fY26 wI66 wI65 ||| fY27 wI65 wI64 ||| fY28 wI64 0 ||| fY54 0 wI37 ||| fY55 wI37 wI36 ||| fY56 wI36 wI35 ||| fY57 wI35 wI34 ||| fY59 wI33 wI32 ||| fY60 wI32 0 ||| fY87 wI5 wI4 ||| fY89 wI3 wI2 ||| fY90 wI2 wI1 ||| fY92 wI0 0)) from by
  dsimp [fY23,fY24,fY25,fY26,fY27,fY28,fY54,fY55,fY56,fY57,fY59,fY60,fY87,fY89,fY90,fY92,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY93 : Nat := (show Entry (keep (fY24 wI69 wI68 ||| fY25 wI68 wI67 ||| fY26 wI67 wI66 ||| fY27 wI66 wI65 ||| fY28 wI65 wI64 ||| fY29 wI64 0 ||| fY55 0 wI37 ||| fY56 wI37 wI36 ||| fY57 wI36 wI35 ||| fY59 wI34 wI33 ||| fY60 wI33 wI32 ||| fY61 wI32 0 ||| fY87 0 wI5 ||| fY89 wI4 wI3 ||| fY90 wI3 wI2 ||| fY92 wI1 wI0)) from by
  dsimp [fY24,fY25,fY26,fY27,fY28,fY29,fY55,fY56,fY57,fY59,fY60,fY61,fY87,fY89,fY90,fY92,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY94 : Nat := (show Entry (keep (fY25 wI69 wI68 ||| fY26 wI68 wI67 ||| fY27 wI67 wI66 ||| fY28 wI66 wI65 ||| fY29 wI65 wI64 ||| fY30 wI64 0 ||| fY56 0 wI37 ||| fY57 wI37 wI36 ||| fY59 wI35 wI34 ||| fY60 wI34 wI33 ||| fY61 wI33 wI32 ||| fY62 wI32 0 ||| fY89 wI5 wI4 ||| fY90 wI4 wI3 ||| fY92 wI2 wI1 ||| fY94 wI0 0)) from by
  dsimp [fY25,fY26,fY27,fY28,fY29,fY30,fY56,fY57,fY59,fY60,fY61,fY62,fY89,fY90,fY92,fY94,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY95 : Nat := (show Entry (keep (fY26 wI69 wI68 ||| fY27 wI68 wI67 ||| fY28 wI67 wI66 ||| fY29 wI66 wI65 ||| fY30 wI65 wI64 ||| fY31 wI64 0 ||| fY57 0 wI37 ||| fY59 wI36 wI35 ||| fY60 wI35 wI34 ||| fY61 wI34 wI33 ||| fY62 wI33 wI32 ||| fY63 wI32 0 ||| fY90 wI5 wI4 ||| fY92 wI3 wI2 ||| fY94 wI1 wI0 ||| fY95 wI0 0)) from by
  dsimp [fY26,fY27,fY28,fY29,fY30,fY31,fY57,fY59,fY60,fY61,fY62,fY63,fY90,fY92,fY94,fY95,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY96 : Nat := (show Entry (keep (fY0 wI96 0 ||| fY27 wI69 wI68 ||| fY28 wI68 wI67 ||| fY29 wI67 wI66 ||| fY30 wI66 wI65 ||| fY31 wI65 wI64 ||| fY32 wI64 0 ||| fY59 wI37 wI36 ||| fY60 wI36 wI35 ||| fY61 wI35 wI34 ||| fY62 wI34 wI33 ||| fY63 wI33 wI32 ||| fY64 wI32 0 ||| fY90 0 wI5 ||| fY92 wI4 wI3 ||| fY94 wI2 wI1 ||| fY95 wI1 wI0)) from by
  dsimp [fY0,fY27,fY28,fY29,fY30,fY31,fY32,fY59,fY60,fY61,fY62,fY63,fY64,fY90,fY92,fY94,fY95,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY97 : Nat := (show Entry (keep (fY0 wI97 wI96 ||| fY1 wI96 0 ||| fY28 wI69 wI68 ||| fY29 wI68 wI67 ||| fY30 wI67 wI66 ||| fY31 wI66 wI65 ||| fY32 wI65 wI64 ||| fY33 wI64 0 ||| fY60 wI37 wI36 ||| fY61 wI36 wI35 ||| fY62 wI35 wI34 ||| fY63 wI34 wI33 ||| fY64 wI33 wI32 ||| fY92 wI5 wI4 ||| fY94 wI3 wI2 ||| fY95 wI2 wI1 ||| fY97 wI0 0)) from by
  dsimp [fY0,fY1,fY28,fY29,fY30,fY31,fY32,fY33,fY60,fY61,fY62,fY63,fY64,fY92,fY94,fY95,fY97,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY98 : Nat := (show Entry (keep (fY0 wI98 wI97 ||| fY1 wI97 wI96 ||| fY2 wI96 0 ||| fY29 wI69 wI68 ||| fY30 wI68 wI67 ||| fY31 wI67 wI66 ||| fY32 wI66 wI65 ||| fY33 wI65 wI64 ||| fY34 wI64 0 ||| fY61 wI37 wI36 ||| fY62 wI36 wI35 ||| fY63 wI35 wI34 ||| fY64 wI34 wI33 ||| fY66 wI32 0 ||| fY94 wI4 wI3 ||| fY95 wI3 wI2 ||| fY97 wI1 wI0 ||| fY98 wI0 0)) from by
  dsimp [fY0,fY1,fY2,fY29,fY30,fY31,fY32,fY33,fY34,fY61,fY62,fY63,fY64,fY66,fY94,fY95,fY97,fY98,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY99 : Nat := (show Entry (keep (fY0 wI99 wI98 ||| fY1 wI98 wI97 ||| fY2 wI97 wI96 ||| fY3 wI96 0 ||| fY30 wI69 wI68 ||| fY31 wI68 wI67 ||| fY32 wI67 wI66 ||| fY33 wI66 wI65 ||| fY34 wI65 wI64 ||| fY35 wI64 0 ||| fY62 wI37 wI36 ||| fY63 wI36 wI35 ||| fY64 wI35 wI34 ||| fY66 wI33 wI32 ||| fY67 wI32 0 ||| fY94 wI5 wI4 ||| fY95 wI4 wI3 ||| fY97 wI2 wI1 ||| fY98 wI1 wI0)) from by
  dsimp [fY0,fY1,fY2,fY3,fY30,fY31,fY32,fY33,fY34,fY35,fY62,fY63,fY64,fY66,fY67,fY94,fY95,fY97,fY98,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY100 : Nat := (show Entry (keep (fY0 wI100 wI99 ||| fY1 wI99 wI98 ||| fY2 wI98 wI97 ||| fY3 wI97 wI96 ||| fY4 wI96 0 ||| fY31 wI69 wI68 ||| fY32 wI68 wI67 ||| fY33 wI67 wI66 ||| fY34 wI66 wI65 ||| fY35 wI65 wI64 ||| fY36 wI64 0 ||| fY62 0 wI37 ||| fY63 wI37 wI36 ||| fY64 wI36 wI35 ||| fY66 wI34 wI33 ||| fY67 wI33 wI32 ||| fY68 wI32 0 ||| fY95 wI5 wI4 ||| fY97 wI3 wI2 ||| fY98 wI2 wI1 ||| fY100 wI0 0)) from by
  dsimp [fY0,fY1,fY100,fY2,fY3,fY31,fY32,fY33,fY34,fY35,fY36,fY4,fY62,fY63,fY64,fY66,fY67,fY68,fY95,fY97,fY98,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY101 : Nat := (show Entry (keep (fY0 wI101 wI100 ||| fY1 wI100 wI99 ||| fY2 wI99 wI98 ||| fY3 wI98 wI97 ||| fY4 wI97 wI96 ||| fY5 wI96 0 ||| fY31 0 wI69 ||| fY32 wI69 wI68 ||| fY33 wI68 wI67 ||| fY34 wI67 wI66 ||| fY35 wI66 wI65 ||| fY36 wI65 wI64 ||| fY37 wI64 0 ||| fY63 0 wI37 ||| fY64 wI37 wI36 ||| fY66 wI35 wI34 ||| fY67 wI34 wI33 ||| fY68 wI33 wI32 ||| fY69 wI32 0 ||| fY95 0 wI5 ||| fY97 wI4 wI3 ||| fY98 wI3 wI2 ||| fY100 wI1 wI0)) from by
  dsimp [fY0,fY1,fY100,fY2,fY3,fY31,fY32,fY33,fY34,fY35,fY36,fY37,fY4,fY5,fY63,fY64,fY66,fY67,fY68,fY69,fY95,fY97,fY98,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY102 : Nat := (show Entry (keep (fY1 wI101 wI100 ||| fY2 wI100 wI99 ||| fY3 wI99 wI98 ||| fY4 wI98 wI97 ||| fY5 wI97 wI96 ||| fY6 wI96 0 ||| fY33 wI69 wI68 ||| fY34 wI68 wI67 ||| fY35 wI67 wI66 ||| fY36 wI66 wI65 ||| fY37 wI65 wI64 ||| fY38 wI64 0 ||| fY64 0 wI37 ||| fY66 wI36 wI35 ||| fY67 wI35 wI34 ||| fY68 wI34 wI33 ||| fY69 wI33 wI32 ||| fY97 wI5 wI4 ||| fY98 wI4 wI3 ||| fY100 wI2 wI1 ||| fY102 wI0 0)) from by
  dsimp [fY1,fY100,fY102,fY2,fY3,fY33,fY34,fY35,fY36,fY37,fY38,fY4,fY5,fY6,fY64,fY66,fY67,fY68,fY69,fY97,fY98,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY103 : Nat := (show Entry (keep (fY2 wI101 wI100 ||| fY3 wI100 wI99 ||| fY4 wI99 wI98 ||| fY5 wI98 wI97 ||| fY6 wI97 wI96 ||| fY7 wI96 0 ||| fY34 wI69 wI68 ||| fY35 wI68 wI67 ||| fY36 wI67 wI66 ||| fY37 wI66 wI65 ||| fY38 wI65 wI64 ||| fY39 wI64 0 ||| fY66 wI37 wI36 ||| fY67 wI36 wI35 ||| fY68 wI35 wI34 ||| fY69 wI34 wI33 ||| fY71 wI32 0 ||| fY98 wI5 wI4 ||| fY100 wI3 wI2 ||| fY102 wI1 wI0 ||| fY103 wI0 0)) from by
  dsimp [fY100,fY102,fY103,fY2,fY3,fY34,fY35,fY36,fY37,fY38,fY39,fY4,fY5,fY6,fY66,fY67,fY68,fY69,fY7,fY71,fY98,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY104 : Nat := (show Entry (keep (fY3 wI101 wI100 ||| fY4 wI100 wI99 ||| fY5 wI99 wI98 ||| fY6 wI98 wI97 ||| fY7 wI97 wI96 ||| fY8 wI96 0 ||| fY35 wI69 wI68 ||| fY36 wI68 wI67 ||| fY37 wI67 wI66 ||| fY38 wI66 wI65 ||| fY39 wI65 wI64 ||| fY40 wI64 0 ||| fY67 wI37 wI36 ||| fY68 wI36 wI35 ||| fY69 wI35 wI34 ||| fY71 wI33 wI32 ||| fY72 wI32 0 ||| fY98 0 wI5 ||| fY100 wI4 wI3 ||| fY102 wI2 wI1 ||| fY103 wI1 wI0)) from by
  dsimp [fY100,fY102,fY103,fY3,fY35,fY36,fY37,fY38,fY39,fY4,fY40,fY5,fY6,fY67,fY68,fY69,fY7,fY71,fY72,fY8,fY98,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY105 : Nat := (show Entry (keep (fY4 wI101 wI100 ||| fY5 wI100 wI99 ||| fY6 wI99 wI98 ||| fY7 wI98 wI97 ||| fY8 wI97 wI96 ||| fY9 wI96 0 ||| fY36 wI69 wI68 ||| fY37 wI68 wI67 ||| fY38 wI67 wI66 ||| fY39 wI66 wI65 ||| fY40 wI65 wI64 ||| fY41 wI64 0 ||| fY68 wI37 wI36 ||| fY69 wI36 wI35 ||| fY71 wI34 wI33 ||| fY72 wI33 wI32 ||| fY73 wI32 0 ||| fY100 wI5 wI4 ||| fY102 wI3 wI2 ||| fY103 wI2 wI1 ||| fY105 wI0 0)) from by
  dsimp [fY100,fY102,fY103,fY105,fY36,fY37,fY38,fY39,fY4,fY40,fY41,fY5,fY6,fY68,fY69,fY7,fY71,fY72,fY73,fY8,fY9,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY106 : Nat := (show Entry (keep (fY5 wI101 wI100 ||| fY6 wI100 wI99 ||| fY7 wI99 wI98 ||| fY8 wI98 wI97 ||| fY9 wI97 wI96 ||| fY10 wI96 0 ||| fY37 wI69 wI68 ||| fY38 wI68 wI67 ||| fY39 wI67 wI66 ||| fY40 wI66 wI65 ||| fY41 wI65 wI64 ||| fY42 wI64 0 ||| fY68 0 wI37 ||| fY69 wI37 wI36 ||| fY71 wI35 wI34 ||| fY72 wI34 wI33 ||| fY73 wI33 wI32 ||| fY100 0 wI5 ||| fY102 wI4 wI3 ||| fY103 wI3 wI2 ||| fY105 wI1 wI0)) from by
  dsimp [fY10,fY100,fY102,fY103,fY105,fY37,fY38,fY39,fY40,fY41,fY42,fY5,fY6,fY68,fY69,fY7,fY71,fY72,fY73,fY8,fY9,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY107 : Nat := (show Entry (keep (fY6 wI101 wI100 ||| fY7 wI100 wI99 ||| fY8 wI99 wI98 ||| fY9 wI98 wI97 ||| fY10 wI97 wI96 ||| fY11 wI96 0 ||| fY38 wI69 wI68 ||| fY39 wI68 wI67 ||| fY40 wI67 wI66 ||| fY41 wI66 wI65 ||| fY42 wI65 wI64 ||| fY43 wI64 0 ||| fY69 0 wI37 ||| fY71 wI36 wI35 ||| fY72 wI35 wI34 ||| fY73 wI34 wI33 ||| fY75 wI32 0 ||| fY102 wI5 wI4 ||| fY103 wI4 wI3 ||| fY105 wI2 wI1 ||| fY107 wI0 0)) from by
  dsimp [fY10,fY102,fY103,fY105,fY107,fY11,fY38,fY39,fY40,fY41,fY42,fY43,fY6,fY69,fY7,fY71,fY72,fY73,fY75,fY8,fY9,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY108 : Nat := (show Entry (keep (fY7 wI101 wI100 ||| fY8 wI100 wI99 ||| fY9 wI99 wI98 ||| fY10 wI98 wI97 ||| fY11 wI97 wI96 ||| fY12 wI96 0 ||| fY39 wI69 wI68 ||| fY40 wI68 wI67 ||| fY41 wI67 wI66 ||| fY42 wI66 wI65 ||| fY43 wI65 wI64 ||| fY44 wI64 0 ||| fY71 wI37 wI36 ||| fY72 wI36 wI35 ||| fY73 wI35 wI34 ||| fY75 wI33 wI32 ||| fY76 wI32 0 ||| fY103 wI5 wI4 ||| fY105 wI3 wI2 ||| fY107 wI1 wI0)) from by
  dsimp [fY10,fY103,fY105,fY107,fY11,fY12,fY39,fY40,fY41,fY42,fY43,fY44,fY7,fY71,fY72,fY73,fY75,fY76,fY8,fY9,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY109 : Nat := (show Entry (keep (fY8 wI101 wI100 ||| fY9 wI100 wI99 ||| fY10 wI99 wI98 ||| fY11 wI98 wI97 ||| fY12 wI97 wI96 ||| fY13 wI96 0 ||| fY40 wI69 wI68 ||| fY41 wI68 wI67 ||| fY42 wI67 wI66 ||| fY43 wI66 wI65 ||| fY44 wI65 wI64 ||| fY45 wI64 0 ||| fY72 wI37 wI36 ||| fY73 wI36 wI35 ||| fY75 wI34 wI33 ||| fY76 wI33 wI32 ||| fY77 wI32 0 ||| fY103 0 wI5 ||| fY105 wI4 wI3 ||| fY107 wI2 wI1 ||| fY109 wI0 0)) from by
  dsimp [fY10,fY103,fY105,fY107,fY109,fY11,fY12,fY13,fY40,fY41,fY42,fY43,fY44,fY45,fY72,fY73,fY75,fY76,fY77,fY8,fY9,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY110 : Nat := (show Entry (keep (fY9 wI101 wI100 ||| fY10 wI100 wI99 ||| fY11 wI99 wI98 ||| fY12 wI98 wI97 ||| fY13 wI97 wI96 ||| fY14 wI96 0 ||| fY41 wI69 wI68 ||| fY42 wI68 wI67 ||| fY43 wI67 wI66 ||| fY44 wI66 wI65 ||| fY45 wI65 wI64 ||| fY46 wI64 0 ||| fY73 wI37 wI36 ||| fY75 wI35 wI34 ||| fY76 wI34 wI33 ||| fY77 wI33 wI32 ||| fY105 wI5 wI4 ||| fY107 wI3 wI2 ||| fY109 wI1 wI0 ||| fY110 wI0 0)) from by
  dsimp [fY10,fY105,fY107,fY109,fY11,fY110,fY12,fY13,fY14,fY41,fY42,fY43,fY44,fY45,fY46,fY73,fY75,fY76,fY77,fY9,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY111 : Nat := (show Entry (keep (fY10 wI101 wI100 ||| fY11 wI100 wI99 ||| fY12 wI99 wI98 ||| fY13 wI98 wI97 ||| fY14 wI97 wI96 ||| fY15 wI96 0 ||| fY42 wI69 wI68 ||| fY43 wI68 wI67 ||| fY44 wI67 wI66 ||| fY45 wI66 wI65 ||| fY46 wI65 wI64 ||| fY47 wI64 0 ||| fY73 0 wI37 ||| fY75 wI36 wI35 ||| fY76 wI35 wI34 ||| fY77 wI34 wI33 ||| fY79 wI32 0 ||| fY105 0 wI5 ||| fY107 wI4 wI3 ||| fY109 wI2 wI1 ||| fY110 wI1 wI0)) from by
  dsimp [fY10,fY105,fY107,fY109,fY11,fY110,fY12,fY13,fY14,fY15,fY42,fY43,fY44,fY45,fY46,fY47,fY73,fY75,fY76,fY77,fY79,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY112 : Nat := (show Entry (keep (fY11 wI101 wI100 ||| fY12 wI100 wI99 ||| fY13 wI99 wI98 ||| fY14 wI98 wI97 ||| fY15 wI97 wI96 ||| fY16 wI96 0 ||| fY43 wI69 wI68 ||| fY44 wI68 wI67 ||| fY45 wI67 wI66 ||| fY46 wI66 wI65 ||| fY47 wI65 wI64 ||| fY48 wI64 0 ||| fY75 wI37 wI36 ||| fY76 wI36 wI35 ||| fY77 wI35 wI34 ||| fY79 wI33 wI32 ||| fY80 wI32 0 ||| fY107 wI5 wI4 ||| fY109 wI3 wI2 ||| fY110 wI2 wI1 ||| fY112 wI0 0)) from by
  dsimp [fY107,fY109,fY11,fY110,fY112,fY12,fY13,fY14,fY15,fY16,fY43,fY44,fY45,fY46,fY47,fY48,fY75,fY76,fY77,fY79,fY80,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY113 : Nat := (show Entry (keep (fY12 wI101 wI100 ||| fY13 wI100 wI99 ||| fY14 wI99 wI98 ||| fY15 wI98 wI97 ||| fY16 wI97 wI96 ||| fY17 wI96 0 ||| fY43 0 wI69 ||| fY44 wI69 wI68 ||| fY45 wI68 wI67 ||| fY46 wI67 wI66 ||| fY47 wI66 wI65 ||| fY48 wI65 wI64 ||| fY49 wI64 0 ||| fY76 wI37 wI36 ||| fY77 wI36 wI35 ||| fY79 wI34 wI33 ||| fY80 wI33 wI32 ||| fY81 wI32 0 ||| fY109 wI4 wI3 ||| fY110 wI3 wI2 ||| fY112 wI1 wI0)) from by
  dsimp [fY109,fY110,fY112,fY12,fY13,fY14,fY15,fY16,fY17,fY43,fY44,fY45,fY46,fY47,fY48,fY49,fY76,fY77,fY79,fY80,fY81,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY114 : Nat := (show Entry (keep (fY13 wI101 wI100 ||| fY14 wI100 wI99 ||| fY15 wI99 wI98 ||| fY16 wI98 wI97 ||| fY17 wI97 wI96 ||| fY18 wI96 0 ||| fY45 wI69 wI68 ||| fY46 wI68 wI67 ||| fY47 wI67 wI66 ||| fY48 wI66 wI65 ||| fY49 wI65 wI64 ||| fY50 wI64 0 ||| fY77 wI37 wI36 ||| fY79 wI35 wI34 ||| fY80 wI34 wI33 ||| fY81 wI33 wI32 ||| fY109 wI5 wI4 ||| fY110 wI4 wI3 ||| fY112 wI2 wI1 ||| fY114 wI0 0)) from by
  dsimp [fY109,fY110,fY112,fY114,fY13,fY14,fY15,fY16,fY17,fY18,fY45,fY46,fY47,fY48,fY49,fY50,fY77,fY79,fY80,fY81,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY115 : Nat := (show Entry (keep (fY14 wI101 wI100 ||| fY15 wI100 wI99 ||| fY16 wI99 wI98 ||| fY17 wI98 wI97 ||| fY18 wI97 wI96 ||| fY19 wI96 0 ||| fY46 wI69 wI68 ||| fY47 wI68 wI67 ||| fY48 wI67 wI66 ||| fY49 wI66 wI65 ||| fY50 wI65 wI64 ||| fY51 wI64 0 ||| fY77 0 wI37 ||| fY79 wI36 wI35 ||| fY80 wI35 wI34 ||| fY81 wI34 wI33 ||| fY83 wI32 0 ||| fY110 wI5 wI4 ||| fY112 wI3 wI2 ||| fY114 wI1 wI0)) from by
  dsimp [fY110,fY112,fY114,fY14,fY15,fY16,fY17,fY18,fY19,fY46,fY47,fY48,fY49,fY50,fY51,fY77,fY79,fY80,fY81,fY83,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY116 : Nat := (show Entry (keep (fY15 wI101 wI100 ||| fY16 wI100 wI99 ||| fY17 wI99 wI98 ||| fY18 wI98 wI97 ||| fY19 wI97 wI96 ||| fY20 wI96 0 ||| fY47 wI69 wI68 ||| fY48 wI68 wI67 ||| fY49 wI67 wI66 ||| fY50 wI66 wI65 ||| fY51 wI65 wI64 ||| fY52 wI64 0 ||| fY79 wI37 wI36 ||| fY80 wI36 wI35 ||| fY81 wI35 wI34 ||| fY83 wI33 wI32 ||| fY84 wI32 0 ||| fY110 0 wI5 ||| fY112 wI4 wI3 ||| fY114 wI2 wI1 ||| fY116 wI0 0)) from by
  dsimp [fY110,fY112,fY114,fY116,fY15,fY16,fY17,fY18,fY19,fY20,fY47,fY48,fY49,fY50,fY51,fY52,fY79,fY80,fY81,fY83,fY84,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY117 : Nat := (show Entry (keep (fY16 wI101 wI100 ||| fY17 wI100 wI99 ||| fY18 wI99 wI98 ||| fY19 wI98 wI97 ||| fY20 wI97 wI96 ||| fY21 wI96 0 ||| fY48 wI69 wI68 ||| fY49 wI68 wI67 ||| fY50 wI67 wI66 ||| fY51 wI66 wI65 ||| fY52 wI65 wI64 ||| fY53 wI64 0 ||| fY80 wI37 wI36 ||| fY81 wI36 wI35 ||| fY83 wI34 wI33 ||| fY84 wI33 wI32 ||| fY112 wI5 wI4 ||| fY114 wI3 wI2 ||| fY116 wI1 wI0)) from by
  dsimp [fY112,fY114,fY116,fY16,fY17,fY18,fY19,fY20,fY21,fY48,fY49,fY50,fY51,fY52,fY53,fY80,fY81,fY83,fY84,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY118 : Nat := (show Entry (keep (fY17 wI101 wI100 ||| fY18 wI100 wI99 ||| fY19 wI99 wI98 ||| fY20 wI98 wI97 ||| fY21 wI97 wI96 ||| fY22 wI96 0 ||| fY49 wI69 wI68 ||| fY50 wI68 wI67 ||| fY51 wI67 wI66 ||| fY52 wI66 wI65 ||| fY53 wI65 wI64 ||| fY54 wI64 0 ||| fY80 0 wI37 ||| fY81 wI37 wI36 ||| fY83 wI35 wI34 ||| fY84 wI34 wI33 ||| fY86 wI32 0 ||| fY112 0 wI5 ||| fY114 wI4 wI3 ||| fY116 wI2 wI1 ||| fY118 wI0 0)) from by
  dsimp [fY112,fY114,fY116,fY118,fY17,fY18,fY19,fY20,fY21,fY22,fY49,fY50,fY51,fY52,fY53,fY54,fY80,fY81,fY83,fY84,fY86,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY119 : Nat := (show Entry (keep (fY18 wI101 wI100 ||| fY19 wI100 wI99 ||| fY20 wI99 wI98 ||| fY21 wI98 wI97 ||| fY22 wI97 wI96 ||| fY23 wI96 0 ||| fY50 wI69 wI68 ||| fY51 wI68 wI67 ||| fY52 wI67 wI66 ||| fY53 wI66 wI65 ||| fY54 wI65 wI64 ||| fY55 wI64 0 ||| fY81 0 wI37 ||| fY83 wI36 wI35 ||| fY84 wI35 wI34 ||| fY86 wI33 wI32 ||| fY87 wI32 0 ||| fY114 wI5 wI4 ||| fY116 wI3 wI2 ||| fY118 wI1 wI0)) from by
  dsimp [fY114,fY116,fY118,fY18,fY19,fY20,fY21,fY22,fY23,fY50,fY51,fY52,fY53,fY54,fY55,fY81,fY83,fY84,fY86,fY87,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY120 : Nat := (show Entry (keep (fY19 wI101 wI100 ||| fY20 wI100 wI99 ||| fY21 wI99 wI98 ||| fY22 wI98 wI97 ||| fY23 wI97 wI96 ||| fY24 wI96 0 ||| fY51 wI69 wI68 ||| fY52 wI68 wI67 ||| fY53 wI67 wI66 ||| fY54 wI66 wI65 ||| fY55 wI65 wI64 ||| fY56 wI64 0 ||| fY83 wI37 wI36 ||| fY84 wI36 wI35 ||| fY86 wI34 wI33 ||| fY87 wI33 wI32 ||| fY114 0 wI5 ||| fY116 wI4 wI3 ||| fY118 wI2 wI1 ||| fY120 wI0 0)) from by
  dsimp [fY114,fY116,fY118,fY120,fY19,fY20,fY21,fY22,fY23,fY24,fY51,fY52,fY53,fY54,fY55,fY56,fY83,fY84,fY86,fY87,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY121 : Nat := (show Entry (keep (fY20 wI101 wI100 ||| fY21 wI100 wI99 ||| fY22 wI99 wI98 ||| fY23 wI98 wI97 ||| fY24 wI97 wI96 ||| fY25 wI96 0 ||| fY52 wI69 wI68 ||| fY53 wI68 wI67 ||| fY54 wI67 wI66 ||| fY55 wI66 wI65 ||| fY56 wI65 wI64 ||| fY57 wI64 0 ||| fY84 wI37 wI36 ||| fY86 wI35 wI34 ||| fY87 wI34 wI33 ||| fY89 wI32 0 ||| fY116 wI5 wI4 ||| fY118 wI3 wI2 ||| fY120 wI1 wI0)) from by
  dsimp [fY116,fY118,fY120,fY20,fY21,fY22,fY23,fY24,fY25,fY52,fY53,fY54,fY55,fY56,fY57,fY84,fY86,fY87,fY89,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY122 : Nat := (show Entry (keep (fY21 wI101 wI100 ||| fY22 wI100 wI99 ||| fY23 wI99 wI98 ||| fY24 wI98 wI97 ||| fY25 wI97 wI96 ||| fY26 wI96 0 ||| fY53 wI69 wI68 ||| fY54 wI68 wI67 ||| fY55 wI67 wI66 ||| fY56 wI66 wI65 ||| fY57 wI65 wI64 ||| fY84 0 wI37 ||| fY86 wI36 wI35 ||| fY87 wI35 wI34 ||| fY89 wI33 wI32 ||| fY90 wI32 0 ||| fY118 wI4 wI3 ||| fY120 wI2 wI1 ||| fY122 wI0 0)) from by
  dsimp [fY118,fY120,fY122,fY21,fY22,fY23,fY24,fY25,fY26,fY53,fY54,fY55,fY56,fY57,fY84,fY86,fY87,fY89,fY90,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY123 : Nat := (show Entry (keep (fY22 wI101 wI100 ||| fY23 wI100 wI99 ||| fY24 wI99 wI98 ||| fY25 wI98 wI97 ||| fY26 wI97 wI96 ||| fY27 wI96 0 ||| fY54 wI69 wI68 ||| fY55 wI68 wI67 ||| fY56 wI67 wI66 ||| fY57 wI66 wI65 ||| fY59 wI64 0 ||| fY86 wI37 wI36 ||| fY87 wI36 wI35 ||| fY89 wI34 wI33 ||| fY90 wI33 wI32 ||| fY118 wI5 wI4 ||| fY120 wI3 wI2 ||| fY122 wI1 wI0)) from by
  dsimp [fY118,fY120,fY122,fY22,fY23,fY24,fY25,fY26,fY27,fY54,fY55,fY56,fY57,fY59,fY86,fY87,fY89,fY90,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY124 : Nat := (show Entry (keep (fY23 wI101 wI100 ||| fY24 wI100 wI99 ||| fY25 wI99 wI98 ||| fY26 wI98 wI97 ||| fY27 wI97 wI96 ||| fY28 wI96 0 ||| fY55 wI69 wI68 ||| fY56 wI68 wI67 ||| fY57 wI67 wI66 ||| fY59 wI65 wI64 ||| fY60 wI64 0 ||| fY87 wI37 wI36 ||| fY89 wI35 wI34 ||| fY90 wI34 wI33 ||| fY92 wI32 0 ||| fY120 wI4 wI3 ||| fY122 wI2 wI1 ||| fY124 wI0 0)) from by
  dsimp [fY120,fY122,fY124,fY23,fY24,fY25,fY26,fY27,fY28,fY55,fY56,fY57,fY59,fY60,fY87,fY89,fY90,fY92,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY125 : Nat := (show Entry (keep (fY24 wI101 wI100 ||| fY25 wI100 wI99 ||| fY26 wI99 wI98 ||| fY27 wI98 wI97 ||| fY28 wI97 wI96 ||| fY29 wI96 0 ||| fY56 wI69 wI68 ||| fY57 wI68 wI67 ||| fY59 wI66 wI65 ||| fY60 wI65 wI64 ||| fY61 wI64 0 ||| fY87 0 wI37 ||| fY89 wI36 wI35 ||| fY90 wI35 wI34 ||| fY92 wI33 wI32 ||| fY120 wI5 wI4 ||| fY122 wI3 wI2 ||| fY124 wI1 wI0)) from by
  dsimp [fY120,fY122,fY124,fY24,fY25,fY26,fY27,fY28,fY29,fY56,fY57,fY59,fY60,fY61,fY87,fY89,fY90,fY92,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY126 : Nat := (show Entry (keep (fY25 wI101 wI100 ||| fY26 wI100 wI99 ||| fY27 wI99 wI98 ||| fY28 wI98 wI97 ||| fY29 wI97 wI96 ||| fY30 wI96 0 ||| fY57 wI69 wI68 ||| fY59 wI67 wI66 ||| fY60 wI66 wI65 ||| fY61 wI65 wI64 ||| fY62 wI64 0 ||| fY89 wI37 wI36 ||| fY90 wI36 wI35 ||| fY92 wI34 wI33 ||| fY94 wI32 0 ||| fY122 wI4 wI3 ||| fY124 wI2 wI1 ||| fY126 wI0 0)) from by
  dsimp [fY122,fY124,fY126,fY25,fY26,fY27,fY28,fY29,fY30,fY57,fY59,fY60,fY61,fY62,fY89,fY90,fY92,fY94,wI101,wI100,wI99,wI98,wI97,wI96,wI69,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wY127 : Nat := (show Entry (keep (fY26 wI101 wI100 ||| fY27 wI100 wI99 ||| fY28 wI99 wI98 ||| fY29 wI98 wI97 ||| fY30 wI97 wI96 ||| fY31 wI96 0 ||| fY59 wI68 wI67 ||| fY60 wI67 wI66 ||| fY61 wI66 wI65 ||| fY62 wI65 wI64 ||| fY63 wI64 0 ||| fY90 wI37 wI36 ||| fY92 wI35 wI34 ||| fY94 wI33 wI32 ||| fY95 wI32 0 ||| fY122 wI5 wI4 ||| fY124 wI3 wI2 ||| fY126 wI1 wI0)) from by
  dsimp [fY122,fY124,fY126,fY26,fY27,fY28,fY29,fY30,fY31,fY59,fY60,fY61,fY62,fY63,fY90,fY92,fY94,fY95,wI101,wI100,wI99,wI98,wI97,wI96,wI68,wI67,wI66,wI65,wI64,wI37,wI36,wI35,wI34,wI33,wI32,wI5,wI4,wI3,wI2,wI1,wI0,id,save,keep]
  exact save _).val
def rY : List Nat := [wY0,wY1,wY2,wY3,wY4,wY5,wY6,wY7,wY8,wY9,wY10,wY11,wY12,wY13,wY14,wY15,wY16,wY17,wY18,wY19,wY20,wY21,wY22,wY23,wY24,wY25,wY26,wY27,wY28,wY29,wY30,wY31,wY32,wY33,wY34,wY35,wY36,wY37,wY38,wY39,wY40,wY41,wY42,wY43,wY44,wY45,wY46,wY47,wY48,wY49,wY50,wY51,wY52,wY53,wY54,wY55,wY56,wY57,wY58,wY59,wY60,wY61,wY62,wY63,wY64,wY65,wY66,wY67,wY68,wY69,wY70,wY71,wY72,wY73,wY74,wY75,wY76,wY77,wY78,wY79,wY80,wY81,wY82,wY83,wY84,wY85,wY86,wY87,wY88,wY89,wY90,wY91,wY92,wY93,wY94,wY95,wY96,wY97,wY98,wY99,wY100,wY101,wY102,wY103,wY104,wY105,wY106,wY107,wY108,wY109,wY110,wY111,wY112,wY113,wY114,wY115,wY116,wY117,wY118,wY119,wY120,wY121,wY122,wY123,wY124,wY125,wY126,wY127]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tY : Segment 33554432 rI m15 rY 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hY : Holds 33554432 128 [m15,m11,m5,m7,m6,m10,m9,m12,m8] rY := stage _ _ (by decide) _ _ _ _ hI tY
#print axioms hY
def rU := mux rX rY
theorem hU : Holds 33554432 128 [m17,m11,m5,m7,m6,m10,m9,m12,m8] rU := both hX hY
def fJ0 (a b : Nat) := a ||| (a <<< 2) ||| (a <<< 16384) ||| (b >>> 33554430) ||| (b >>> 33538048)
def wJ0 : Nat := (show Entry (keep (fJ0 (wX0 ||| wY0) 0)) from by
  dsimp [fJ0,wX0,wY0,id,save,keep]
  exact save _).val
def wJ1 : Nat := (show Entry (keep (fJ0 (wX1 ||| wY1) (wX0 ||| wY0))) from by
  dsimp [fJ0,wX1,wY1,wX0,wY0,id,save,keep]
  exact save _).val
def wJ2 : Nat := (show Entry (keep (fJ0 (wX2 ||| wY2) (wX1 ||| wY1))) from by
  dsimp [fJ0,wX2,wY2,wX1,wY1,id,save,keep]
  exact save _).val
def wJ3 : Nat := (show Entry (keep (fJ0 (wX3 ||| wY3) (wX2 ||| wY2))) from by
  dsimp [fJ0,wX3,wY3,wX2,wY2,id,save,keep]
  exact save _).val
def wJ4 : Nat := (show Entry (keep (fJ0 (wX4 ||| wY4) (wX3 ||| wY3) ||| (wX0 ||| wY0))) from by
  dsimp [fJ0,wX4,wY4,wX3,wY3,wX0,wY0,id,save,keep]
  exact save _).val
def wJ5 : Nat := (show Entry (keep (fJ0 (wX5 ||| wY5) (wX4 ||| wY4) ||| (wX1 ||| wY1))) from by
  dsimp [fJ0,wX5,wY5,wX4,wY4,wX1,wY1,id,save,keep]
  exact save _).val
def wJ6 : Nat := (show Entry (keep (fJ0 (wX6 ||| wY6) (wX5 ||| wY5) ||| (wX2 ||| wY2))) from by
  dsimp [fJ0,wX6,wY6,wX5,wY5,wX2,wY2,id,save,keep]
  exact save _).val
def wJ7 : Nat := (show Entry (keep (fJ0 (wX7 ||| wY7) (wX6 ||| wY6) ||| (wX3 ||| wY3))) from by
  dsimp [fJ0,wX7,wY7,wX6,wY6,wX3,wY3,id,save,keep]
  exact save _).val
def wJ8 : Nat := (show Entry (keep (fJ0 (wX8 ||| wY8) (wX7 ||| wY7) ||| (wX4 ||| wY4))) from by
  dsimp [fJ0,wX8,wY8,wX7,wY7,wX4,wY4,id,save,keep]
  exact save _).val
def wJ9 : Nat := (show Entry (keep (fJ0 (wX9 ||| wY9) (wX8 ||| wY8) ||| (wX5 ||| wY5))) from by
  dsimp [fJ0,wX9,wY9,wX8,wY8,wX5,wY5,id,save,keep]
  exact save _).val
def wJ10 : Nat := (show Entry (keep (fJ0 (wX10 ||| wY10) (wX9 ||| wY9) ||| (wX6 ||| wY6))) from by
  dsimp [fJ0,wX10,wY10,wX9,wY9,wX6,wY6,id,save,keep]
  exact save _).val
def wJ11 : Nat := (show Entry (keep (fJ0 (wX11 ||| wY11) (wX10 ||| wY10) ||| (wX7 ||| wY7))) from by
  dsimp [fJ0,wX11,wY11,wX10,wY10,wX7,wY7,id,save,keep]
  exact save _).val
def wJ12 : Nat := (show Entry (keep (fJ0 (wX12 ||| wY12) (wX11 ||| wY11) ||| (wX8 ||| wY8))) from by
  dsimp [fJ0,wX12,wY12,wX11,wY11,wX8,wY8,id,save,keep]
  exact save _).val
def wJ13 : Nat := (show Entry (keep (fJ0 (wX13 ||| wY13) (wX12 ||| wY12) ||| (wX9 ||| wY9))) from by
  dsimp [fJ0,wX13,wY13,wX12,wY12,wX9,wY9,id,save,keep]
  exact save _).val
def wJ14 : Nat := (show Entry (keep (fJ0 (wX14 ||| wY14) (wX13 ||| wY13) ||| (wX10 ||| wY10))) from by
  dsimp [fJ0,wX14,wY14,wX13,wY13,wX10,wY10,id,save,keep]
  exact save _).val
def wJ15 : Nat := (show Entry (keep (fJ0 (wX15 ||| wY15) (wX14 ||| wY14) ||| (wX11 ||| wY11))) from by
  dsimp [fJ0,wX15,wY15,wX14,wY14,wX11,wY11,id,save,keep]
  exact save _).val
def wJ16 : Nat := (show Entry (keep (fJ0 (wX16 ||| wY16) (wX15 ||| wY15) ||| (wX12 ||| wY12))) from by
  dsimp [fJ0,wX16,wY16,wX15,wY15,wX12,wY12,id,save,keep]
  exact save _).val
def wJ17 : Nat := (show Entry (keep (fJ0 (wX17 ||| wY17) (wX16 ||| wY16) ||| (wX13 ||| wY13))) from by
  dsimp [fJ0,wX17,wY17,wX16,wY16,wX13,wY13,id,save,keep]
  exact save _).val
def wJ18 : Nat := (show Entry (keep (fJ0 (wX18 ||| wY18) (wX17 ||| wY17) ||| (wX14 ||| wY14))) from by
  dsimp [fJ0,wX18,wY18,wX17,wY17,wX14,wY14,id,save,keep]
  exact save _).val
def wJ19 : Nat := (show Entry (keep (fJ0 (wX19 ||| wY19) (wX18 ||| wY18) ||| (wX15 ||| wY15))) from by
  dsimp [fJ0,wX19,wY19,wX18,wY18,wX15,wY15,id,save,keep]
  exact save _).val
def wJ20 : Nat := (show Entry (keep (fJ0 (wX20 ||| wY20) (wX19 ||| wY19) ||| (wX16 ||| wY16))) from by
  dsimp [fJ0,wX20,wY20,wX19,wY19,wX16,wY16,id,save,keep]
  exact save _).val
def wJ21 : Nat := (show Entry (keep (fJ0 (wX21 ||| wY21) (wX20 ||| wY20) ||| (wX17 ||| wY17))) from by
  dsimp [fJ0,wX21,wY21,wX20,wY20,wX17,wY17,id,save,keep]
  exact save _).val
def wJ22 : Nat := (show Entry (keep (fJ0 (wX22 ||| wY22) (wX21 ||| wY21) ||| (wX18 ||| wY18))) from by
  dsimp [fJ0,wX22,wY22,wX21,wY21,wX18,wY18,id,save,keep]
  exact save _).val
def wJ23 : Nat := (show Entry (keep (fJ0 (wX23 ||| wY23) (wX22 ||| wY22) ||| (wX19 ||| wY19))) from by
  dsimp [fJ0,wX23,wY23,wX22,wY22,wX19,wY19,id,save,keep]
  exact save _).val
def wJ24 : Nat := (show Entry (keep (fJ0 (wX24 ||| wY24) (wX23 ||| wY23) ||| (wX20 ||| wY20))) from by
  dsimp [fJ0,wX24,wY24,wX23,wY23,wX20,wY20,id,save,keep]
  exact save _).val
def wJ25 : Nat := (show Entry (keep (fJ0 (wX25 ||| wY25) (wX24 ||| wY24) ||| (wX21 ||| wY21))) from by
  dsimp [fJ0,wX25,wY25,wX24,wY24,wX21,wY21,id,save,keep]
  exact save _).val
def wJ26 : Nat := (show Entry (keep (fJ0 (wX26 ||| wY26) (wX25 ||| wY25) ||| (wX22 ||| wY22))) from by
  dsimp [fJ0,wX26,wY26,wX25,wY25,wX22,wY22,id,save,keep]
  exact save _).val
def wJ27 : Nat := (show Entry (keep (fJ0 (wX27 ||| wY27) (wX26 ||| wY26) ||| (wX23 ||| wY23))) from by
  dsimp [fJ0,wX27,wY27,wX26,wY26,wX23,wY23,id,save,keep]
  exact save _).val
def wJ28 : Nat := (show Entry (keep (fJ0 (wX28 ||| wY28) (wX27 ||| wY27) ||| (wX24 ||| wY24))) from by
  dsimp [fJ0,wX28,wY28,wX27,wY27,wX24,wY24,id,save,keep]
  exact save _).val
def wJ29 : Nat := (show Entry (keep (fJ0 (wX29 ||| wY29) (wX28 ||| wY28) ||| (wX25 ||| wY25))) from by
  dsimp [fJ0,wX29,wY29,wX28,wY28,wX25,wY25,id,save,keep]
  exact save _).val
def wJ30 : Nat := (show Entry (keep (fJ0 (wX30 ||| wY30) (wX29 ||| wY29) ||| (wX26 ||| wY26))) from by
  dsimp [fJ0,wX30,wY30,wX29,wY29,wX26,wY26,id,save,keep]
  exact save _).val
def wJ31 : Nat := (show Entry (keep (fJ0 (wX31 ||| wY31) (wX30 ||| wY30) ||| (wX27 ||| wY27))) from by
  dsimp [fJ0,wX31,wY31,wX30,wY30,wX27,wY27,id,save,keep]
  exact save _).val
def wJ32 : Nat := (show Entry (keep (fJ0 (wX32 ||| wY32) (wX31 ||| wY31) ||| (wX28 ||| wY28))) from by
  dsimp [fJ0,wX32,wY32,wX31,wY31,wX28,wY28,id,save,keep]
  exact save _).val
def wJ33 : Nat := (show Entry (keep (fJ0 (wX33 ||| wY33) (wX32 ||| wY32) ||| (wX29 ||| wY29))) from by
  dsimp [fJ0,wX33,wY33,wX32,wY32,wX29,wY29,id,save,keep]
  exact save _).val
def wJ34 : Nat := (show Entry (keep (fJ0 (wX34 ||| wY34) (wX33 ||| wY33) ||| (wX30 ||| wY30))) from by
  dsimp [fJ0,wX34,wY34,wX33,wY33,wX30,wY30,id,save,keep]
  exact save _).val
def wJ35 : Nat := (show Entry (keep (fJ0 (wX35 ||| wY35) (wX34 ||| wY34) ||| (wX31 ||| wY31))) from by
  dsimp [fJ0,wX35,wY35,wX34,wY34,wX31,wY31,id,save,keep]
  exact save _).val
def wJ36 : Nat := (show Entry (keep (fJ0 (wX36 ||| wY36) (wX35 ||| wY35) ||| (wX32 ||| wY32))) from by
  dsimp [fJ0,wX36,wY36,wX35,wY35,wX32,wY32,id,save,keep]
  exact save _).val
def wJ37 : Nat := (show Entry (keep (fJ0 (wX37 ||| wY37) (wX36 ||| wY36) ||| (wX33 ||| wY33))) from by
  dsimp [fJ0,wX37,wY37,wX36,wY36,wX33,wY33,id,save,keep]
  exact save _).val
def wJ38 : Nat := (show Entry (keep (fJ0 (wX38 ||| wY38) (wX37 ||| wY37) ||| (wX34 ||| wY34))) from by
  dsimp [fJ0,wX38,wY38,wX37,wY37,wX34,wY34,id,save,keep]
  exact save _).val
def wJ39 : Nat := (show Entry (keep (fJ0 (wX39 ||| wY39) (wX38 ||| wY38) ||| (wX35 ||| wY35))) from by
  dsimp [fJ0,wX39,wY39,wX38,wY38,wX35,wY35,id,save,keep]
  exact save _).val
def wJ40 : Nat := (show Entry (keep (fJ0 (wX40 ||| wY40) (wX39 ||| wY39) ||| (wX36 ||| wY36))) from by
  dsimp [fJ0,wX40,wY40,wX39,wY39,wX36,wY36,id,save,keep]
  exact save _).val
def wJ41 : Nat := (show Entry (keep (fJ0 (wX41 ||| wY41) (wX40 ||| wY40) ||| (wX37 ||| wY37))) from by
  dsimp [fJ0,wX41,wY41,wX40,wY40,wX37,wY37,id,save,keep]
  exact save _).val
def wJ42 : Nat := (show Entry (keep (fJ0 (wX42 ||| wY42) (wX41 ||| wY41) ||| (wX38 ||| wY38))) from by
  dsimp [fJ0,wX42,wY42,wX41,wY41,wX38,wY38,id,save,keep]
  exact save _).val
def wJ43 : Nat := (show Entry (keep (fJ0 (wX43 ||| wY43) (wX42 ||| wY42) ||| (wX39 ||| wY39))) from by
  dsimp [fJ0,wX43,wY43,wX42,wY42,wX39,wY39,id,save,keep]
  exact save _).val
def wJ44 : Nat := (show Entry (keep (fJ0 (wX44 ||| wY44) (wX43 ||| wY43) ||| (wX40 ||| wY40))) from by
  dsimp [fJ0,wX44,wY44,wX43,wY43,wX40,wY40,id,save,keep]
  exact save _).val
def wJ45 : Nat := (show Entry (keep (fJ0 (wX45 ||| wY45) (wX44 ||| wY44) ||| (wX41 ||| wY41))) from by
  dsimp [fJ0,wX45,wY45,wX44,wY44,wX41,wY41,id,save,keep]
  exact save _).val
def wJ46 : Nat := (show Entry (keep (fJ0 (wX46 ||| wY46) (wX45 ||| wY45) ||| (wX42 ||| wY42))) from by
  dsimp [fJ0,wX46,wY46,wX45,wY45,wX42,wY42,id,save,keep]
  exact save _).val
def wJ47 : Nat := (show Entry (keep (fJ0 (wX47 ||| wY47) (wX46 ||| wY46) ||| (wX43 ||| wY43))) from by
  dsimp [fJ0,wX47,wY47,wX46,wY46,wX43,wY43,id,save,keep]
  exact save _).val
def wJ48 : Nat := (show Entry (keep (fJ0 (wX48 ||| wY48) (wX47 ||| wY47) ||| (wX44 ||| wY44))) from by
  dsimp [fJ0,wX48,wY48,wX47,wY47,wX44,wY44,id,save,keep]
  exact save _).val
def wJ49 : Nat := (show Entry (keep (fJ0 (wX49 ||| wY49) (wX48 ||| wY48) ||| (wX45 ||| wY45))) from by
  dsimp [fJ0,wX49,wY49,wX48,wY48,wX45,wY45,id,save,keep]
  exact save _).val
def wJ50 : Nat := (show Entry (keep (fJ0 (wX50 ||| wY50) (wX49 ||| wY49) ||| (wX46 ||| wY46))) from by
  dsimp [fJ0,wX50,wY50,wX49,wY49,wX46,wY46,id,save,keep]
  exact save _).val
def wJ51 : Nat := (show Entry (keep (fJ0 (wX51 ||| wY51) (wX50 ||| wY50) ||| (wX47 ||| wY47))) from by
  dsimp [fJ0,wX51,wY51,wX50,wY50,wX47,wY47,id,save,keep]
  exact save _).val
def wJ52 : Nat := (show Entry (keep (fJ0 (wX52 ||| wY52) (wX51 ||| wY51) ||| (wX48 ||| wY48))) from by
  dsimp [fJ0,wX52,wY52,wX51,wY51,wX48,wY48,id,save,keep]
  exact save _).val
def wJ53 : Nat := (show Entry (keep (fJ0 (wX53 ||| wY53) (wX52 ||| wY52) ||| (wX49 ||| wY49))) from by
  dsimp [fJ0,wX53,wY53,wX52,wY52,wX49,wY49,id,save,keep]
  exact save _).val
def wJ54 : Nat := (show Entry (keep (fJ0 (wX54 ||| wY54) (wX53 ||| wY53) ||| (wX50 ||| wY50))) from by
  dsimp [fJ0,wX54,wY54,wX53,wY53,wX50,wY50,id,save,keep]
  exact save _).val
def wJ55 : Nat := (show Entry (keep (fJ0 (wX55 ||| wY55) (wX54 ||| wY54) ||| (wX51 ||| wY51))) from by
  dsimp [fJ0,wX55,wY55,wX54,wY54,wX51,wY51,id,save,keep]
  exact save _).val
def wJ56 : Nat := (show Entry (keep (fJ0 (wX56 ||| wY56) (wX55 ||| wY55) ||| (wX52 ||| wY52))) from by
  dsimp [fJ0,wX56,wY56,wX55,wY55,wX52,wY52,id,save,keep]
  exact save _).val
def wJ57 : Nat := (show Entry (keep (fJ0 (wX57 ||| wY57) (wX56 ||| wY56) ||| (wX53 ||| wY53))) from by
  dsimp [fJ0,wX57,wY57,wX56,wY56,wX53,wY53,id,save,keep]
  exact save _).val
def wJ58 : Nat := (show Entry (keep (fJ0 (wX58 ||| wY58) (wX57 ||| wY57) ||| (wX54 ||| wY54))) from by
  dsimp [fJ0,wX58,wY58,wX57,wY57,wX54,wY54,id,save,keep]
  exact save _).val
def wJ59 : Nat := (show Entry (keep (fJ0 (wX59 ||| wY59) (wX58 ||| wY58) ||| (wX55 ||| wY55))) from by
  dsimp [fJ0,wX59,wY59,wX58,wY58,wX55,wY55,id,save,keep]
  exact save _).val
def wJ60 : Nat := (show Entry (keep (fJ0 (wX60 ||| wY60) (wX59 ||| wY59) ||| (wX56 ||| wY56))) from by
  dsimp [fJ0,wX60,wY60,wX59,wY59,wX56,wY56,id,save,keep]
  exact save _).val
def wJ61 : Nat := (show Entry (keep (fJ0 (wX61 ||| wY61) (wX60 ||| wY60) ||| (wX57 ||| wY57))) from by
  dsimp [fJ0,wX61,wY61,wX60,wY60,wX57,wY57,id,save,keep]
  exact save _).val
def wJ62 : Nat := (show Entry (keep (fJ0 (wX62 ||| wY62) (wX61 ||| wY61) ||| (wX58 ||| wY58))) from by
  dsimp [fJ0,wX62,wY62,wX61,wY61,wX58,wY58,id,save,keep]
  exact save _).val
def wJ63 : Nat := (show Entry (keep (fJ0 (wX63 ||| wY63) (wX62 ||| wY62) ||| (wX59 ||| wY59))) from by
  dsimp [fJ0,wX63,wY63,wX62,wY62,wX59,wY59,id,save,keep]
  exact save _).val
def wJ64 : Nat := (show Entry (keep (fJ0 (wX64 ||| wY64) (wX63 ||| wY63) ||| (wX60 ||| wY60))) from by
  dsimp [fJ0,wX64,wY64,wX63,wY63,wX60,wY60,id,save,keep]
  exact save _).val
def wJ65 : Nat := (show Entry (keep (fJ0 (wX65 ||| wY65) (wX64 ||| wY64) ||| (wX61 ||| wY61))) from by
  dsimp [fJ0,wX65,wY65,wX64,wY64,wX61,wY61,id,save,keep]
  exact save _).val
def wJ66 : Nat := (show Entry (keep (fJ0 (wX66 ||| wY66) (wX65 ||| wY65) ||| (wX62 ||| wY62))) from by
  dsimp [fJ0,wX66,wY66,wX65,wY65,wX62,wY62,id,save,keep]
  exact save _).val
def wJ67 : Nat := (show Entry (keep (fJ0 (wX67 ||| wY67) (wX66 ||| wY66) ||| (wX63 ||| wY63))) from by
  dsimp [fJ0,wX67,wY67,wX66,wY66,wX63,wY63,id,save,keep]
  exact save _).val
def wJ68 : Nat := (show Entry (keep (fJ0 (wX68 ||| wY68) (wX67 ||| wY67) ||| (wX64 ||| wY64))) from by
  dsimp [fJ0,wX68,wY68,wX67,wY67,wX64,wY64,id,save,keep]
  exact save _).val
def wJ69 : Nat := (show Entry (keep (fJ0 (wX69 ||| wY69) (wX68 ||| wY68) ||| (wX65 ||| wY65))) from by
  dsimp [fJ0,wX69,wY69,wX68,wY68,wX65,wY65,id,save,keep]
  exact save _).val
def wJ70 : Nat := (show Entry (keep (fJ0 (wX70 ||| wY70) (wX69 ||| wY69) ||| (wX66 ||| wY66))) from by
  dsimp [fJ0,wX70,wY70,wX69,wY69,wX66,wY66,id,save,keep]
  exact save _).val
def wJ71 : Nat := (show Entry (keep (fJ0 (wX71 ||| wY71) (wX70 ||| wY70) ||| (wX67 ||| wY67))) from by
  dsimp [fJ0,wX71,wY71,wX70,wY70,wX67,wY67,id,save,keep]
  exact save _).val
def wJ72 : Nat := (show Entry (keep (fJ0 (wX72 ||| wY72) (wX71 ||| wY71) ||| (wX68 ||| wY68))) from by
  dsimp [fJ0,wX72,wY72,wX71,wY71,wX68,wY68,id,save,keep]
  exact save _).val
def wJ73 : Nat := (show Entry (keep (fJ0 (wX73 ||| wY73) (wX72 ||| wY72) ||| (wX69 ||| wY69))) from by
  dsimp [fJ0,wX73,wY73,wX72,wY72,wX69,wY69,id,save,keep]
  exact save _).val
def wJ74 : Nat := (show Entry (keep (fJ0 (wX74 ||| wY74) (wX73 ||| wY73) ||| (wX70 ||| wY70))) from by
  dsimp [fJ0,wX74,wY74,wX73,wY73,wX70,wY70,id,save,keep]
  exact save _).val
def wJ75 : Nat := (show Entry (keep (fJ0 (wX75 ||| wY75) (wX74 ||| wY74) ||| (wX71 ||| wY71))) from by
  dsimp [fJ0,wX75,wY75,wX74,wY74,wX71,wY71,id,save,keep]
  exact save _).val
def wJ76 : Nat := (show Entry (keep (fJ0 (wX76 ||| wY76) (wX75 ||| wY75) ||| (wX72 ||| wY72))) from by
  dsimp [fJ0,wX76,wY76,wX75,wY75,wX72,wY72,id,save,keep]
  exact save _).val
def wJ77 : Nat := (show Entry (keep (fJ0 (wX77 ||| wY77) (wX76 ||| wY76) ||| (wX73 ||| wY73))) from by
  dsimp [fJ0,wX77,wY77,wX76,wY76,wX73,wY73,id,save,keep]
  exact save _).val
def wJ78 : Nat := (show Entry (keep (fJ0 (wX78 ||| wY78) (wX77 ||| wY77) ||| (wX74 ||| wY74))) from by
  dsimp [fJ0,wX78,wY78,wX77,wY77,wX74,wY74,id,save,keep]
  exact save _).val
def wJ79 : Nat := (show Entry (keep (fJ0 (wX79 ||| wY79) (wX78 ||| wY78) ||| (wX75 ||| wY75))) from by
  dsimp [fJ0,wX79,wY79,wX78,wY78,wX75,wY75,id,save,keep]
  exact save _).val
def wJ80 : Nat := (show Entry (keep (fJ0 (wX80 ||| wY80) (wX79 ||| wY79) ||| (wX76 ||| wY76))) from by
  dsimp [fJ0,wX80,wY80,wX79,wY79,wX76,wY76,id,save,keep]
  exact save _).val
def wJ81 : Nat := (show Entry (keep (fJ0 (wX81 ||| wY81) (wX80 ||| wY80) ||| (wX77 ||| wY77))) from by
  dsimp [fJ0,wX81,wY81,wX80,wY80,wX77,wY77,id,save,keep]
  exact save _).val
def wJ82 : Nat := (show Entry (keep (fJ0 (wX82 ||| wY82) (wX81 ||| wY81) ||| (wX78 ||| wY78))) from by
  dsimp [fJ0,wX82,wY82,wX81,wY81,wX78,wY78,id,save,keep]
  exact save _).val
def wJ83 : Nat := (show Entry (keep (fJ0 (wX83 ||| wY83) (wX82 ||| wY82) ||| (wX79 ||| wY79))) from by
  dsimp [fJ0,wX83,wY83,wX82,wY82,wX79,wY79,id,save,keep]
  exact save _).val
def wJ84 : Nat := (show Entry (keep (fJ0 (wX84 ||| wY84) (wX83 ||| wY83) ||| (wX80 ||| wY80))) from by
  dsimp [fJ0,wX84,wY84,wX83,wY83,wX80,wY80,id,save,keep]
  exact save _).val
def wJ85 : Nat := (show Entry (keep (fJ0 (wX85 ||| wY85) (wX84 ||| wY84) ||| (wX81 ||| wY81))) from by
  dsimp [fJ0,wX85,wY85,wX84,wY84,wX81,wY81,id,save,keep]
  exact save _).val
def wJ86 : Nat := (show Entry (keep (fJ0 (wX86 ||| wY86) (wX85 ||| wY85) ||| (wX82 ||| wY82))) from by
  dsimp [fJ0,wX86,wY86,wX85,wY85,wX82,wY82,id,save,keep]
  exact save _).val
def wJ87 : Nat := (show Entry (keep (fJ0 (wX87 ||| wY87) (wX86 ||| wY86) ||| (wX83 ||| wY83))) from by
  dsimp [fJ0,wX87,wY87,wX86,wY86,wX83,wY83,id,save,keep]
  exact save _).val
def wJ88 : Nat := (show Entry (keep (fJ0 (wX88 ||| wY88) (wX87 ||| wY87) ||| (wX84 ||| wY84))) from by
  dsimp [fJ0,wX88,wY88,wX87,wY87,wX84,wY84,id,save,keep]
  exact save _).val
def wJ89 : Nat := (show Entry (keep (fJ0 (wX89 ||| wY89) (wX88 ||| wY88) ||| (wX85 ||| wY85))) from by
  dsimp [fJ0,wX89,wY89,wX88,wY88,wX85,wY85,id,save,keep]
  exact save _).val
def wJ90 : Nat := (show Entry (keep (fJ0 (wX90 ||| wY90) (wX89 ||| wY89) ||| (wX86 ||| wY86))) from by
  dsimp [fJ0,wX90,wY90,wX89,wY89,wX86,wY86,id,save,keep]
  exact save _).val
def wJ91 : Nat := (show Entry (keep (fJ0 (wX91 ||| wY91) (wX90 ||| wY90) ||| (wX87 ||| wY87))) from by
  dsimp [fJ0,wX91,wY91,wX90,wY90,wX87,wY87,id,save,keep]
  exact save _).val
def wJ92 : Nat := (show Entry (keep (fJ0 (wX92 ||| wY92) (wX91 ||| wY91) ||| (wX88 ||| wY88))) from by
  dsimp [fJ0,wX92,wY92,wX91,wY91,wX88,wY88,id,save,keep]
  exact save _).val
def wJ93 : Nat := (show Entry (keep (fJ0 (wX93 ||| wY93) (wX92 ||| wY92) ||| (wX89 ||| wY89))) from by
  dsimp [fJ0,wX93,wY93,wX92,wY92,wX89,wY89,id,save,keep]
  exact save _).val
def wJ94 : Nat := (show Entry (keep (fJ0 (wX94 ||| wY94) (wX93 ||| wY93) ||| (wX90 ||| wY90))) from by
  dsimp [fJ0,wX94,wY94,wX93,wY93,wX90,wY90,id,save,keep]
  exact save _).val
def wJ95 : Nat := (show Entry (keep (fJ0 (wX95 ||| wY95) (wX94 ||| wY94) ||| (wX91 ||| wY91))) from by
  dsimp [fJ0,wX95,wY95,wX94,wY94,wX91,wY91,id,save,keep]
  exact save _).val
def wJ96 : Nat := (show Entry (keep (fJ0 (wX96 ||| wY96) (wX95 ||| wY95) ||| (wX92 ||| wY92))) from by
  dsimp [fJ0,wX96,wY96,wX95,wY95,wX92,wY92,id,save,keep]
  exact save _).val
def wJ97 : Nat := (show Entry (keep (fJ0 (wX97 ||| wY97) (wX96 ||| wY96) ||| (wX93 ||| wY93))) from by
  dsimp [fJ0,wX97,wY97,wX96,wY96,wX93,wY93,id,save,keep]
  exact save _).val
def wJ98 : Nat := (show Entry (keep (fJ0 (wX98 ||| wY98) (wX97 ||| wY97) ||| (wX94 ||| wY94))) from by
  dsimp [fJ0,wX98,wY98,wX97,wY97,wX94,wY94,id,save,keep]
  exact save _).val
def wJ99 : Nat := (show Entry (keep (fJ0 (wX99 ||| wY99) (wX98 ||| wY98) ||| (wX95 ||| wY95))) from by
  dsimp [fJ0,wX99,wY99,wX98,wY98,wX95,wY95,id,save,keep]
  exact save _).val
def wJ100 : Nat := (show Entry (keep (fJ0 (wX100 ||| wY100) (wX99 ||| wY99) ||| (wX96 ||| wY96))) from by
  dsimp [fJ0,wX100,wY100,wX99,wY99,wX96,wY96,id,save,keep]
  exact save _).val
def wJ101 : Nat := (show Entry (keep (fJ0 (wX101 ||| wY101) (wX100 ||| wY100) ||| (wX97 ||| wY97))) from by
  dsimp [fJ0,wX101,wY101,wX100,wY100,wX97,wY97,id,save,keep]
  exact save _).val
def wJ102 : Nat := (show Entry (keep (fJ0 (wX102 ||| wY102) (wX101 ||| wY101) ||| (wX98 ||| wY98))) from by
  dsimp [fJ0,wX102,wY102,wX101,wY101,wX98,wY98,id,save,keep]
  exact save _).val
def wJ103 : Nat := (show Entry (keep (fJ0 (wX103 ||| wY103) (wX102 ||| wY102) ||| (wX99 ||| wY99))) from by
  dsimp [fJ0,wX103,wY103,wX102,wY102,wX99,wY99,id,save,keep]
  exact save _).val
def wJ104 : Nat := (show Entry (keep (fJ0 (wX104 ||| wY104) (wX103 ||| wY103) ||| (wX100 ||| wY100))) from by
  dsimp [fJ0,wX104,wY104,wX103,wY103,wX100,wY100,id,save,keep]
  exact save _).val
def wJ105 : Nat := (show Entry (keep (fJ0 (wX105 ||| wY105) (wX104 ||| wY104) ||| (wX101 ||| wY101))) from by
  dsimp [fJ0,wX105,wY105,wX104,wY104,wX101,wY101,id,save,keep]
  exact save _).val
def wJ106 : Nat := (show Entry (keep (fJ0 (wX106 ||| wY106) (wX105 ||| wY105) ||| (wX102 ||| wY102))) from by
  dsimp [fJ0,wX106,wY106,wX105,wY105,wX102,wY102,id,save,keep]
  exact save _).val
def wJ107 : Nat := (show Entry (keep (fJ0 (wX107 ||| wY107) (wX106 ||| wY106) ||| (wX103 ||| wY103))) from by
  dsimp [fJ0,wX107,wY107,wX106,wY106,wX103,wY103,id,save,keep]
  exact save _).val
def wJ108 : Nat := (show Entry (keep (fJ0 (wX108 ||| wY108) (wX107 ||| wY107) ||| (wX104 ||| wY104))) from by
  dsimp [fJ0,wX108,wY108,wX107,wY107,wX104,wY104,id,save,keep]
  exact save _).val
def wJ109 : Nat := (show Entry (keep (fJ0 (wX109 ||| wY109) (wX108 ||| wY108) ||| (wX105 ||| wY105))) from by
  dsimp [fJ0,wX109,wY109,wX108,wY108,wX105,wY105,id,save,keep]
  exact save _).val
def wJ110 : Nat := (show Entry (keep (fJ0 (wX110 ||| wY110) (wX109 ||| wY109) ||| (wX106 ||| wY106))) from by
  dsimp [fJ0,wX110,wY110,wX109,wY109,wX106,wY106,id,save,keep]
  exact save _).val
def wJ111 : Nat := (show Entry (keep (fJ0 (wX111 ||| wY111) (wX110 ||| wY110) ||| (wX107 ||| wY107))) from by
  dsimp [fJ0,wX111,wY111,wX110,wY110,wX107,wY107,id,save,keep]
  exact save _).val
def wJ112 : Nat := (show Entry (keep (fJ0 (wX112 ||| wY112) (wX111 ||| wY111) ||| (wX108 ||| wY108))) from by
  dsimp [fJ0,wX112,wY112,wX111,wY111,wX108,wY108,id,save,keep]
  exact save _).val
def wJ113 : Nat := (show Entry (keep (fJ0 (wX113 ||| wY113) (wX112 ||| wY112) ||| (wX109 ||| wY109))) from by
  dsimp [fJ0,wX113,wY113,wX112,wY112,wX109,wY109,id,save,keep]
  exact save _).val
def wJ114 : Nat := (show Entry (keep (fJ0 (wX114 ||| wY114) (wX113 ||| wY113) ||| (wX110 ||| wY110))) from by
  dsimp [fJ0,wX114,wY114,wX113,wY113,wX110,wY110,id,save,keep]
  exact save _).val
def wJ115 : Nat := (show Entry (keep (fJ0 (wX115 ||| wY115) (wX114 ||| wY114) ||| (wX111 ||| wY111))) from by
  dsimp [fJ0,wX115,wY115,wX114,wY114,wX111,wY111,id,save,keep]
  exact save _).val
def wJ116 : Nat := (show Entry (keep (fJ0 (wX116 ||| wY116) (wX115 ||| wY115) ||| (wX112 ||| wY112))) from by
  dsimp [fJ0,wX116,wY116,wX115,wY115,wX112,wY112,id,save,keep]
  exact save _).val
def wJ117 : Nat := (show Entry (keep (fJ0 (wX117 ||| wY117) (wX116 ||| wY116) ||| (wX113 ||| wY113))) from by
  dsimp [fJ0,wX117,wY117,wX116,wY116,wX113,wY113,id,save,keep]
  exact save _).val
def wJ118 : Nat := (show Entry (keep (fJ0 (wX118 ||| wY118) (wX117 ||| wY117) ||| (wX114 ||| wY114))) from by
  dsimp [fJ0,wX118,wY118,wX117,wY117,wX114,wY114,id,save,keep]
  exact save _).val
def wJ119 : Nat := (show Entry (keep (fJ0 (wX119 ||| wY119) (wX118 ||| wY118) ||| (wX115 ||| wY115))) from by
  dsimp [fJ0,wX119,wY119,wX118,wY118,wX115,wY115,id,save,keep]
  exact save _).val
def wJ120 : Nat := (show Entry (keep (fJ0 (wX120 ||| wY120) (wX119 ||| wY119) ||| (wX116 ||| wY116))) from by
  dsimp [fJ0,wX120,wY120,wX119,wY119,wX116,wY116,id,save,keep]
  exact save _).val
def wJ121 : Nat := (show Entry (keep (fJ0 (wX121 ||| wY121) (wX120 ||| wY120) ||| (wX117 ||| wY117))) from by
  dsimp [fJ0,wX121,wY121,wX120,wY120,wX117,wY117,id,save,keep]
  exact save _).val
def wJ122 : Nat := (show Entry (keep (fJ0 (wX122 ||| wY122) (wX121 ||| wY121) ||| (wX118 ||| wY118))) from by
  dsimp [fJ0,wX122,wY122,wX121,wY121,wX118,wY118,id,save,keep]
  exact save _).val
def wJ123 : Nat := (show Entry (keep (fJ0 (wX123 ||| wY123) (wX122 ||| wY122) ||| (wX119 ||| wY119))) from by
  dsimp [fJ0,wX123,wY123,wX122,wY122,wX119,wY119,id,save,keep]
  exact save _).val
def wJ124 : Nat := (show Entry (keep (fJ0 (wX124 ||| wY124) (wX123 ||| wY123) ||| (wX120 ||| wY120))) from by
  dsimp [fJ0,wX124,wY124,wX123,wY123,wX120,wY120,id,save,keep]
  exact save _).val
def wJ125 : Nat := (show Entry (keep (fJ0 (wX125 ||| wY125) (wX124 ||| wY124) ||| (wX121 ||| wY121))) from by
  dsimp [fJ0,wX125,wY125,wX124,wY124,wX121,wY121,id,save,keep]
  exact save _).val
def wJ126 : Nat := (show Entry (keep (fJ0 (wX126 ||| wY126) (wX125 ||| wY125) ||| (wX122 ||| wY122))) from by
  dsimp [fJ0,wX126,wY126,wX125,wY125,wX122,wY122,id,save,keep]
  exact save _).val
def wJ127 : Nat := (show Entry (keep (fJ0 (wX127 ||| wY127) (wX126 ||| wY126) ||| (wX123 ||| wY123))) from by
  dsimp [fJ0,wX127,wY127,wX126,wY126,wX123,wY123,id,save,keep]
  exact save _).val
def rJ : List Nat := [wJ0,wJ1,wJ2,wJ3,wJ4,wJ5,wJ6,wJ7,wJ8,wJ9,wJ10,wJ11,wJ12,wJ13,wJ14,wJ15,wJ16,wJ17,wJ18,wJ19,wJ20,wJ21,wJ22,wJ23,wJ24,wJ25,wJ26,wJ27,wJ28,wJ29,wJ30,wJ31,wJ32,wJ33,wJ34,wJ35,wJ36,wJ37,wJ38,wJ39,wJ40,wJ41,wJ42,wJ43,wJ44,wJ45,wJ46,wJ47,wJ48,wJ49,wJ50,wJ51,wJ52,wJ53,wJ54,wJ55,wJ56,wJ57,wJ58,wJ59,wJ60,wJ61,wJ62,wJ63,wJ64,wJ65,wJ66,wJ67,wJ68,wJ69,wJ70,wJ71,wJ72,wJ73,wJ74,wJ75,wJ76,wJ77,wJ78,wJ79,wJ80,wJ81,wJ82,wJ83,wJ84,wJ85,wJ86,wJ87,wJ88,wJ89,wJ90,wJ91,wJ92,wJ93,wJ94,wJ95,wJ96,wJ97,wJ98,wJ99,wJ100,wJ101,wJ102,wJ103,wJ104,wJ105,wJ106,wJ107,wJ108,wJ109,wJ110,wJ111,wJ112,wJ113,wJ114,wJ115,wJ116,wJ117,wJ118,wJ119,wJ120,wJ121,wJ122,wJ123,wJ124,wJ125,wJ126,wJ127]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tJ : Segment 33554432 rU m13 rJ 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hJ : Holds 33554432 128 [m13,m17,m11,m5,m7,m6,m10,m9,m12,m8] rJ := stage _ _ (by decide) _ _ _ _ hU tJ
#print axioms hJ
def fK0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 16) ||| (a <<< 256) ||| (a <<< 4096) ||| (a <<< 65536) ||| (a <<< 1048576) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554416) ||| (b >>> 33554176) ||| (b >>> 33550336) ||| (b >>> 33488896) ||| (b >>> 32505856) ||| (b >>> 16777216)
def wK0 : Nat := (show Entry (keep (fK0 wJ0 0)) from by
  dsimp [fK0,wJ0,id,save,keep]
  exact save _).val
def wK1 : Nat := (show Entry (keep (fK0 wJ1 wJ0)) from by
  dsimp [fK0,wJ1,wJ0,id,save,keep]
  exact save _).val
def wK2 : Nat := (show Entry (keep (fK0 wJ2 wJ1)) from by
  dsimp [fK0,wJ2,wJ1,id,save,keep]
  exact save _).val
def wK3 : Nat := (show Entry (keep (fK0 wJ3 wJ2)) from by
  dsimp [fK0,wJ3,wJ2,id,save,keep]
  exact save _).val
def wK4 : Nat := (show Entry (keep (fK0 wJ4 wJ3)) from by
  dsimp [fK0,wJ4,wJ3,id,save,keep]
  exact save _).val
def wK5 : Nat := (show Entry (keep (fK0 wJ5 wJ4)) from by
  dsimp [fK0,wJ5,wJ4,id,save,keep]
  exact save _).val
def wK6 : Nat := (show Entry (keep (fK0 wJ6 wJ5)) from by
  dsimp [fK0,wJ6,wJ5,id,save,keep]
  exact save _).val
def wK7 : Nat := (show Entry (keep (fK0 wJ7 wJ6)) from by
  dsimp [fK0,wJ7,wJ6,id,save,keep]
  exact save _).val
def wK8 : Nat := (show Entry (keep (fK0 wJ8 wJ7 ||| wJ0)) from by
  dsimp [fK0,wJ8,wJ7,wJ0,id,save,keep]
  exact save _).val
def wK9 : Nat := (show Entry (keep (fK0 wJ9 wJ8 ||| wJ1)) from by
  dsimp [fK0,wJ9,wJ8,wJ1,id,save,keep]
  exact save _).val
def wK10 : Nat := (show Entry (keep (fK0 wJ10 wJ9 ||| wJ2)) from by
  dsimp [fK0,wJ10,wJ9,wJ2,id,save,keep]
  exact save _).val
def wK11 : Nat := (show Entry (keep (fK0 wJ11 wJ10 ||| wJ3)) from by
  dsimp [fK0,wJ11,wJ10,wJ3,id,save,keep]
  exact save _).val
def wK12 : Nat := (show Entry (keep (fK0 wJ12 wJ11 ||| wJ4)) from by
  dsimp [fK0,wJ12,wJ11,wJ4,id,save,keep]
  exact save _).val
def wK13 : Nat := (show Entry (keep (fK0 wJ13 wJ12 ||| wJ5)) from by
  dsimp [fK0,wJ13,wJ12,wJ5,id,save,keep]
  exact save _).val
def wK14 : Nat := (show Entry (keep (fK0 wJ14 wJ13 ||| wJ6)) from by
  dsimp [fK0,wJ14,wJ13,wJ6,id,save,keep]
  exact save _).val
def wK15 : Nat := (show Entry (keep (fK0 wJ15 wJ14 ||| wJ7)) from by
  dsimp [fK0,wJ15,wJ14,wJ7,id,save,keep]
  exact save _).val
def wK16 : Nat := (show Entry (keep (fK0 wJ16 wJ15 ||| wJ8)) from by
  dsimp [fK0,wJ16,wJ15,wJ8,id,save,keep]
  exact save _).val
def wK17 : Nat := (show Entry (keep (fK0 wJ17 wJ16 ||| wJ9)) from by
  dsimp [fK0,wJ17,wJ16,wJ9,id,save,keep]
  exact save _).val
def wK18 : Nat := (show Entry (keep (fK0 wJ18 wJ17 ||| wJ10)) from by
  dsimp [fK0,wJ18,wJ17,wJ10,id,save,keep]
  exact save _).val
def wK19 : Nat := (show Entry (keep (fK0 wJ19 wJ18 ||| wJ11)) from by
  dsimp [fK0,wJ19,wJ18,wJ11,id,save,keep]
  exact save _).val
def wK20 : Nat := (show Entry (keep (fK0 wJ20 wJ19 ||| wJ12)) from by
  dsimp [fK0,wJ20,wJ19,wJ12,id,save,keep]
  exact save _).val
def wK21 : Nat := (show Entry (keep (fK0 wJ21 wJ20 ||| wJ13)) from by
  dsimp [fK0,wJ21,wJ20,wJ13,id,save,keep]
  exact save _).val
def wK22 : Nat := (show Entry (keep (fK0 wJ22 wJ21 ||| wJ14)) from by
  dsimp [fK0,wJ22,wJ21,wJ14,id,save,keep]
  exact save _).val
def wK23 : Nat := (show Entry (keep (fK0 wJ23 wJ22 ||| wJ15)) from by
  dsimp [fK0,wJ23,wJ22,wJ15,id,save,keep]
  exact save _).val
def wK24 : Nat := (show Entry (keep (fK0 wJ24 wJ23 ||| wJ16)) from by
  dsimp [fK0,wJ24,wJ23,wJ16,id,save,keep]
  exact save _).val
def wK25 : Nat := (show Entry (keep (fK0 wJ25 wJ24 ||| wJ17)) from by
  dsimp [fK0,wJ25,wJ24,wJ17,id,save,keep]
  exact save _).val
def wK26 : Nat := (show Entry (keep (fK0 wJ26 wJ25 ||| wJ18)) from by
  dsimp [fK0,wJ26,wJ25,wJ18,id,save,keep]
  exact save _).val
def wK27 : Nat := (show Entry (keep (fK0 wJ27 wJ26 ||| wJ19)) from by
  dsimp [fK0,wJ27,wJ26,wJ19,id,save,keep]
  exact save _).val
def wK28 : Nat := (show Entry (keep (fK0 wJ28 wJ27 ||| wJ20)) from by
  dsimp [fK0,wJ28,wJ27,wJ20,id,save,keep]
  exact save _).val
def wK29 : Nat := (show Entry (keep (fK0 wJ29 wJ28 ||| wJ21)) from by
  dsimp [fK0,wJ29,wJ28,wJ21,id,save,keep]
  exact save _).val
def wK30 : Nat := (show Entry (keep (fK0 wJ30 wJ29 ||| wJ22)) from by
  dsimp [fK0,wJ30,wJ29,wJ22,id,save,keep]
  exact save _).val
def wK31 : Nat := (show Entry (keep (fK0 wJ31 wJ30 ||| wJ23)) from by
  dsimp [fK0,wJ31,wJ30,wJ23,id,save,keep]
  exact save _).val
def wK32 : Nat := (show Entry (keep (fK0 wJ32 wJ31 ||| wJ24)) from by
  dsimp [fK0,wJ32,wJ31,wJ24,id,save,keep]
  exact save _).val
def wK33 : Nat := (show Entry (keep (fK0 wJ33 wJ32 ||| wJ25)) from by
  dsimp [fK0,wJ33,wJ32,wJ25,id,save,keep]
  exact save _).val
def wK34 : Nat := (show Entry (keep (fK0 wJ34 wJ33 ||| wJ26)) from by
  dsimp [fK0,wJ34,wJ33,wJ26,id,save,keep]
  exact save _).val
def wK35 : Nat := (show Entry (keep (fK0 wJ35 wJ34 ||| wJ27)) from by
  dsimp [fK0,wJ35,wJ34,wJ27,id,save,keep]
  exact save _).val
def wK36 : Nat := (show Entry (keep (fK0 wJ36 wJ35 ||| wJ28)) from by
  dsimp [fK0,wJ36,wJ35,wJ28,id,save,keep]
  exact save _).val
def wK37 : Nat := (show Entry (keep (fK0 wJ37 wJ36 ||| wJ29)) from by
  dsimp [fK0,wJ37,wJ36,wJ29,id,save,keep]
  exact save _).val
def wK38 : Nat := (show Entry (keep (fK0 wJ38 wJ37 ||| wJ30)) from by
  dsimp [fK0,wJ38,wJ37,wJ30,id,save,keep]
  exact save _).val
def wK39 : Nat := (show Entry (keep (fK0 wJ39 wJ38 ||| wJ31)) from by
  dsimp [fK0,wJ39,wJ38,wJ31,id,save,keep]
  exact save _).val
def wK40 : Nat := (show Entry (keep (fK0 wJ40 wJ39 ||| wJ32)) from by
  dsimp [fK0,wJ40,wJ39,wJ32,id,save,keep]
  exact save _).val
def wK41 : Nat := (show Entry (keep (fK0 wJ41 wJ40 ||| wJ33)) from by
  dsimp [fK0,wJ41,wJ40,wJ33,id,save,keep]
  exact save _).val
def wK42 : Nat := (show Entry (keep (fK0 wJ42 wJ41 ||| wJ34)) from by
  dsimp [fK0,wJ42,wJ41,wJ34,id,save,keep]
  exact save _).val
def wK43 : Nat := (show Entry (keep (fK0 wJ43 wJ42 ||| wJ35)) from by
  dsimp [fK0,wJ43,wJ42,wJ35,id,save,keep]
  exact save _).val
def wK44 : Nat := (show Entry (keep (fK0 wJ44 wJ43 ||| wJ36)) from by
  dsimp [fK0,wJ44,wJ43,wJ36,id,save,keep]
  exact save _).val
def wK45 : Nat := (show Entry (keep (fK0 wJ45 wJ44 ||| wJ37)) from by
  dsimp [fK0,wJ45,wJ44,wJ37,id,save,keep]
  exact save _).val
def wK46 : Nat := (show Entry (keep (fK0 wJ46 wJ45 ||| wJ38)) from by
  dsimp [fK0,wJ46,wJ45,wJ38,id,save,keep]
  exact save _).val
def wK47 : Nat := (show Entry (keep (fK0 wJ47 wJ46 ||| wJ39)) from by
  dsimp [fK0,wJ47,wJ46,wJ39,id,save,keep]
  exact save _).val
def wK48 : Nat := (show Entry (keep (fK0 wJ48 wJ47 ||| wJ40)) from by
  dsimp [fK0,wJ48,wJ47,wJ40,id,save,keep]
  exact save _).val
def wK49 : Nat := (show Entry (keep (fK0 wJ49 wJ48 ||| wJ41)) from by
  dsimp [fK0,wJ49,wJ48,wJ41,id,save,keep]
  exact save _).val
def wK50 : Nat := (show Entry (keep (fK0 wJ50 wJ49 ||| wJ42)) from by
  dsimp [fK0,wJ50,wJ49,wJ42,id,save,keep]
  exact save _).val
def wK51 : Nat := (show Entry (keep (fK0 wJ51 wJ50 ||| wJ43)) from by
  dsimp [fK0,wJ51,wJ50,wJ43,id,save,keep]
  exact save _).val
def wK52 : Nat := (show Entry (keep (fK0 wJ52 wJ51 ||| wJ44)) from by
  dsimp [fK0,wJ52,wJ51,wJ44,id,save,keep]
  exact save _).val
def wK53 : Nat := (show Entry (keep (fK0 wJ53 wJ52 ||| wJ45)) from by
  dsimp [fK0,wJ53,wJ52,wJ45,id,save,keep]
  exact save _).val
def wK54 : Nat := (show Entry (keep (fK0 wJ54 wJ53 ||| wJ46)) from by
  dsimp [fK0,wJ54,wJ53,wJ46,id,save,keep]
  exact save _).val
def wK55 : Nat := (show Entry (keep (fK0 wJ55 wJ54 ||| wJ47)) from by
  dsimp [fK0,wJ55,wJ54,wJ47,id,save,keep]
  exact save _).val
def wK56 : Nat := (show Entry (keep (fK0 wJ56 wJ55 ||| wJ48)) from by
  dsimp [fK0,wJ56,wJ55,wJ48,id,save,keep]
  exact save _).val
def wK57 : Nat := (show Entry (keep (fK0 wJ57 wJ56 ||| wJ49)) from by
  dsimp [fK0,wJ57,wJ56,wJ49,id,save,keep]
  exact save _).val
def wK58 : Nat := (show Entry (keep (fK0 wJ58 wJ57 ||| wJ50)) from by
  dsimp [fK0,wJ58,wJ57,wJ50,id,save,keep]
  exact save _).val
def wK59 : Nat := (show Entry (keep (fK0 wJ59 wJ58 ||| wJ51)) from by
  dsimp [fK0,wJ59,wJ58,wJ51,id,save,keep]
  exact save _).val
def wK60 : Nat := (show Entry (keep (fK0 wJ60 wJ59 ||| wJ52)) from by
  dsimp [fK0,wJ60,wJ59,wJ52,id,save,keep]
  exact save _).val
def wK61 : Nat := (show Entry (keep (fK0 wJ61 wJ60 ||| wJ53)) from by
  dsimp [fK0,wJ61,wJ60,wJ53,id,save,keep]
  exact save _).val
def wK62 : Nat := (show Entry (keep (fK0 wJ62 wJ61 ||| wJ54)) from by
  dsimp [fK0,wJ62,wJ61,wJ54,id,save,keep]
  exact save _).val
def wK63 : Nat := (show Entry (keep (fK0 wJ63 wJ62 ||| wJ55)) from by
  dsimp [fK0,wJ63,wJ62,wJ55,id,save,keep]
  exact save _).val
def wK64 : Nat := (show Entry (keep (fK0 wJ64 wJ63 ||| wJ56)) from by
  dsimp [fK0,wJ64,wJ63,wJ56,id,save,keep]
  exact save _).val
def wK65 : Nat := (show Entry (keep (fK0 wJ65 wJ64 ||| wJ57)) from by
  dsimp [fK0,wJ65,wJ64,wJ57,id,save,keep]
  exact save _).val
def wK66 : Nat := (show Entry (keep (fK0 wJ66 wJ65 ||| wJ58)) from by
  dsimp [fK0,wJ66,wJ65,wJ58,id,save,keep]
  exact save _).val
def wK67 : Nat := (show Entry (keep (fK0 wJ67 wJ66 ||| wJ59)) from by
  dsimp [fK0,wJ67,wJ66,wJ59,id,save,keep]
  exact save _).val
def wK68 : Nat := (show Entry (keep (fK0 wJ68 wJ67 ||| wJ60)) from by
  dsimp [fK0,wJ68,wJ67,wJ60,id,save,keep]
  exact save _).val
def wK69 : Nat := (show Entry (keep (fK0 wJ69 wJ68 ||| wJ61)) from by
  dsimp [fK0,wJ69,wJ68,wJ61,id,save,keep]
  exact save _).val
def wK70 : Nat := (show Entry (keep (fK0 wJ70 wJ69 ||| wJ62)) from by
  dsimp [fK0,wJ70,wJ69,wJ62,id,save,keep]
  exact save _).val
def wK71 : Nat := (show Entry (keep (fK0 wJ71 wJ70 ||| wJ63)) from by
  dsimp [fK0,wJ71,wJ70,wJ63,id,save,keep]
  exact save _).val
def wK72 : Nat := (show Entry (keep (fK0 wJ72 wJ71 ||| wJ64)) from by
  dsimp [fK0,wJ72,wJ71,wJ64,id,save,keep]
  exact save _).val
def wK73 : Nat := (show Entry (keep (fK0 wJ73 wJ72 ||| wJ65)) from by
  dsimp [fK0,wJ73,wJ72,wJ65,id,save,keep]
  exact save _).val
def wK74 : Nat := (show Entry (keep (fK0 wJ74 wJ73 ||| wJ66)) from by
  dsimp [fK0,wJ74,wJ73,wJ66,id,save,keep]
  exact save _).val
def wK75 : Nat := (show Entry (keep (fK0 wJ75 wJ74 ||| wJ67)) from by
  dsimp [fK0,wJ75,wJ74,wJ67,id,save,keep]
  exact save _).val
def wK76 : Nat := (show Entry (keep (fK0 wJ76 wJ75 ||| wJ68)) from by
  dsimp [fK0,wJ76,wJ75,wJ68,id,save,keep]
  exact save _).val
def wK77 : Nat := (show Entry (keep (fK0 wJ77 wJ76 ||| wJ69)) from by
  dsimp [fK0,wJ77,wJ76,wJ69,id,save,keep]
  exact save _).val
def wK78 : Nat := (show Entry (keep (fK0 wJ78 wJ77 ||| wJ70)) from by
  dsimp [fK0,wJ78,wJ77,wJ70,id,save,keep]
  exact save _).val
def wK79 : Nat := (show Entry (keep (fK0 wJ79 wJ78 ||| wJ71)) from by
  dsimp [fK0,wJ79,wJ78,wJ71,id,save,keep]
  exact save _).val
def wK80 : Nat := (show Entry (keep (fK0 wJ80 wJ79 ||| wJ72)) from by
  dsimp [fK0,wJ80,wJ79,wJ72,id,save,keep]
  exact save _).val
def wK81 : Nat := (show Entry (keep (fK0 wJ81 wJ80 ||| wJ73)) from by
  dsimp [fK0,wJ81,wJ80,wJ73,id,save,keep]
  exact save _).val
def wK82 : Nat := (show Entry (keep (fK0 wJ82 wJ81 ||| wJ74)) from by
  dsimp [fK0,wJ82,wJ81,wJ74,id,save,keep]
  exact save _).val
def wK83 : Nat := (show Entry (keep (fK0 wJ83 wJ82 ||| wJ75)) from by
  dsimp [fK0,wJ83,wJ82,wJ75,id,save,keep]
  exact save _).val
def wK84 : Nat := (show Entry (keep (fK0 wJ84 wJ83 ||| wJ76)) from by
  dsimp [fK0,wJ84,wJ83,wJ76,id,save,keep]
  exact save _).val
def wK85 : Nat := (show Entry (keep (fK0 wJ85 wJ84 ||| wJ77)) from by
  dsimp [fK0,wJ85,wJ84,wJ77,id,save,keep]
  exact save _).val
def wK86 : Nat := (show Entry (keep (fK0 wJ86 wJ85 ||| wJ78)) from by
  dsimp [fK0,wJ86,wJ85,wJ78,id,save,keep]
  exact save _).val
def wK87 : Nat := (show Entry (keep (fK0 wJ87 wJ86 ||| wJ79)) from by
  dsimp [fK0,wJ87,wJ86,wJ79,id,save,keep]
  exact save _).val
def wK88 : Nat := (show Entry (keep (fK0 wJ88 wJ87 ||| wJ80)) from by
  dsimp [fK0,wJ88,wJ87,wJ80,id,save,keep]
  exact save _).val
def wK89 : Nat := (show Entry (keep (fK0 wJ89 wJ88 ||| wJ81)) from by
  dsimp [fK0,wJ89,wJ88,wJ81,id,save,keep]
  exact save _).val
def wK90 : Nat := (show Entry (keep (fK0 wJ90 wJ89 ||| wJ82)) from by
  dsimp [fK0,wJ90,wJ89,wJ82,id,save,keep]
  exact save _).val
def wK91 : Nat := (show Entry (keep (fK0 wJ91 wJ90 ||| wJ83)) from by
  dsimp [fK0,wJ91,wJ90,wJ83,id,save,keep]
  exact save _).val
def wK92 : Nat := (show Entry (keep (fK0 wJ92 wJ91 ||| wJ84)) from by
  dsimp [fK0,wJ92,wJ91,wJ84,id,save,keep]
  exact save _).val
def wK93 : Nat := (show Entry (keep (fK0 wJ93 wJ92 ||| wJ85)) from by
  dsimp [fK0,wJ93,wJ92,wJ85,id,save,keep]
  exact save _).val
def wK94 : Nat := (show Entry (keep (fK0 wJ94 wJ93 ||| wJ86)) from by
  dsimp [fK0,wJ94,wJ93,wJ86,id,save,keep]
  exact save _).val
def wK95 : Nat := (show Entry (keep (fK0 wJ95 wJ94 ||| wJ87)) from by
  dsimp [fK0,wJ95,wJ94,wJ87,id,save,keep]
  exact save _).val
def wK96 : Nat := (show Entry (keep (fK0 wJ96 wJ95 ||| wJ88)) from by
  dsimp [fK0,wJ96,wJ95,wJ88,id,save,keep]
  exact save _).val
def wK97 : Nat := (show Entry (keep (fK0 wJ97 wJ96 ||| wJ89)) from by
  dsimp [fK0,wJ97,wJ96,wJ89,id,save,keep]
  exact save _).val
def wK98 : Nat := (show Entry (keep (fK0 wJ98 wJ97 ||| wJ90)) from by
  dsimp [fK0,wJ98,wJ97,wJ90,id,save,keep]
  exact save _).val
def wK99 : Nat := (show Entry (keep (fK0 wJ99 wJ98 ||| wJ91)) from by
  dsimp [fK0,wJ99,wJ98,wJ91,id,save,keep]
  exact save _).val
def wK100 : Nat := (show Entry (keep (fK0 wJ100 wJ99 ||| wJ92)) from by
  dsimp [fK0,wJ100,wJ99,wJ92,id,save,keep]
  exact save _).val
def wK101 : Nat := (show Entry (keep (fK0 wJ101 wJ100 ||| wJ93)) from by
  dsimp [fK0,wJ101,wJ100,wJ93,id,save,keep]
  exact save _).val
def wK102 : Nat := (show Entry (keep (fK0 wJ102 wJ101 ||| wJ94)) from by
  dsimp [fK0,wJ102,wJ101,wJ94,id,save,keep]
  exact save _).val
def wK103 : Nat := (show Entry (keep (fK0 wJ103 wJ102 ||| wJ95)) from by
  dsimp [fK0,wJ103,wJ102,wJ95,id,save,keep]
  exact save _).val
def wK104 : Nat := (show Entry (keep (fK0 wJ104 wJ103 ||| wJ96)) from by
  dsimp [fK0,wJ104,wJ103,wJ96,id,save,keep]
  exact save _).val
def wK105 : Nat := (show Entry (keep (fK0 wJ105 wJ104 ||| wJ97)) from by
  dsimp [fK0,wJ105,wJ104,wJ97,id,save,keep]
  exact save _).val
def wK106 : Nat := (show Entry (keep (fK0 wJ106 wJ105 ||| wJ98)) from by
  dsimp [fK0,wJ106,wJ105,wJ98,id,save,keep]
  exact save _).val
def wK107 : Nat := (show Entry (keep (fK0 wJ107 wJ106 ||| wJ99)) from by
  dsimp [fK0,wJ107,wJ106,wJ99,id,save,keep]
  exact save _).val
def wK108 : Nat := (show Entry (keep (fK0 wJ108 wJ107 ||| wJ100)) from by
  dsimp [fK0,wJ108,wJ107,wJ100,id,save,keep]
  exact save _).val
def wK109 : Nat := (show Entry (keep (fK0 wJ109 wJ108 ||| wJ101)) from by
  dsimp [fK0,wJ109,wJ108,wJ101,id,save,keep]
  exact save _).val
def wK110 : Nat := (show Entry (keep (fK0 wJ110 wJ109 ||| wJ102)) from by
  dsimp [fK0,wJ110,wJ109,wJ102,id,save,keep]
  exact save _).val
def wK111 : Nat := (show Entry (keep (fK0 wJ111 wJ110 ||| wJ103)) from by
  dsimp [fK0,wJ111,wJ110,wJ103,id,save,keep]
  exact save _).val
def wK112 : Nat := (show Entry (keep (fK0 wJ112 wJ111 ||| wJ104)) from by
  dsimp [fK0,wJ112,wJ111,wJ104,id,save,keep]
  exact save _).val
def wK113 : Nat := (show Entry (keep (fK0 wJ113 wJ112 ||| wJ105)) from by
  dsimp [fK0,wJ113,wJ112,wJ105,id,save,keep]
  exact save _).val
def wK114 : Nat := (show Entry (keep (fK0 wJ114 wJ113 ||| wJ106)) from by
  dsimp [fK0,wJ114,wJ113,wJ106,id,save,keep]
  exact save _).val
def wK115 : Nat := (show Entry (keep (fK0 wJ115 wJ114 ||| wJ107)) from by
  dsimp [fK0,wJ115,wJ114,wJ107,id,save,keep]
  exact save _).val
def wK116 : Nat := (show Entry (keep (fK0 wJ116 wJ115 ||| wJ108)) from by
  dsimp [fK0,wJ116,wJ115,wJ108,id,save,keep]
  exact save _).val
def wK117 : Nat := (show Entry (keep (fK0 wJ117 wJ116 ||| wJ109)) from by
  dsimp [fK0,wJ117,wJ116,wJ109,id,save,keep]
  exact save _).val
def wK118 : Nat := (show Entry (keep (fK0 wJ118 wJ117 ||| wJ110)) from by
  dsimp [fK0,wJ118,wJ117,wJ110,id,save,keep]
  exact save _).val
def wK119 : Nat := (show Entry (keep (fK0 wJ119 wJ118 ||| wJ111)) from by
  dsimp [fK0,wJ119,wJ118,wJ111,id,save,keep]
  exact save _).val
def wK120 : Nat := (show Entry (keep (fK0 wJ120 wJ119 ||| wJ112)) from by
  dsimp [fK0,wJ120,wJ119,wJ112,id,save,keep]
  exact save _).val
def wK121 : Nat := (show Entry (keep (fK0 wJ121 wJ120 ||| wJ113)) from by
  dsimp [fK0,wJ121,wJ120,wJ113,id,save,keep]
  exact save _).val
def wK122 : Nat := (show Entry (keep (fK0 wJ122 wJ121 ||| wJ114)) from by
  dsimp [fK0,wJ122,wJ121,wJ114,id,save,keep]
  exact save _).val
def wK123 : Nat := (show Entry (keep (fK0 wJ123 wJ122 ||| wJ115)) from by
  dsimp [fK0,wJ123,wJ122,wJ115,id,save,keep]
  exact save _).val
def wK124 : Nat := (show Entry (keep (fK0 wJ124 wJ123 ||| wJ116)) from by
  dsimp [fK0,wJ124,wJ123,wJ116,id,save,keep]
  exact save _).val
def wK125 : Nat := (show Entry (keep (fK0 wJ125 wJ124 ||| wJ117)) from by
  dsimp [fK0,wJ125,wJ124,wJ117,id,save,keep]
  exact save _).val
def wK126 : Nat := (show Entry (keep (fK0 wJ126 wJ125 ||| wJ118)) from by
  dsimp [fK0,wJ126,wJ125,wJ118,id,save,keep]
  exact save _).val
def wK127 : Nat := (show Entry (keep (fK0 wJ127 wJ126 ||| wJ119)) from by
  dsimp [fK0,wJ127,wJ126,wJ119,id,save,keep]
  exact save _).val
def rK : List Nat := [wK0,wK1,wK2,wK3,wK4,wK5,wK6,wK7,wK8,wK9,wK10,wK11,wK12,wK13,wK14,wK15,wK16,wK17,wK18,wK19,wK20,wK21,wK22,wK23,wK24,wK25,wK26,wK27,wK28,wK29,wK30,wK31,wK32,wK33,wK34,wK35,wK36,wK37,wK38,wK39,wK40,wK41,wK42,wK43,wK44,wK45,wK46,wK47,wK48,wK49,wK50,wK51,wK52,wK53,wK54,wK55,wK56,wK57,wK58,wK59,wK60,wK61,wK62,wK63,wK64,wK65,wK66,wK67,wK68,wK69,wK70,wK71,wK72,wK73,wK74,wK75,wK76,wK77,wK78,wK79,wK80,wK81,wK82,wK83,wK84,wK85,wK86,wK87,wK88,wK89,wK90,wK91,wK92,wK93,wK94,wK95,wK96,wK97,wK98,wK99,wK100,wK101,wK102,wK103,wK104,wK105,wK106,wK107,wK108,wK109,wK110,wK111,wK112,wK113,wK114,wK115,wK116,wK117,wK118,wK119,wK120,wK121,wK122,wK123,wK124,wK125,wK126,wK127]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tK : Segment 33554432 rJ m4 rK 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hK : Holds 33554432 128 [m4,m13,m17,m11,m5,m7,m6,m10,m9,m12,m8] rK := stage _ _ (by decide) _ _ _ _ hJ tK
#print axioms hK
def fL0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 8) ||| (a <<< 64) ||| (a <<< 512) ||| (a <<< 4096) ||| (a <<< 32768) ||| (a <<< 262144) ||| (a <<< 2097152) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554424) ||| (b >>> 33554368) ||| (b >>> 33553920) ||| (b >>> 33550336) ||| (b >>> 33521664) ||| (b >>> 33292288) ||| (b >>> 31457280) ||| (b >>> 16777216)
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
def wL4 : Nat := (show Entry (keep (fL0 wK4 wK3 ||| wK0)) from by
  dsimp [fL0,wK4,wK3,wK0,id,save,keep]
  exact save _).val
def wL5 : Nat := (show Entry (keep (fL0 wK5 wK4 ||| wK1)) from by
  dsimp [fL0,wK5,wK4,wK1,id,save,keep]
  exact save _).val
def wL6 : Nat := (show Entry (keep (fL0 wK6 wK5 ||| wK2)) from by
  dsimp [fL0,wK6,wK5,wK2,id,save,keep]
  exact save _).val
def wL7 : Nat := (show Entry (keep (fL0 wK7 wK6 ||| wK3)) from by
  dsimp [fL0,wK7,wK6,wK3,id,save,keep]
  exact save _).val
def wL8 : Nat := (show Entry (keep (fL0 wK8 wK7 ||| wK4)) from by
  dsimp [fL0,wK8,wK7,wK4,id,save,keep]
  exact save _).val
def wL9 : Nat := (show Entry (keep (fL0 wK9 wK8 ||| wK5)) from by
  dsimp [fL0,wK9,wK8,wK5,id,save,keep]
  exact save _).val
def wL10 : Nat := (show Entry (keep (fL0 wK10 wK9 ||| wK6)) from by
  dsimp [fL0,wK10,wK9,wK6,id,save,keep]
  exact save _).val
def wL11 : Nat := (show Entry (keep (fL0 wK11 wK10 ||| wK7)) from by
  dsimp [fL0,wK11,wK10,wK7,id,save,keep]
  exact save _).val
def wL12 : Nat := (show Entry (keep (fL0 wK12 wK11 ||| wK8)) from by
  dsimp [fL0,wK12,wK11,wK8,id,save,keep]
  exact save _).val
def wL13 : Nat := (show Entry (keep (fL0 wK13 wK12 ||| wK9)) from by
  dsimp [fL0,wK13,wK12,wK9,id,save,keep]
  exact save _).val
def wL14 : Nat := (show Entry (keep (fL0 wK14 wK13 ||| wK10)) from by
  dsimp [fL0,wK14,wK13,wK10,id,save,keep]
  exact save _).val
def wL15 : Nat := (show Entry (keep (fL0 wK15 wK14 ||| wK11)) from by
  dsimp [fL0,wK15,wK14,wK11,id,save,keep]
  exact save _).val
def wL16 : Nat := (show Entry (keep (fL0 wK16 wK15 ||| wK12)) from by
  dsimp [fL0,wK16,wK15,wK12,id,save,keep]
  exact save _).val
def wL17 : Nat := (show Entry (keep (fL0 wK17 wK16 ||| wK13)) from by
  dsimp [fL0,wK17,wK16,wK13,id,save,keep]
  exact save _).val
def wL18 : Nat := (show Entry (keep (fL0 wK18 wK17 ||| wK14)) from by
  dsimp [fL0,wK18,wK17,wK14,id,save,keep]
  exact save _).val
def wL19 : Nat := (show Entry (keep (fL0 wK19 wK18 ||| wK15)) from by
  dsimp [fL0,wK19,wK18,wK15,id,save,keep]
  exact save _).val
def wL20 : Nat := (show Entry (keep (fL0 wK20 wK19 ||| wK16)) from by
  dsimp [fL0,wK20,wK19,wK16,id,save,keep]
  exact save _).val
def wL21 : Nat := (show Entry (keep (fL0 wK21 wK20 ||| wK17)) from by
  dsimp [fL0,wK21,wK20,wK17,id,save,keep]
  exact save _).val
def wL22 : Nat := (show Entry (keep (fL0 wK22 wK21 ||| wK18)) from by
  dsimp [fL0,wK22,wK21,wK18,id,save,keep]
  exact save _).val
def wL23 : Nat := (show Entry (keep (fL0 wK23 wK22 ||| wK19)) from by
  dsimp [fL0,wK23,wK22,wK19,id,save,keep]
  exact save _).val
def wL24 : Nat := (show Entry (keep (fL0 wK24 wK23 ||| wK20)) from by
  dsimp [fL0,wK24,wK23,wK20,id,save,keep]
  exact save _).val
def wL25 : Nat := (show Entry (keep (fL0 wK25 wK24 ||| wK21)) from by
  dsimp [fL0,wK25,wK24,wK21,id,save,keep]
  exact save _).val
def wL26 : Nat := (show Entry (keep (fL0 wK26 wK25 ||| wK22)) from by
  dsimp [fL0,wK26,wK25,wK22,id,save,keep]
  exact save _).val
def wL27 : Nat := (show Entry (keep (fL0 wK27 wK26 ||| wK23)) from by
  dsimp [fL0,wK27,wK26,wK23,id,save,keep]
  exact save _).val
def wL28 : Nat := (show Entry (keep (fL0 wK28 wK27 ||| wK24)) from by
  dsimp [fL0,wK28,wK27,wK24,id,save,keep]
  exact save _).val
def wL29 : Nat := (show Entry (keep (fL0 wK29 wK28 ||| wK25)) from by
  dsimp [fL0,wK29,wK28,wK25,id,save,keep]
  exact save _).val
def wL30 : Nat := (show Entry (keep (fL0 wK30 wK29 ||| wK26)) from by
  dsimp [fL0,wK30,wK29,wK26,id,save,keep]
  exact save _).val
def wL31 : Nat := (show Entry (keep (fL0 wK31 wK30 ||| wK27)) from by
  dsimp [fL0,wK31,wK30,wK27,id,save,keep]
  exact save _).val
def wL32 : Nat := (show Entry (keep (fL0 wK32 wK31 ||| wK28 ||| wK0)) from by
  dsimp [fL0,wK32,wK31,wK28,wK0,id,save,keep]
  exact save _).val
def wL33 : Nat := (show Entry (keep (fL0 wK33 wK32 ||| wK29 ||| wK1)) from by
  dsimp [fL0,wK33,wK32,wK29,wK1,id,save,keep]
  exact save _).val
def wL34 : Nat := (show Entry (keep (fL0 wK34 wK33 ||| wK30 ||| wK2)) from by
  dsimp [fL0,wK34,wK33,wK30,wK2,id,save,keep]
  exact save _).val
def wL35 : Nat := (show Entry (keep (fL0 wK35 wK34 ||| wK31 ||| wK3)) from by
  dsimp [fL0,wK35,wK34,wK31,wK3,id,save,keep]
  exact save _).val
def wL36 : Nat := (show Entry (keep (fL0 wK36 wK35 ||| wK32 ||| wK4)) from by
  dsimp [fL0,wK36,wK35,wK32,wK4,id,save,keep]
  exact save _).val
def wL37 : Nat := (show Entry (keep (fL0 wK37 wK36 ||| wK33 ||| wK5)) from by
  dsimp [fL0,wK37,wK36,wK33,wK5,id,save,keep]
  exact save _).val
def wL38 : Nat := (show Entry (keep (fL0 wK38 wK37 ||| wK34 ||| wK6)) from by
  dsimp [fL0,wK38,wK37,wK34,wK6,id,save,keep]
  exact save _).val
def wL39 : Nat := (show Entry (keep (fL0 wK39 wK38 ||| wK35 ||| wK7)) from by
  dsimp [fL0,wK39,wK38,wK35,wK7,id,save,keep]
  exact save _).val
def wL40 : Nat := (show Entry (keep (fL0 wK40 wK39 ||| wK36 ||| wK8)) from by
  dsimp [fL0,wK40,wK39,wK36,wK8,id,save,keep]
  exact save _).val
def wL41 : Nat := (show Entry (keep (fL0 wK41 wK40 ||| wK37 ||| wK9)) from by
  dsimp [fL0,wK41,wK40,wK37,wK9,id,save,keep]
  exact save _).val
def wL42 : Nat := (show Entry (keep (fL0 wK42 wK41 ||| wK38 ||| wK10)) from by
  dsimp [fL0,wK42,wK41,wK38,wK10,id,save,keep]
  exact save _).val
def wL43 : Nat := (show Entry (keep (fL0 wK43 wK42 ||| wK39 ||| wK11)) from by
  dsimp [fL0,wK43,wK42,wK39,wK11,id,save,keep]
  exact save _).val
def wL44 : Nat := (show Entry (keep (fL0 wK44 wK43 ||| wK40 ||| wK12)) from by
  dsimp [fL0,wK44,wK43,wK40,wK12,id,save,keep]
  exact save _).val
def wL45 : Nat := (show Entry (keep (fL0 wK45 wK44 ||| wK41 ||| wK13)) from by
  dsimp [fL0,wK45,wK44,wK41,wK13,id,save,keep]
  exact save _).val
def wL46 : Nat := (show Entry (keep (fL0 wK46 wK45 ||| wK42 ||| wK14)) from by
  dsimp [fL0,wK46,wK45,wK42,wK14,id,save,keep]
  exact save _).val
def wL47 : Nat := (show Entry (keep (fL0 wK47 wK46 ||| wK43 ||| wK15)) from by
  dsimp [fL0,wK47,wK46,wK43,wK15,id,save,keep]
  exact save _).val
def wL48 : Nat := (show Entry (keep (fL0 wK48 wK47 ||| wK44 ||| wK16)) from by
  dsimp [fL0,wK48,wK47,wK44,wK16,id,save,keep]
  exact save _).val
def wL49 : Nat := (show Entry (keep (fL0 wK49 wK48 ||| wK45 ||| wK17)) from by
  dsimp [fL0,wK49,wK48,wK45,wK17,id,save,keep]
  exact save _).val
def wL50 : Nat := (show Entry (keep (fL0 wK50 wK49 ||| wK46 ||| wK18)) from by
  dsimp [fL0,wK50,wK49,wK46,wK18,id,save,keep]
  exact save _).val
def wL51 : Nat := (show Entry (keep (fL0 wK51 wK50 ||| wK47 ||| wK19)) from by
  dsimp [fL0,wK51,wK50,wK47,wK19,id,save,keep]
  exact save _).val
def wL52 : Nat := (show Entry (keep (fL0 wK52 wK51 ||| wK48 ||| wK20)) from by
  dsimp [fL0,wK52,wK51,wK48,wK20,id,save,keep]
  exact save _).val
def wL53 : Nat := (show Entry (keep (fL0 wK53 wK52 ||| wK49 ||| wK21)) from by
  dsimp [fL0,wK53,wK52,wK49,wK21,id,save,keep]
  exact save _).val
def wL54 : Nat := (show Entry (keep (fL0 wK54 wK53 ||| wK50 ||| wK22)) from by
  dsimp [fL0,wK54,wK53,wK50,wK22,id,save,keep]
  exact save _).val
def wL55 : Nat := (show Entry (keep (fL0 wK55 wK54 ||| wK51 ||| wK23)) from by
  dsimp [fL0,wK55,wK54,wK51,wK23,id,save,keep]
  exact save _).val
def wL56 : Nat := (show Entry (keep (fL0 wK56 wK55 ||| wK52 ||| wK24)) from by
  dsimp [fL0,wK56,wK55,wK52,wK24,id,save,keep]
  exact save _).val
def wL57 : Nat := (show Entry (keep (fL0 wK57 wK56 ||| wK53 ||| wK25)) from by
  dsimp [fL0,wK57,wK56,wK53,wK25,id,save,keep]
  exact save _).val
def wL58 : Nat := (show Entry (keep (fL0 wK58 wK57 ||| wK54 ||| wK26)) from by
  dsimp [fL0,wK58,wK57,wK54,wK26,id,save,keep]
  exact save _).val
def wL59 : Nat := (show Entry (keep (fL0 wK59 wK58 ||| wK55 ||| wK27)) from by
  dsimp [fL0,wK59,wK58,wK55,wK27,id,save,keep]
  exact save _).val
def wL60 : Nat := (show Entry (keep (fL0 wK60 wK59 ||| wK56 ||| wK28)) from by
  dsimp [fL0,wK60,wK59,wK56,wK28,id,save,keep]
  exact save _).val
def wL61 : Nat := (show Entry (keep (fL0 wK61 wK60 ||| wK57 ||| wK29)) from by
  dsimp [fL0,wK61,wK60,wK57,wK29,id,save,keep]
  exact save _).val
def wL62 : Nat := (show Entry (keep (fL0 wK62 wK61 ||| wK58 ||| wK30)) from by
  dsimp [fL0,wK62,wK61,wK58,wK30,id,save,keep]
  exact save _).val
def wL63 : Nat := (show Entry (keep (fL0 wK63 wK62 ||| wK59 ||| wK31)) from by
  dsimp [fL0,wK63,wK62,wK59,wK31,id,save,keep]
  exact save _).val
def wL64 : Nat := (show Entry (keep (fL0 wK64 wK63 ||| wK60 ||| wK32)) from by
  dsimp [fL0,wK64,wK63,wK60,wK32,id,save,keep]
  exact save _).val
def wL65 : Nat := (show Entry (keep (fL0 wK65 wK64 ||| wK61 ||| wK33)) from by
  dsimp [fL0,wK65,wK64,wK61,wK33,id,save,keep]
  exact save _).val
def wL66 : Nat := (show Entry (keep (fL0 wK66 wK65 ||| wK62 ||| wK34)) from by
  dsimp [fL0,wK66,wK65,wK62,wK34,id,save,keep]
  exact save _).val
def wL67 : Nat := (show Entry (keep (fL0 wK67 wK66 ||| wK63 ||| wK35)) from by
  dsimp [fL0,wK67,wK66,wK63,wK35,id,save,keep]
  exact save _).val
def wL68 : Nat := (show Entry (keep (fL0 wK68 wK67 ||| wK64 ||| wK36)) from by
  dsimp [fL0,wK68,wK67,wK64,wK36,id,save,keep]
  exact save _).val
def wL69 : Nat := (show Entry (keep (fL0 wK69 wK68 ||| wK65 ||| wK37)) from by
  dsimp [fL0,wK69,wK68,wK65,wK37,id,save,keep]
  exact save _).val
def wL70 : Nat := (show Entry (keep (fL0 wK70 wK69 ||| wK66 ||| wK38)) from by
  dsimp [fL0,wK70,wK69,wK66,wK38,id,save,keep]
  exact save _).val
def wL71 : Nat := (show Entry (keep (fL0 wK71 wK70 ||| wK67 ||| wK39)) from by
  dsimp [fL0,wK71,wK70,wK67,wK39,id,save,keep]
  exact save _).val
def wL72 : Nat := (show Entry (keep (fL0 wK72 wK71 ||| wK68 ||| wK40)) from by
  dsimp [fL0,wK72,wK71,wK68,wK40,id,save,keep]
  exact save _).val
def wL73 : Nat := (show Entry (keep (fL0 wK73 wK72 ||| wK69 ||| wK41)) from by
  dsimp [fL0,wK73,wK72,wK69,wK41,id,save,keep]
  exact save _).val
def wL74 : Nat := (show Entry (keep (fL0 wK74 wK73 ||| wK70 ||| wK42)) from by
  dsimp [fL0,wK74,wK73,wK70,wK42,id,save,keep]
  exact save _).val
def wL75 : Nat := (show Entry (keep (fL0 wK75 wK74 ||| wK71 ||| wK43)) from by
  dsimp [fL0,wK75,wK74,wK71,wK43,id,save,keep]
  exact save _).val
def wL76 : Nat := (show Entry (keep (fL0 wK76 wK75 ||| wK72 ||| wK44)) from by
  dsimp [fL0,wK76,wK75,wK72,wK44,id,save,keep]
  exact save _).val
def wL77 : Nat := (show Entry (keep (fL0 wK77 wK76 ||| wK73 ||| wK45)) from by
  dsimp [fL0,wK77,wK76,wK73,wK45,id,save,keep]
  exact save _).val
def wL78 : Nat := (show Entry (keep (fL0 wK78 wK77 ||| wK74 ||| wK46)) from by
  dsimp [fL0,wK78,wK77,wK74,wK46,id,save,keep]
  exact save _).val
def wL79 : Nat := (show Entry (keep (fL0 wK79 wK78 ||| wK75 ||| wK47)) from by
  dsimp [fL0,wK79,wK78,wK75,wK47,id,save,keep]
  exact save _).val
def wL80 : Nat := (show Entry (keep (fL0 wK80 wK79 ||| wK76 ||| wK48)) from by
  dsimp [fL0,wK80,wK79,wK76,wK48,id,save,keep]
  exact save _).val
def wL81 : Nat := (show Entry (keep (fL0 wK81 wK80 ||| wK77 ||| wK49)) from by
  dsimp [fL0,wK81,wK80,wK77,wK49,id,save,keep]
  exact save _).val
def wL82 : Nat := (show Entry (keep (fL0 wK82 wK81 ||| wK78 ||| wK50)) from by
  dsimp [fL0,wK82,wK81,wK78,wK50,id,save,keep]
  exact save _).val
def wL83 : Nat := (show Entry (keep (fL0 wK83 wK82 ||| wK79 ||| wK51)) from by
  dsimp [fL0,wK83,wK82,wK79,wK51,id,save,keep]
  exact save _).val
def wL84 : Nat := (show Entry (keep (fL0 wK84 wK83 ||| wK80 ||| wK52)) from by
  dsimp [fL0,wK84,wK83,wK80,wK52,id,save,keep]
  exact save _).val
def wL85 : Nat := (show Entry (keep (fL0 wK85 wK84 ||| wK81 ||| wK53)) from by
  dsimp [fL0,wK85,wK84,wK81,wK53,id,save,keep]
  exact save _).val
def wL86 : Nat := (show Entry (keep (fL0 wK86 wK85 ||| wK82 ||| wK54)) from by
  dsimp [fL0,wK86,wK85,wK82,wK54,id,save,keep]
  exact save _).val
def wL87 : Nat := (show Entry (keep (fL0 wK87 wK86 ||| wK83 ||| wK55)) from by
  dsimp [fL0,wK87,wK86,wK83,wK55,id,save,keep]
  exact save _).val
def wL88 : Nat := (show Entry (keep (fL0 wK88 wK87 ||| wK84 ||| wK56)) from by
  dsimp [fL0,wK88,wK87,wK84,wK56,id,save,keep]
  exact save _).val
def wL89 : Nat := (show Entry (keep (fL0 wK89 wK88 ||| wK85 ||| wK57)) from by
  dsimp [fL0,wK89,wK88,wK85,wK57,id,save,keep]
  exact save _).val
def wL90 : Nat := (show Entry (keep (fL0 wK90 wK89 ||| wK86 ||| wK58)) from by
  dsimp [fL0,wK90,wK89,wK86,wK58,id,save,keep]
  exact save _).val
def wL91 : Nat := (show Entry (keep (fL0 wK91 wK90 ||| wK87 ||| wK59)) from by
  dsimp [fL0,wK91,wK90,wK87,wK59,id,save,keep]
  exact save _).val
def wL92 : Nat := (show Entry (keep (fL0 wK92 wK91 ||| wK88 ||| wK60)) from by
  dsimp [fL0,wK92,wK91,wK88,wK60,id,save,keep]
  exact save _).val
def wL93 : Nat := (show Entry (keep (fL0 wK93 wK92 ||| wK89 ||| wK61)) from by
  dsimp [fL0,wK93,wK92,wK89,wK61,id,save,keep]
  exact save _).val
def wL94 : Nat := (show Entry (keep (fL0 wK94 wK93 ||| wK90 ||| wK62)) from by
  dsimp [fL0,wK94,wK93,wK90,wK62,id,save,keep]
  exact save _).val
def wL95 : Nat := (show Entry (keep (fL0 wK95 wK94 ||| wK91 ||| wK63)) from by
  dsimp [fL0,wK95,wK94,wK91,wK63,id,save,keep]
  exact save _).val
def wL96 : Nat := (show Entry (keep (fL0 wK96 wK95 ||| wK92 ||| wK64)) from by
  dsimp [fL0,wK96,wK95,wK92,wK64,id,save,keep]
  exact save _).val
def wL97 : Nat := (show Entry (keep (fL0 wK97 wK96 ||| wK93 ||| wK65)) from by
  dsimp [fL0,wK97,wK96,wK93,wK65,id,save,keep]
  exact save _).val
def wL98 : Nat := (show Entry (keep (fL0 wK98 wK97 ||| wK94 ||| wK66)) from by
  dsimp [fL0,wK98,wK97,wK94,wK66,id,save,keep]
  exact save _).val
def wL99 : Nat := (show Entry (keep (fL0 wK99 wK98 ||| wK95 ||| wK67)) from by
  dsimp [fL0,wK99,wK98,wK95,wK67,id,save,keep]
  exact save _).val
def wL100 : Nat := (show Entry (keep (fL0 wK100 wK99 ||| wK96 ||| wK68)) from by
  dsimp [fL0,wK100,wK99,wK96,wK68,id,save,keep]
  exact save _).val
def wL101 : Nat := (show Entry (keep (fL0 wK101 wK100 ||| wK97 ||| wK69)) from by
  dsimp [fL0,wK101,wK100,wK97,wK69,id,save,keep]
  exact save _).val
def wL102 : Nat := (show Entry (keep (fL0 wK102 wK101 ||| wK98 ||| wK70)) from by
  dsimp [fL0,wK102,wK101,wK98,wK70,id,save,keep]
  exact save _).val
def wL103 : Nat := (show Entry (keep (fL0 wK103 wK102 ||| wK99 ||| wK71)) from by
  dsimp [fL0,wK103,wK102,wK99,wK71,id,save,keep]
  exact save _).val
def wL104 : Nat := (show Entry (keep (fL0 wK104 wK103 ||| wK100 ||| wK72)) from by
  dsimp [fL0,wK104,wK103,wK100,wK72,id,save,keep]
  exact save _).val
def wL105 : Nat := (show Entry (keep (fL0 wK105 wK104 ||| wK101 ||| wK73)) from by
  dsimp [fL0,wK105,wK104,wK101,wK73,id,save,keep]
  exact save _).val
def wL106 : Nat := (show Entry (keep (fL0 wK106 wK105 ||| wK102 ||| wK74)) from by
  dsimp [fL0,wK106,wK105,wK102,wK74,id,save,keep]
  exact save _).val
def wL107 : Nat := (show Entry (keep (fL0 wK107 wK106 ||| wK103 ||| wK75)) from by
  dsimp [fL0,wK107,wK106,wK103,wK75,id,save,keep]
  exact save _).val
def wL108 : Nat := (show Entry (keep (fL0 wK108 wK107 ||| wK104 ||| wK76)) from by
  dsimp [fL0,wK108,wK107,wK104,wK76,id,save,keep]
  exact save _).val
def wL109 : Nat := (show Entry (keep (fL0 wK109 wK108 ||| wK105 ||| wK77)) from by
  dsimp [fL0,wK109,wK108,wK105,wK77,id,save,keep]
  exact save _).val
def wL110 : Nat := (show Entry (keep (fL0 wK110 wK109 ||| wK106 ||| wK78)) from by
  dsimp [fL0,wK110,wK109,wK106,wK78,id,save,keep]
  exact save _).val
def wL111 : Nat := (show Entry (keep (fL0 wK111 wK110 ||| wK107 ||| wK79)) from by
  dsimp [fL0,wK111,wK110,wK107,wK79,id,save,keep]
  exact save _).val
def wL112 : Nat := (show Entry (keep (fL0 wK112 wK111 ||| wK108 ||| wK80)) from by
  dsimp [fL0,wK112,wK111,wK108,wK80,id,save,keep]
  exact save _).val
def wL113 : Nat := (show Entry (keep (fL0 wK113 wK112 ||| wK109 ||| wK81)) from by
  dsimp [fL0,wK113,wK112,wK109,wK81,id,save,keep]
  exact save _).val
def wL114 : Nat := (show Entry (keep (fL0 wK114 wK113 ||| wK110 ||| wK82)) from by
  dsimp [fL0,wK114,wK113,wK110,wK82,id,save,keep]
  exact save _).val
def wL115 : Nat := (show Entry (keep (fL0 wK115 wK114 ||| wK111 ||| wK83)) from by
  dsimp [fL0,wK115,wK114,wK111,wK83,id,save,keep]
  exact save _).val
def wL116 : Nat := (show Entry (keep (fL0 wK116 wK115 ||| wK112 ||| wK84)) from by
  dsimp [fL0,wK116,wK115,wK112,wK84,id,save,keep]
  exact save _).val
def wL117 : Nat := (show Entry (keep (fL0 wK117 wK116 ||| wK113 ||| wK85)) from by
  dsimp [fL0,wK117,wK116,wK113,wK85,id,save,keep]
  exact save _).val
def wL118 : Nat := (show Entry (keep (fL0 wK118 wK117 ||| wK114 ||| wK86)) from by
  dsimp [fL0,wK118,wK117,wK114,wK86,id,save,keep]
  exact save _).val
def wL119 : Nat := (show Entry (keep (fL0 wK119 wK118 ||| wK115 ||| wK87)) from by
  dsimp [fL0,wK119,wK118,wK115,wK87,id,save,keep]
  exact save _).val
def wL120 : Nat := (show Entry (keep (fL0 wK120 wK119 ||| wK116 ||| wK88)) from by
  dsimp [fL0,wK120,wK119,wK116,wK88,id,save,keep]
  exact save _).val
def wL121 : Nat := (show Entry (keep (fL0 wK121 wK120 ||| wK117 ||| wK89)) from by
  dsimp [fL0,wK121,wK120,wK117,wK89,id,save,keep]
  exact save _).val
def wL122 : Nat := (show Entry (keep (fL0 wK122 wK121 ||| wK118 ||| wK90)) from by
  dsimp [fL0,wK122,wK121,wK118,wK90,id,save,keep]
  exact save _).val
def wL123 : Nat := (show Entry (keep (fL0 wK123 wK122 ||| wK119 ||| wK91)) from by
  dsimp [fL0,wK123,wK122,wK119,wK91,id,save,keep]
  exact save _).val
def wL124 : Nat := (show Entry (keep (fL0 wK124 wK123 ||| wK120 ||| wK92)) from by
  dsimp [fL0,wK124,wK123,wK120,wK92,id,save,keep]
  exact save _).val
def wL125 : Nat := (show Entry (keep (fL0 wK125 wK124 ||| wK121 ||| wK93)) from by
  dsimp [fL0,wK125,wK124,wK121,wK93,id,save,keep]
  exact save _).val
def wL126 : Nat := (show Entry (keep (fL0 wK126 wK125 ||| wK122 ||| wK94)) from by
  dsimp [fL0,wK126,wK125,wK122,wK94,id,save,keep]
  exact save _).val
def wL127 : Nat := (show Entry (keep (fL0 wK127 wK126 ||| wK123 ||| wK95)) from by
  dsimp [fL0,wK127,wK126,wK123,wK95,id,save,keep]
  exact save _).val
def rL : List Nat := [wL0,wL1,wL2,wL3,wL4,wL5,wL6,wL7,wL8,wL9,wL10,wL11,wL12,wL13,wL14,wL15,wL16,wL17,wL18,wL19,wL20,wL21,wL22,wL23,wL24,wL25,wL26,wL27,wL28,wL29,wL30,wL31,wL32,wL33,wL34,wL35,wL36,wL37,wL38,wL39,wL40,wL41,wL42,wL43,wL44,wL45,wL46,wL47,wL48,wL49,wL50,wL51,wL52,wL53,wL54,wL55,wL56,wL57,wL58,wL59,wL60,wL61,wL62,wL63,wL64,wL65,wL66,wL67,wL68,wL69,wL70,wL71,wL72,wL73,wL74,wL75,wL76,wL77,wL78,wL79,wL80,wL81,wL82,wL83,wL84,wL85,wL86,wL87,wL88,wL89,wL90,wL91,wL92,wL93,wL94,wL95,wL96,wL97,wL98,wL99,wL100,wL101,wL102,wL103,wL104,wL105,wL106,wL107,wL108,wL109,wL110,wL111,wL112,wL113,wL114,wL115,wL116,wL117,wL118,wL119,wL120,wL121,wL122,wL123,wL124,wL125,wL126,wL127]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tL : Segment 33554432 rK m3 rL 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hL : Holds 33554432 128 [m3,m4,m13,m17,m11,m5,m7,m6,m10,m9,m12,m8] rL := stage _ _ (by decide) _ _ _ _ hK tL
#print axioms hL
def fM0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 4) ||| (a <<< 16) ||| (a <<< 64) ||| (a <<< 256) ||| (a <<< 1024) ||| (a <<< 4096) ||| (a <<< 16384) ||| (a <<< 65536) ||| (a <<< 262144) ||| (a <<< 1048576) ||| (a <<< 4194304) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554428) ||| (b >>> 33554416) ||| (b >>> 33554368) ||| (b >>> 33554176) ||| (b >>> 33553408) ||| (b >>> 33550336) ||| (b >>> 33538048) ||| (b >>> 33488896) ||| (b >>> 33292288) ||| (b >>> 32505856) ||| (b >>> 29360128) ||| (b >>> 16777216)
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
def wM8 : Nat := (show Entry (keep (fM0 wL8 wL7 ||| wL6 ||| wL0)) from by
  dsimp [fM0,wL8,wL7,wL6,wL0,id,save,keep]
  exact save _).val
def wM9 : Nat := (show Entry (keep (fM0 wL9 wL8 ||| wL7 ||| wL1)) from by
  dsimp [fM0,wL9,wL8,wL7,wL1,id,save,keep]
  exact save _).val
def wM10 : Nat := (show Entry (keep (fM0 wL10 wL9 ||| wL8 ||| wL2)) from by
  dsimp [fM0,wL10,wL9,wL8,wL2,id,save,keep]
  exact save _).val
def wM11 : Nat := (show Entry (keep (fM0 wL11 wL10 ||| wL9 ||| wL3)) from by
  dsimp [fM0,wL11,wL10,wL9,wL3,id,save,keep]
  exact save _).val
def wM12 : Nat := (show Entry (keep (fM0 wL12 wL11 ||| wL10 ||| wL4)) from by
  dsimp [fM0,wL12,wL11,wL10,wL4,id,save,keep]
  exact save _).val
def wM13 : Nat := (show Entry (keep (fM0 wL13 wL12 ||| wL11 ||| wL5)) from by
  dsimp [fM0,wL13,wL12,wL11,wL5,id,save,keep]
  exact save _).val
def wM14 : Nat := (show Entry (keep (fM0 wL14 wL13 ||| wL12 ||| wL6)) from by
  dsimp [fM0,wL14,wL13,wL12,wL6,id,save,keep]
  exact save _).val
def wM15 : Nat := (show Entry (keep (fM0 wL15 wL14 ||| wL13 ||| wL7)) from by
  dsimp [fM0,wL15,wL14,wL13,wL7,id,save,keep]
  exact save _).val
def wM16 : Nat := (show Entry (keep (fM0 wL16 wL15 ||| wL14 ||| wL8)) from by
  dsimp [fM0,wL16,wL15,wL14,wL8,id,save,keep]
  exact save _).val
def wM17 : Nat := (show Entry (keep (fM0 wL17 wL16 ||| wL15 ||| wL9)) from by
  dsimp [fM0,wL17,wL16,wL15,wL9,id,save,keep]
  exact save _).val
def wM18 : Nat := (show Entry (keep (fM0 wL18 wL17 ||| wL16 ||| wL10)) from by
  dsimp [fM0,wL18,wL17,wL16,wL10,id,save,keep]
  exact save _).val
def wM19 : Nat := (show Entry (keep (fM0 wL19 wL18 ||| wL17 ||| wL11)) from by
  dsimp [fM0,wL19,wL18,wL17,wL11,id,save,keep]
  exact save _).val
def wM20 : Nat := (show Entry (keep (fM0 wL20 wL19 ||| wL18 ||| wL12)) from by
  dsimp [fM0,wL20,wL19,wL18,wL12,id,save,keep]
  exact save _).val
def wM21 : Nat := (show Entry (keep (fM0 wL21 wL20 ||| wL19 ||| wL13)) from by
  dsimp [fM0,wL21,wL20,wL19,wL13,id,save,keep]
  exact save _).val
def wM22 : Nat := (show Entry (keep (fM0 wL22 wL21 ||| wL20 ||| wL14)) from by
  dsimp [fM0,wL22,wL21,wL20,wL14,id,save,keep]
  exact save _).val
def wM23 : Nat := (show Entry (keep (fM0 wL23 wL22 ||| wL21 ||| wL15)) from by
  dsimp [fM0,wL23,wL22,wL21,wL15,id,save,keep]
  exact save _).val
def wM24 : Nat := (show Entry (keep (fM0 wL24 wL23 ||| wL22 ||| wL16)) from by
  dsimp [fM0,wL24,wL23,wL22,wL16,id,save,keep]
  exact save _).val
def wM25 : Nat := (show Entry (keep (fM0 wL25 wL24 ||| wL23 ||| wL17)) from by
  dsimp [fM0,wL25,wL24,wL23,wL17,id,save,keep]
  exact save _).val
def wM26 : Nat := (show Entry (keep (fM0 wL26 wL25 ||| wL24 ||| wL18)) from by
  dsimp [fM0,wL26,wL25,wL24,wL18,id,save,keep]
  exact save _).val
def wM27 : Nat := (show Entry (keep (fM0 wL27 wL26 ||| wL25 ||| wL19)) from by
  dsimp [fM0,wL27,wL26,wL25,wL19,id,save,keep]
  exact save _).val
def wM28 : Nat := (show Entry (keep (fM0 wL28 wL27 ||| wL26 ||| wL20)) from by
  dsimp [fM0,wL28,wL27,wL26,wL20,id,save,keep]
  exact save _).val
def wM29 : Nat := (show Entry (keep (fM0 wL29 wL28 ||| wL27 ||| wL21)) from by
  dsimp [fM0,wL29,wL28,wL27,wL21,id,save,keep]
  exact save _).val
def wM30 : Nat := (show Entry (keep (fM0 wL30 wL29 ||| wL28 ||| wL22)) from by
  dsimp [fM0,wL30,wL29,wL28,wL22,id,save,keep]
  exact save _).val
def wM31 : Nat := (show Entry (keep (fM0 wL31 wL30 ||| wL29 ||| wL23)) from by
  dsimp [fM0,wL31,wL30,wL29,wL23,id,save,keep]
  exact save _).val
def wM32 : Nat := (show Entry (keep (fM0 wL32 wL31 ||| wL30 ||| wL24 ||| wL0)) from by
  dsimp [fM0,wL32,wL31,wL30,wL24,wL0,id,save,keep]
  exact save _).val
def wM33 : Nat := (show Entry (keep (fM0 wL33 wL32 ||| wL31 ||| wL25 ||| wL1)) from by
  dsimp [fM0,wL33,wL32,wL31,wL25,wL1,id,save,keep]
  exact save _).val
def wM34 : Nat := (show Entry (keep (fM0 wL34 wL33 ||| wL32 ||| wL26 ||| wL2)) from by
  dsimp [fM0,wL34,wL33,wL32,wL26,wL2,id,save,keep]
  exact save _).val
def wM35 : Nat := (show Entry (keep (fM0 wL35 wL34 ||| wL33 ||| wL27 ||| wL3)) from by
  dsimp [fM0,wL35,wL34,wL33,wL27,wL3,id,save,keep]
  exact save _).val
def wM36 : Nat := (show Entry (keep (fM0 wL36 wL35 ||| wL34 ||| wL28 ||| wL4)) from by
  dsimp [fM0,wL36,wL35,wL34,wL28,wL4,id,save,keep]
  exact save _).val
def wM37 : Nat := (show Entry (keep (fM0 wL37 wL36 ||| wL35 ||| wL29 ||| wL5)) from by
  dsimp [fM0,wL37,wL36,wL35,wL29,wL5,id,save,keep]
  exact save _).val
def wM38 : Nat := (show Entry (keep (fM0 wL38 wL37 ||| wL36 ||| wL30 ||| wL6)) from by
  dsimp [fM0,wL38,wL37,wL36,wL30,wL6,id,save,keep]
  exact save _).val
def wM39 : Nat := (show Entry (keep (fM0 wL39 wL38 ||| wL37 ||| wL31 ||| wL7)) from by
  dsimp [fM0,wL39,wL38,wL37,wL31,wL7,id,save,keep]
  exact save _).val
def wM40 : Nat := (show Entry (keep (fM0 wL40 wL39 ||| wL38 ||| wL32 ||| wL8)) from by
  dsimp [fM0,wL40,wL39,wL38,wL32,wL8,id,save,keep]
  exact save _).val
def wM41 : Nat := (show Entry (keep (fM0 wL41 wL40 ||| wL39 ||| wL33 ||| wL9)) from by
  dsimp [fM0,wL41,wL40,wL39,wL33,wL9,id,save,keep]
  exact save _).val
def wM42 : Nat := (show Entry (keep (fM0 wL42 wL41 ||| wL40 ||| wL34 ||| wL10)) from by
  dsimp [fM0,wL42,wL41,wL40,wL34,wL10,id,save,keep]
  exact save _).val
def wM43 : Nat := (show Entry (keep (fM0 wL43 wL42 ||| wL41 ||| wL35 ||| wL11)) from by
  dsimp [fM0,wL43,wL42,wL41,wL35,wL11,id,save,keep]
  exact save _).val
def wM44 : Nat := (show Entry (keep (fM0 wL44 wL43 ||| wL42 ||| wL36 ||| wL12)) from by
  dsimp [fM0,wL44,wL43,wL42,wL36,wL12,id,save,keep]
  exact save _).val
def wM45 : Nat := (show Entry (keep (fM0 wL45 wL44 ||| wL43 ||| wL37 ||| wL13)) from by
  dsimp [fM0,wL45,wL44,wL43,wL37,wL13,id,save,keep]
  exact save _).val
def wM46 : Nat := (show Entry (keep (fM0 wL46 wL45 ||| wL44 ||| wL38 ||| wL14)) from by
  dsimp [fM0,wL46,wL45,wL44,wL38,wL14,id,save,keep]
  exact save _).val
def wM47 : Nat := (show Entry (keep (fM0 wL47 wL46 ||| wL45 ||| wL39 ||| wL15)) from by
  dsimp [fM0,wL47,wL46,wL45,wL39,wL15,id,save,keep]
  exact save _).val
def wM48 : Nat := (show Entry (keep (fM0 wL48 wL47 ||| wL46 ||| wL40 ||| wL16)) from by
  dsimp [fM0,wL48,wL47,wL46,wL40,wL16,id,save,keep]
  exact save _).val
def wM49 : Nat := (show Entry (keep (fM0 wL49 wL48 ||| wL47 ||| wL41 ||| wL17)) from by
  dsimp [fM0,wL49,wL48,wL47,wL41,wL17,id,save,keep]
  exact save _).val
def wM50 : Nat := (show Entry (keep (fM0 wL50 wL49 ||| wL48 ||| wL42 ||| wL18)) from by
  dsimp [fM0,wL50,wL49,wL48,wL42,wL18,id,save,keep]
  exact save _).val
def wM51 : Nat := (show Entry (keep (fM0 wL51 wL50 ||| wL49 ||| wL43 ||| wL19)) from by
  dsimp [fM0,wL51,wL50,wL49,wL43,wL19,id,save,keep]
  exact save _).val
def wM52 : Nat := (show Entry (keep (fM0 wL52 wL51 ||| wL50 ||| wL44 ||| wL20)) from by
  dsimp [fM0,wL52,wL51,wL50,wL44,wL20,id,save,keep]
  exact save _).val
def wM53 : Nat := (show Entry (keep (fM0 wL53 wL52 ||| wL51 ||| wL45 ||| wL21)) from by
  dsimp [fM0,wL53,wL52,wL51,wL45,wL21,id,save,keep]
  exact save _).val
def wM54 : Nat := (show Entry (keep (fM0 wL54 wL53 ||| wL52 ||| wL46 ||| wL22)) from by
  dsimp [fM0,wL54,wL53,wL52,wL46,wL22,id,save,keep]
  exact save _).val
def wM55 : Nat := (show Entry (keep (fM0 wL55 wL54 ||| wL53 ||| wL47 ||| wL23)) from by
  dsimp [fM0,wL55,wL54,wL53,wL47,wL23,id,save,keep]
  exact save _).val
def wM56 : Nat := (show Entry (keep (fM0 wL56 wL55 ||| wL54 ||| wL48 ||| wL24)) from by
  dsimp [fM0,wL56,wL55,wL54,wL48,wL24,id,save,keep]
  exact save _).val
def wM57 : Nat := (show Entry (keep (fM0 wL57 wL56 ||| wL55 ||| wL49 ||| wL25)) from by
  dsimp [fM0,wL57,wL56,wL55,wL49,wL25,id,save,keep]
  exact save _).val
def wM58 : Nat := (show Entry (keep (fM0 wL58 wL57 ||| wL56 ||| wL50 ||| wL26)) from by
  dsimp [fM0,wL58,wL57,wL56,wL50,wL26,id,save,keep]
  exact save _).val
def wM59 : Nat := (show Entry (keep (fM0 wL59 wL58 ||| wL57 ||| wL51 ||| wL27)) from by
  dsimp [fM0,wL59,wL58,wL57,wL51,wL27,id,save,keep]
  exact save _).val
def wM60 : Nat := (show Entry (keep (fM0 wL60 wL59 ||| wL58 ||| wL52 ||| wL28)) from by
  dsimp [fM0,wL60,wL59,wL58,wL52,wL28,id,save,keep]
  exact save _).val
def wM61 : Nat := (show Entry (keep (fM0 wL61 wL60 ||| wL59 ||| wL53 ||| wL29)) from by
  dsimp [fM0,wL61,wL60,wL59,wL53,wL29,id,save,keep]
  exact save _).val
def wM62 : Nat := (show Entry (keep (fM0 wL62 wL61 ||| wL60 ||| wL54 ||| wL30)) from by
  dsimp [fM0,wL62,wL61,wL60,wL54,wL30,id,save,keep]
  exact save _).val
def wM63 : Nat := (show Entry (keep (fM0 wL63 wL62 ||| wL61 ||| wL55 ||| wL31)) from by
  dsimp [fM0,wL63,wL62,wL61,wL55,wL31,id,save,keep]
  exact save _).val
def wM64 : Nat := (show Entry (keep (fM0 wL64 wL63 ||| wL62 ||| wL56 ||| wL32)) from by
  dsimp [fM0,wL64,wL63,wL62,wL56,wL32,id,save,keep]
  exact save _).val
def wM65 : Nat := (show Entry (keep (fM0 wL65 wL64 ||| wL63 ||| wL57 ||| wL33)) from by
  dsimp [fM0,wL65,wL64,wL63,wL57,wL33,id,save,keep]
  exact save _).val
def wM66 : Nat := (show Entry (keep (fM0 wL66 wL65 ||| wL64 ||| wL58 ||| wL34)) from by
  dsimp [fM0,wL66,wL65,wL64,wL58,wL34,id,save,keep]
  exact save _).val
def wM67 : Nat := (show Entry (keep (fM0 wL67 wL66 ||| wL65 ||| wL59 ||| wL35)) from by
  dsimp [fM0,wL67,wL66,wL65,wL59,wL35,id,save,keep]
  exact save _).val
def wM68 : Nat := (show Entry (keep (fM0 wL68 wL67 ||| wL66 ||| wL60 ||| wL36)) from by
  dsimp [fM0,wL68,wL67,wL66,wL60,wL36,id,save,keep]
  exact save _).val
def wM69 : Nat := (show Entry (keep (fM0 wL69 wL68 ||| wL67 ||| wL61 ||| wL37)) from by
  dsimp [fM0,wL69,wL68,wL67,wL61,wL37,id,save,keep]
  exact save _).val
def wM70 : Nat := (show Entry (keep (fM0 wL70 wL69 ||| wL68 ||| wL62 ||| wL38)) from by
  dsimp [fM0,wL70,wL69,wL68,wL62,wL38,id,save,keep]
  exact save _).val
def wM71 : Nat := (show Entry (keep (fM0 wL71 wL70 ||| wL69 ||| wL63 ||| wL39)) from by
  dsimp [fM0,wL71,wL70,wL69,wL63,wL39,id,save,keep]
  exact save _).val
def wM72 : Nat := (show Entry (keep (fM0 wL72 wL71 ||| wL70 ||| wL64 ||| wL40)) from by
  dsimp [fM0,wL72,wL71,wL70,wL64,wL40,id,save,keep]
  exact save _).val
def wM73 : Nat := (show Entry (keep (fM0 wL73 wL72 ||| wL71 ||| wL65 ||| wL41)) from by
  dsimp [fM0,wL73,wL72,wL71,wL65,wL41,id,save,keep]
  exact save _).val
def wM74 : Nat := (show Entry (keep (fM0 wL74 wL73 ||| wL72 ||| wL66 ||| wL42)) from by
  dsimp [fM0,wL74,wL73,wL72,wL66,wL42,id,save,keep]
  exact save _).val
def wM75 : Nat := (show Entry (keep (fM0 wL75 wL74 ||| wL73 ||| wL67 ||| wL43)) from by
  dsimp [fM0,wL75,wL74,wL73,wL67,wL43,id,save,keep]
  exact save _).val
def wM76 : Nat := (show Entry (keep (fM0 wL76 wL75 ||| wL74 ||| wL68 ||| wL44)) from by
  dsimp [fM0,wL76,wL75,wL74,wL68,wL44,id,save,keep]
  exact save _).val
def wM77 : Nat := (show Entry (keep (fM0 wL77 wL76 ||| wL75 ||| wL69 ||| wL45)) from by
  dsimp [fM0,wL77,wL76,wL75,wL69,wL45,id,save,keep]
  exact save _).val
def wM78 : Nat := (show Entry (keep (fM0 wL78 wL77 ||| wL76 ||| wL70 ||| wL46)) from by
  dsimp [fM0,wL78,wL77,wL76,wL70,wL46,id,save,keep]
  exact save _).val
def wM79 : Nat := (show Entry (keep (fM0 wL79 wL78 ||| wL77 ||| wL71 ||| wL47)) from by
  dsimp [fM0,wL79,wL78,wL77,wL71,wL47,id,save,keep]
  exact save _).val
def wM80 : Nat := (show Entry (keep (fM0 wL80 wL79 ||| wL78 ||| wL72 ||| wL48)) from by
  dsimp [fM0,wL80,wL79,wL78,wL72,wL48,id,save,keep]
  exact save _).val
def wM81 : Nat := (show Entry (keep (fM0 wL81 wL80 ||| wL79 ||| wL73 ||| wL49)) from by
  dsimp [fM0,wL81,wL80,wL79,wL73,wL49,id,save,keep]
  exact save _).val
def wM82 : Nat := (show Entry (keep (fM0 wL82 wL81 ||| wL80 ||| wL74 ||| wL50)) from by
  dsimp [fM0,wL82,wL81,wL80,wL74,wL50,id,save,keep]
  exact save _).val
def wM83 : Nat := (show Entry (keep (fM0 wL83 wL82 ||| wL81 ||| wL75 ||| wL51)) from by
  dsimp [fM0,wL83,wL82,wL81,wL75,wL51,id,save,keep]
  exact save _).val
def wM84 : Nat := (show Entry (keep (fM0 wL84 wL83 ||| wL82 ||| wL76 ||| wL52)) from by
  dsimp [fM0,wL84,wL83,wL82,wL76,wL52,id,save,keep]
  exact save _).val
def wM85 : Nat := (show Entry (keep (fM0 wL85 wL84 ||| wL83 ||| wL77 ||| wL53)) from by
  dsimp [fM0,wL85,wL84,wL83,wL77,wL53,id,save,keep]
  exact save _).val
def wM86 : Nat := (show Entry (keep (fM0 wL86 wL85 ||| wL84 ||| wL78 ||| wL54)) from by
  dsimp [fM0,wL86,wL85,wL84,wL78,wL54,id,save,keep]
  exact save _).val
def wM87 : Nat := (show Entry (keep (fM0 wL87 wL86 ||| wL85 ||| wL79 ||| wL55)) from by
  dsimp [fM0,wL87,wL86,wL85,wL79,wL55,id,save,keep]
  exact save _).val
def wM88 : Nat := (show Entry (keep (fM0 wL88 wL87 ||| wL86 ||| wL80 ||| wL56)) from by
  dsimp [fM0,wL88,wL87,wL86,wL80,wL56,id,save,keep]
  exact save _).val
def wM89 : Nat := (show Entry (keep (fM0 wL89 wL88 ||| wL87 ||| wL81 ||| wL57)) from by
  dsimp [fM0,wL89,wL88,wL87,wL81,wL57,id,save,keep]
  exact save _).val
def wM90 : Nat := (show Entry (keep (fM0 wL90 wL89 ||| wL88 ||| wL82 ||| wL58)) from by
  dsimp [fM0,wL90,wL89,wL88,wL82,wL58,id,save,keep]
  exact save _).val
def wM91 : Nat := (show Entry (keep (fM0 wL91 wL90 ||| wL89 ||| wL83 ||| wL59)) from by
  dsimp [fM0,wL91,wL90,wL89,wL83,wL59,id,save,keep]
  exact save _).val
def wM92 : Nat := (show Entry (keep (fM0 wL92 wL91 ||| wL90 ||| wL84 ||| wL60)) from by
  dsimp [fM0,wL92,wL91,wL90,wL84,wL60,id,save,keep]
  exact save _).val
def wM93 : Nat := (show Entry (keep (fM0 wL93 wL92 ||| wL91 ||| wL85 ||| wL61)) from by
  dsimp [fM0,wL93,wL92,wL91,wL85,wL61,id,save,keep]
  exact save _).val
def wM94 : Nat := (show Entry (keep (fM0 wL94 wL93 ||| wL92 ||| wL86 ||| wL62)) from by
  dsimp [fM0,wL94,wL93,wL92,wL86,wL62,id,save,keep]
  exact save _).val
def wM95 : Nat := (show Entry (keep (fM0 wL95 wL94 ||| wL93 ||| wL87 ||| wL63)) from by
  dsimp [fM0,wL95,wL94,wL93,wL87,wL63,id,save,keep]
  exact save _).val
def wM96 : Nat := (show Entry (keep (fM0 wL96 wL95 ||| wL94 ||| wL88 ||| wL64)) from by
  dsimp [fM0,wL96,wL95,wL94,wL88,wL64,id,save,keep]
  exact save _).val
def wM97 : Nat := (show Entry (keep (fM0 wL97 wL96 ||| wL95 ||| wL89 ||| wL65)) from by
  dsimp [fM0,wL97,wL96,wL95,wL89,wL65,id,save,keep]
  exact save _).val
def wM98 : Nat := (show Entry (keep (fM0 wL98 wL97 ||| wL96 ||| wL90 ||| wL66)) from by
  dsimp [fM0,wL98,wL97,wL96,wL90,wL66,id,save,keep]
  exact save _).val
def wM99 : Nat := (show Entry (keep (fM0 wL99 wL98 ||| wL97 ||| wL91 ||| wL67)) from by
  dsimp [fM0,wL99,wL98,wL97,wL91,wL67,id,save,keep]
  exact save _).val
def wM100 : Nat := (show Entry (keep (fM0 wL100 wL99 ||| wL98 ||| wL92 ||| wL68)) from by
  dsimp [fM0,wL100,wL99,wL98,wL92,wL68,id,save,keep]
  exact save _).val
def wM101 : Nat := (show Entry (keep (fM0 wL101 wL100 ||| wL99 ||| wL93 ||| wL69)) from by
  dsimp [fM0,wL101,wL100,wL99,wL93,wL69,id,save,keep]
  exact save _).val
def wM102 : Nat := (show Entry (keep (fM0 wL102 wL101 ||| wL100 ||| wL94 ||| wL70)) from by
  dsimp [fM0,wL102,wL101,wL100,wL94,wL70,id,save,keep]
  exact save _).val
def wM103 : Nat := (show Entry (keep (fM0 wL103 wL102 ||| wL101 ||| wL95 ||| wL71)) from by
  dsimp [fM0,wL103,wL102,wL101,wL95,wL71,id,save,keep]
  exact save _).val
def wM104 : Nat := (show Entry (keep (fM0 wL104 wL103 ||| wL102 ||| wL96 ||| wL72)) from by
  dsimp [fM0,wL104,wL103,wL102,wL96,wL72,id,save,keep]
  exact save _).val
def wM105 : Nat := (show Entry (keep (fM0 wL105 wL104 ||| wL103 ||| wL97 ||| wL73)) from by
  dsimp [fM0,wL105,wL104,wL103,wL97,wL73,id,save,keep]
  exact save _).val
def wM106 : Nat := (show Entry (keep (fM0 wL106 wL105 ||| wL104 ||| wL98 ||| wL74)) from by
  dsimp [fM0,wL106,wL105,wL104,wL98,wL74,id,save,keep]
  exact save _).val
def wM107 : Nat := (show Entry (keep (fM0 wL107 wL106 ||| wL105 ||| wL99 ||| wL75)) from by
  dsimp [fM0,wL107,wL106,wL105,wL99,wL75,id,save,keep]
  exact save _).val
def wM108 : Nat := (show Entry (keep (fM0 wL108 wL107 ||| wL106 ||| wL100 ||| wL76)) from by
  dsimp [fM0,wL108,wL107,wL106,wL100,wL76,id,save,keep]
  exact save _).val
def wM109 : Nat := (show Entry (keep (fM0 wL109 wL108 ||| wL107 ||| wL101 ||| wL77)) from by
  dsimp [fM0,wL109,wL108,wL107,wL101,wL77,id,save,keep]
  exact save _).val
def wM110 : Nat := (show Entry (keep (fM0 wL110 wL109 ||| wL108 ||| wL102 ||| wL78)) from by
  dsimp [fM0,wL110,wL109,wL108,wL102,wL78,id,save,keep]
  exact save _).val
def wM111 : Nat := (show Entry (keep (fM0 wL111 wL110 ||| wL109 ||| wL103 ||| wL79)) from by
  dsimp [fM0,wL111,wL110,wL109,wL103,wL79,id,save,keep]
  exact save _).val
def wM112 : Nat := (show Entry (keep (fM0 wL112 wL111 ||| wL110 ||| wL104 ||| wL80)) from by
  dsimp [fM0,wL112,wL111,wL110,wL104,wL80,id,save,keep]
  exact save _).val
def wM113 : Nat := (show Entry (keep (fM0 wL113 wL112 ||| wL111 ||| wL105 ||| wL81)) from by
  dsimp [fM0,wL113,wL112,wL111,wL105,wL81,id,save,keep]
  exact save _).val
def wM114 : Nat := (show Entry (keep (fM0 wL114 wL113 ||| wL112 ||| wL106 ||| wL82)) from by
  dsimp [fM0,wL114,wL113,wL112,wL106,wL82,id,save,keep]
  exact save _).val
def wM115 : Nat := (show Entry (keep (fM0 wL115 wL114 ||| wL113 ||| wL107 ||| wL83)) from by
  dsimp [fM0,wL115,wL114,wL113,wL107,wL83,id,save,keep]
  exact save _).val
def wM116 : Nat := (show Entry (keep (fM0 wL116 wL115 ||| wL114 ||| wL108 ||| wL84)) from by
  dsimp [fM0,wL116,wL115,wL114,wL108,wL84,id,save,keep]
  exact save _).val
def wM117 : Nat := (show Entry (keep (fM0 wL117 wL116 ||| wL115 ||| wL109 ||| wL85)) from by
  dsimp [fM0,wL117,wL116,wL115,wL109,wL85,id,save,keep]
  exact save _).val
def wM118 : Nat := (show Entry (keep (fM0 wL118 wL117 ||| wL116 ||| wL110 ||| wL86)) from by
  dsimp [fM0,wL118,wL117,wL116,wL110,wL86,id,save,keep]
  exact save _).val
def wM119 : Nat := (show Entry (keep (fM0 wL119 wL118 ||| wL117 ||| wL111 ||| wL87)) from by
  dsimp [fM0,wL119,wL118,wL117,wL111,wL87,id,save,keep]
  exact save _).val
def wM120 : Nat := (show Entry (keep (fM0 wL120 wL119 ||| wL118 ||| wL112 ||| wL88)) from by
  dsimp [fM0,wL120,wL119,wL118,wL112,wL88,id,save,keep]
  exact save _).val
def wM121 : Nat := (show Entry (keep (fM0 wL121 wL120 ||| wL119 ||| wL113 ||| wL89)) from by
  dsimp [fM0,wL121,wL120,wL119,wL113,wL89,id,save,keep]
  exact save _).val
def wM122 : Nat := (show Entry (keep (fM0 wL122 wL121 ||| wL120 ||| wL114 ||| wL90)) from by
  dsimp [fM0,wL122,wL121,wL120,wL114,wL90,id,save,keep]
  exact save _).val
def wM123 : Nat := (show Entry (keep (fM0 wL123 wL122 ||| wL121 ||| wL115 ||| wL91)) from by
  dsimp [fM0,wL123,wL122,wL121,wL115,wL91,id,save,keep]
  exact save _).val
def wM124 : Nat := (show Entry (keep (fM0 wL124 wL123 ||| wL122 ||| wL116 ||| wL92)) from by
  dsimp [fM0,wL124,wL123,wL122,wL116,wL92,id,save,keep]
  exact save _).val
def wM125 : Nat := (show Entry (keep (fM0 wL125 wL124 ||| wL123 ||| wL117 ||| wL93)) from by
  dsimp [fM0,wL125,wL124,wL123,wL117,wL93,id,save,keep]
  exact save _).val
def wM126 : Nat := (show Entry (keep (fM0 wL126 wL125 ||| wL124 ||| wL118 ||| wL94)) from by
  dsimp [fM0,wL126,wL125,wL124,wL118,wL94,id,save,keep]
  exact save _).val
def wM127 : Nat := (show Entry (keep (fM0 wL127 wL126 ||| wL125 ||| wL119 ||| wL95)) from by
  dsimp [fM0,wL127,wL126,wL125,wL119,wL95,id,save,keep]
  exact save _).val
def rM : List Nat := [wM0,wM1,wM2,wM3,wM4,wM5,wM6,wM7,wM8,wM9,wM10,wM11,wM12,wM13,wM14,wM15,wM16,wM17,wM18,wM19,wM20,wM21,wM22,wM23,wM24,wM25,wM26,wM27,wM28,wM29,wM30,wM31,wM32,wM33,wM34,wM35,wM36,wM37,wM38,wM39,wM40,wM41,wM42,wM43,wM44,wM45,wM46,wM47,wM48,wM49,wM50,wM51,wM52,wM53,wM54,wM55,wM56,wM57,wM58,wM59,wM60,wM61,wM62,wM63,wM64,wM65,wM66,wM67,wM68,wM69,wM70,wM71,wM72,wM73,wM74,wM75,wM76,wM77,wM78,wM79,wM80,wM81,wM82,wM83,wM84,wM85,wM86,wM87,wM88,wM89,wM90,wM91,wM92,wM93,wM94,wM95,wM96,wM97,wM98,wM99,wM100,wM101,wM102,wM103,wM104,wM105,wM106,wM107,wM108,wM109,wM110,wM111,wM112,wM113,wM114,wM115,wM116,wM117,wM118,wM119,wM120,wM121,wM122,wM123,wM124,wM125,wM126,wM127]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tM : Segment 33554432 rL m2 rM 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hM : Holds 33554432 128 [m2,m3,m4,m13,m17,m11,m5,m7,m6,m10,m9,m12,m8] rM := stage _ _ (by decide) _ _ _ _ hL tM
#print axioms hM
def fN0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 4) ||| (a <<< 8) ||| (a <<< 16) ||| (a <<< 32) ||| (a <<< 64) ||| (a <<< 128) ||| (a <<< 256) ||| (a <<< 512) ||| (a <<< 1024) ||| (a <<< 2048) ||| (a <<< 4096) ||| (a <<< 8192) ||| (a <<< 16384) ||| (a <<< 32768) ||| (a <<< 65536) ||| (a <<< 131072) ||| (a <<< 262144) ||| (a <<< 524288) ||| (a <<< 1048576) ||| (a <<< 2097152) ||| (a <<< 4194304) ||| (a <<< 8388608) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554430) ||| (b >>> 33554428) ||| (b >>> 33554424) ||| (b >>> 33554416) ||| (b >>> 33554400) ||| (b >>> 33554368) ||| (b >>> 33554304) ||| (b >>> 33554176) ||| (b >>> 33553920) ||| (b >>> 33553408) ||| (b >>> 33552384) ||| (b >>> 33550336) ||| (b >>> 33546240) ||| (b >>> 33538048) ||| (b >>> 33521664) ||| (b >>> 33488896) ||| (b >>> 33423360) ||| (b >>> 33292288) ||| (b >>> 33030144) ||| (b >>> 32505856) ||| (b >>> 31457280) ||| (b >>> 29360128) ||| (b >>> 25165824) ||| (b >>> 16777216)
def g0 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM0 0) ||| ((1 <<< 4194304)-1))) from by
  dsimp [fN0,wM0,id,save,keep]
  exact save _).val
def g1 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM1 wM0 ||| wM0))) from by
  dsimp [fN0,wM1,wM0,id,save,keep]
  exact save _).val
def g2 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM2 wM1 ||| wM1 ||| wM0))) from by
  dsimp [fN0,wM2,wM1,wM0,id,save,keep]
  exact save _).val
def g3 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM3 wM2 ||| wM2 ||| wM1))) from by
  dsimp [fN0,wM3,wM2,wM1,id,save,keep]
  exact save _).val
def g4 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM4 wM3 ||| wM3 ||| wM2 ||| wM0))) from by
  dsimp [fN0,wM4,wM3,wM2,wM0,id,save,keep]
  exact save _).val
def g5 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM5 wM4 ||| wM4 ||| wM3 ||| wM1))) from by
  dsimp [fN0,wM5,wM4,wM3,wM1,id,save,keep]
  exact save _).val
def g6 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM6 wM5 ||| wM5 ||| wM4 ||| wM2))) from by
  dsimp [fN0,wM6,wM5,wM4,wM2,id,save,keep]
  exact save _).val
def g7 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM7 wM6 ||| wM6 ||| wM5 ||| wM3))) from by
  dsimp [fN0,wM7,wM6,wM5,wM3,id,save,keep]
  exact save _).val
def g8 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM8 wM7 ||| wM7 ||| wM6 ||| wM4 ||| wM0))) from by
  dsimp [fN0,wM8,wM7,wM6,wM4,wM0,id,save,keep]
  exact save _).val
def g9 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM9 wM8 ||| wM8 ||| wM7 ||| wM5 ||| wM1))) from by
  dsimp [fN0,wM9,wM8,wM7,wM5,wM1,id,save,keep]
  exact save _).val
def g10 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM10 wM9 ||| wM9 ||| wM8 ||| wM6 ||| wM2))) from by
  dsimp [fN0,wM10,wM9,wM8,wM6,wM2,id,save,keep]
  exact save _).val
def g11 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM11 wM10 ||| wM10 ||| wM9 ||| wM7 ||| wM3))) from by
  dsimp [fN0,wM11,wM10,wM9,wM7,wM3,id,save,keep]
  exact save _).val
def g12 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM12 wM11 ||| wM11 ||| wM10 ||| wM8 ||| wM4))) from by
  dsimp [fN0,wM12,wM11,wM10,wM8,wM4,id,save,keep]
  exact save _).val
def g13 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM13 wM12 ||| wM12 ||| wM11 ||| wM9 ||| wM5))) from by
  dsimp [fN0,wM13,wM12,wM11,wM9,wM5,id,save,keep]
  exact save _).val
def g14 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM14 wM13 ||| wM13 ||| wM12 ||| wM10 ||| wM6))) from by
  dsimp [fN0,wM14,wM13,wM12,wM10,wM6,id,save,keep]
  exact save _).val
def g15 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM15 wM14 ||| wM14 ||| wM13 ||| wM11 ||| wM7))) from by
  dsimp [fN0,wM15,wM14,wM13,wM11,wM7,id,save,keep]
  exact save _).val
def g16 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM16 wM15 ||| wM15 ||| wM14 ||| wM12 ||| wM8 ||| wM0))) from by
  dsimp [fN0,wM16,wM15,wM14,wM12,wM8,wM0,id,save,keep]
  exact save _).val
def g17 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM17 wM16 ||| wM16 ||| wM15 ||| wM13 ||| wM9 ||| wM1))) from by
  dsimp [fN0,wM17,wM16,wM15,wM13,wM9,wM1,id,save,keep]
  exact save _).val
def g18 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM18 wM17 ||| wM17 ||| wM16 ||| wM14 ||| wM10 ||| wM2))) from by
  dsimp [fN0,wM18,wM17,wM16,wM14,wM10,wM2,id,save,keep]
  exact save _).val
def g19 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM19 wM18 ||| wM18 ||| wM17 ||| wM15 ||| wM11 ||| wM3))) from by
  dsimp [fN0,wM19,wM18,wM17,wM15,wM11,wM3,id,save,keep]
  exact save _).val
def g20 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM20 wM19 ||| wM19 ||| wM18 ||| wM16 ||| wM12 ||| wM4))) from by
  dsimp [fN0,wM20,wM19,wM18,wM16,wM12,wM4,id,save,keep]
  exact save _).val
def g21 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM21 wM20 ||| wM20 ||| wM19 ||| wM17 ||| wM13 ||| wM5))) from by
  dsimp [fN0,wM21,wM20,wM19,wM17,wM13,wM5,id,save,keep]
  exact save _).val
def g22 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM22 wM21 ||| wM21 ||| wM20 ||| wM18 ||| wM14 ||| wM6))) from by
  dsimp [fN0,wM22,wM21,wM20,wM18,wM14,wM6,id,save,keep]
  exact save _).val
def g23 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM23 wM22 ||| wM22 ||| wM21 ||| wM19 ||| wM15 ||| wM7))) from by
  dsimp [fN0,wM23,wM22,wM21,wM19,wM15,wM7,id,save,keep]
  exact save _).val
def g24 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM24 wM23 ||| wM23 ||| wM22 ||| wM20 ||| wM16 ||| wM8))) from by
  dsimp [fN0,wM24,wM23,wM22,wM20,wM16,wM8,id,save,keep]
  exact save _).val
def g25 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM25 wM24 ||| wM24 ||| wM23 ||| wM21 ||| wM17 ||| wM9))) from by
  dsimp [fN0,wM25,wM24,wM23,wM21,wM17,wM9,id,save,keep]
  exact save _).val
def g26 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM26 wM25 ||| wM25 ||| wM24 ||| wM22 ||| wM18 ||| wM10))) from by
  dsimp [fN0,wM26,wM25,wM24,wM22,wM18,wM10,id,save,keep]
  exact save _).val
def g27 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM27 wM26 ||| wM26 ||| wM25 ||| wM23 ||| wM19 ||| wM11))) from by
  dsimp [fN0,wM27,wM26,wM25,wM23,wM19,wM11,id,save,keep]
  exact save _).val
def g28 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM28 wM27 ||| wM27 ||| wM26 ||| wM24 ||| wM20 ||| wM12))) from by
  dsimp [fN0,wM28,wM27,wM26,wM24,wM20,wM12,id,save,keep]
  exact save _).val
def g29 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM29 wM28 ||| wM28 ||| wM27 ||| wM25 ||| wM21 ||| wM13))) from by
  dsimp [fN0,wM29,wM28,wM27,wM25,wM21,wM13,id,save,keep]
  exact save _).val
def g30 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM30 wM29 ||| wM29 ||| wM28 ||| wM26 ||| wM22 ||| wM14))) from by
  dsimp [fN0,wM30,wM29,wM28,wM26,wM22,wM14,id,save,keep]
  exact save _).val
def g31 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM31 wM30 ||| wM30 ||| wM29 ||| wM27 ||| wM23 ||| wM15))) from by
  dsimp [fN0,wM31,wM30,wM29,wM27,wM23,wM15,id,save,keep]
  exact save _).val
def g32 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM32 wM31 ||| wM31 ||| wM30 ||| wM28 ||| wM24 ||| wM16 ||| wM0))) from by
  dsimp [fN0,wM32,wM31,wM30,wM28,wM24,wM16,wM0,id,save,keep]
  exact save _).val
def g33 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM33 wM32 ||| wM32 ||| wM31 ||| wM29 ||| wM25 ||| wM17 ||| wM1))) from by
  dsimp [fN0,wM33,wM32,wM31,wM29,wM25,wM17,wM1,id,save,keep]
  exact save _).val
def g34 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM34 wM33 ||| wM33 ||| wM32 ||| wM30 ||| wM26 ||| wM18 ||| wM2))) from by
  dsimp [fN0,wM34,wM33,wM32,wM30,wM26,wM18,wM2,id,save,keep]
  exact save _).val
def g35 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM35 wM34 ||| wM34 ||| wM33 ||| wM31 ||| wM27 ||| wM19 ||| wM3))) from by
  dsimp [fN0,wM35,wM34,wM33,wM31,wM27,wM19,wM3,id,save,keep]
  exact save _).val
def g36 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM36 wM35 ||| wM35 ||| wM34 ||| wM32 ||| wM28 ||| wM20 ||| wM4))) from by
  dsimp [fN0,wM36,wM35,wM34,wM32,wM28,wM20,wM4,id,save,keep]
  exact save _).val
def g37 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM37 wM36 ||| wM36 ||| wM35 ||| wM33 ||| wM29 ||| wM21 ||| wM5))) from by
  dsimp [fN0,wM37,wM36,wM35,wM33,wM29,wM21,wM5,id,save,keep]
  exact save _).val
def g38 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM38 wM37 ||| wM37 ||| wM36 ||| wM34 ||| wM30 ||| wM22 ||| wM6))) from by
  dsimp [fN0,wM38,wM37,wM36,wM34,wM30,wM22,wM6,id,save,keep]
  exact save _).val
def g39 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM39 wM38 ||| wM38 ||| wM37 ||| wM35 ||| wM31 ||| wM23 ||| wM7))) from by
  dsimp [fN0,wM39,wM38,wM37,wM35,wM31,wM23,wM7,id,save,keep]
  exact save _).val
def g40 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM40 wM39 ||| wM39 ||| wM38 ||| wM36 ||| wM32 ||| wM24 ||| wM8))) from by
  dsimp [fN0,wM40,wM39,wM38,wM36,wM32,wM24,wM8,id,save,keep]
  exact save _).val
def g41 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM41 wM40 ||| wM40 ||| wM39 ||| wM37 ||| wM33 ||| wM25 ||| wM9))) from by
  dsimp [fN0,wM41,wM40,wM39,wM37,wM33,wM25,wM9,id,save,keep]
  exact save _).val
def g42 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM42 wM41 ||| wM41 ||| wM40 ||| wM38 ||| wM34 ||| wM26 ||| wM10))) from by
  dsimp [fN0,wM42,wM41,wM40,wM38,wM34,wM26,wM10,id,save,keep]
  exact save _).val
def g43 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM43 wM42 ||| wM42 ||| wM41 ||| wM39 ||| wM35 ||| wM27 ||| wM11))) from by
  dsimp [fN0,wM43,wM42,wM41,wM39,wM35,wM27,wM11,id,save,keep]
  exact save _).val
def g44 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM44 wM43 ||| wM43 ||| wM42 ||| wM40 ||| wM36 ||| wM28 ||| wM12))) from by
  dsimp [fN0,wM44,wM43,wM42,wM40,wM36,wM28,wM12,id,save,keep]
  exact save _).val
def g45 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM45 wM44 ||| wM44 ||| wM43 ||| wM41 ||| wM37 ||| wM29 ||| wM13))) from by
  dsimp [fN0,wM45,wM44,wM43,wM41,wM37,wM29,wM13,id,save,keep]
  exact save _).val
def g46 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM46 wM45 ||| wM45 ||| wM44 ||| wM42 ||| wM38 ||| wM30 ||| wM14))) from by
  dsimp [fN0,wM46,wM45,wM44,wM42,wM38,wM30,wM14,id,save,keep]
  exact save _).val
def g47 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM47 wM46 ||| wM46 ||| wM45 ||| wM43 ||| wM39 ||| wM31 ||| wM15))) from by
  dsimp [fN0,wM47,wM46,wM45,wM43,wM39,wM31,wM15,id,save,keep]
  exact save _).val
def g48 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM48 wM47 ||| wM47 ||| wM46 ||| wM44 ||| wM40 ||| wM32 ||| wM16))) from by
  dsimp [fN0,wM48,wM47,wM46,wM44,wM40,wM32,wM16,id,save,keep]
  exact save _).val
def g49 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM49 wM48 ||| wM48 ||| wM47 ||| wM45 ||| wM41 ||| wM33 ||| wM17))) from by
  dsimp [fN0,wM49,wM48,wM47,wM45,wM41,wM33,wM17,id,save,keep]
  exact save _).val
def g50 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM50 wM49 ||| wM49 ||| wM48 ||| wM46 ||| wM42 ||| wM34 ||| wM18))) from by
  dsimp [fN0,wM50,wM49,wM48,wM46,wM42,wM34,wM18,id,save,keep]
  exact save _).val
def g51 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM51 wM50 ||| wM50 ||| wM49 ||| wM47 ||| wM43 ||| wM35 ||| wM19))) from by
  dsimp [fN0,wM51,wM50,wM49,wM47,wM43,wM35,wM19,id,save,keep]
  exact save _).val
def g52 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM52 wM51 ||| wM51 ||| wM50 ||| wM48 ||| wM44 ||| wM36 ||| wM20))) from by
  dsimp [fN0,wM52,wM51,wM50,wM48,wM44,wM36,wM20,id,save,keep]
  exact save _).val
def g53 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM53 wM52 ||| wM52 ||| wM51 ||| wM49 ||| wM45 ||| wM37 ||| wM21))) from by
  dsimp [fN0,wM53,wM52,wM51,wM49,wM45,wM37,wM21,id,save,keep]
  exact save _).val
def g54 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM54 wM53 ||| wM53 ||| wM52 ||| wM50 ||| wM46 ||| wM38 ||| wM22))) from by
  dsimp [fN0,wM54,wM53,wM52,wM50,wM46,wM38,wM22,id,save,keep]
  exact save _).val
def g55 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM55 wM54 ||| wM54 ||| wM53 ||| wM51 ||| wM47 ||| wM39 ||| wM23))) from by
  dsimp [fN0,wM55,wM54,wM53,wM51,wM47,wM39,wM23,id,save,keep]
  exact save _).val
def g56 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM56 wM55 ||| wM55 ||| wM54 ||| wM52 ||| wM48 ||| wM40 ||| wM24))) from by
  dsimp [fN0,wM56,wM55,wM54,wM52,wM48,wM40,wM24,id,save,keep]
  exact save _).val
def g57 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM57 wM56 ||| wM56 ||| wM55 ||| wM53 ||| wM49 ||| wM41 ||| wM25))) from by
  dsimp [fN0,wM57,wM56,wM55,wM53,wM49,wM41,wM25,id,save,keep]
  exact save _).val
def g58 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM58 wM57 ||| wM57 ||| wM56 ||| wM54 ||| wM50 ||| wM42 ||| wM26))) from by
  dsimp [fN0,wM58,wM57,wM56,wM54,wM50,wM42,wM26,id,save,keep]
  exact save _).val
def g59 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM59 wM58 ||| wM58 ||| wM57 ||| wM55 ||| wM51 ||| wM43 ||| wM27))) from by
  dsimp [fN0,wM59,wM58,wM57,wM55,wM51,wM43,wM27,id,save,keep]
  exact save _).val
def g60 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM60 wM59 ||| wM59 ||| wM58 ||| wM56 ||| wM52 ||| wM44 ||| wM28))) from by
  dsimp [fN0,wM60,wM59,wM58,wM56,wM52,wM44,wM28,id,save,keep]
  exact save _).val
def g61 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM61 wM60 ||| wM60 ||| wM59 ||| wM57 ||| wM53 ||| wM45 ||| wM29))) from by
  dsimp [fN0,wM61,wM60,wM59,wM57,wM53,wM45,wM29,id,save,keep]
  exact save _).val
def g62 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM62 wM61 ||| wM61 ||| wM60 ||| wM58 ||| wM54 ||| wM46 ||| wM30))) from by
  dsimp [fN0,wM62,wM61,wM60,wM58,wM54,wM46,wM30,id,save,keep]
  exact save _).val
def g63 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM63 wM62 ||| wM62 ||| wM61 ||| wM59 ||| wM55 ||| wM47 ||| wM31))) from by
  dsimp [fN0,wM63,wM62,wM61,wM59,wM55,wM47,wM31,id,save,keep]
  exact save _).val
def g64 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM64 wM63 ||| wM63 ||| wM62 ||| wM60 ||| wM56 ||| wM48 ||| wM32 ||| wM0))) from by
  dsimp [fN0,wM64,wM63,wM62,wM60,wM56,wM48,wM32,wM0,id,save,keep]
  exact save _).val
def g65 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM65 wM64 ||| wM64 ||| wM63 ||| wM61 ||| wM57 ||| wM49 ||| wM33 ||| wM1))) from by
  dsimp [fN0,wM65,wM64,wM63,wM61,wM57,wM49,wM33,wM1,id,save,keep]
  exact save _).val
def g66 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM66 wM65 ||| wM65 ||| wM64 ||| wM62 ||| wM58 ||| wM50 ||| wM34 ||| wM2))) from by
  dsimp [fN0,wM66,wM65,wM64,wM62,wM58,wM50,wM34,wM2,id,save,keep]
  exact save _).val
def g67 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM67 wM66 ||| wM66 ||| wM65 ||| wM63 ||| wM59 ||| wM51 ||| wM35 ||| wM3))) from by
  dsimp [fN0,wM67,wM66,wM65,wM63,wM59,wM51,wM35,wM3,id,save,keep]
  exact save _).val
def g68 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM68 wM67 ||| wM67 ||| wM66 ||| wM64 ||| wM60 ||| wM52 ||| wM36 ||| wM4))) from by
  dsimp [fN0,wM68,wM67,wM66,wM64,wM60,wM52,wM36,wM4,id,save,keep]
  exact save _).val
def g69 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM69 wM68 ||| wM68 ||| wM67 ||| wM65 ||| wM61 ||| wM53 ||| wM37 ||| wM5))) from by
  dsimp [fN0,wM69,wM68,wM67,wM65,wM61,wM53,wM37,wM5,id,save,keep]
  exact save _).val
def g70 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM70 wM69 ||| wM69 ||| wM68 ||| wM66 ||| wM62 ||| wM54 ||| wM38 ||| wM6))) from by
  dsimp [fN0,wM70,wM69,wM68,wM66,wM62,wM54,wM38,wM6,id,save,keep]
  exact save _).val
def g71 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM71 wM70 ||| wM70 ||| wM69 ||| wM67 ||| wM63 ||| wM55 ||| wM39 ||| wM7))) from by
  dsimp [fN0,wM71,wM70,wM69,wM67,wM63,wM55,wM39,wM7,id,save,keep]
  exact save _).val
def g72 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM72 wM71 ||| wM71 ||| wM70 ||| wM68 ||| wM64 ||| wM56 ||| wM40 ||| wM8))) from by
  dsimp [fN0,wM72,wM71,wM70,wM68,wM64,wM56,wM40,wM8,id,save,keep]
  exact save _).val
def g73 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM73 wM72 ||| wM72 ||| wM71 ||| wM69 ||| wM65 ||| wM57 ||| wM41 ||| wM9))) from by
  dsimp [fN0,wM73,wM72,wM71,wM69,wM65,wM57,wM41,wM9,id,save,keep]
  exact save _).val
def g74 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM74 wM73 ||| wM73 ||| wM72 ||| wM70 ||| wM66 ||| wM58 ||| wM42 ||| wM10))) from by
  dsimp [fN0,wM74,wM73,wM72,wM70,wM66,wM58,wM42,wM10,id,save,keep]
  exact save _).val
def g75 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM75 wM74 ||| wM74 ||| wM73 ||| wM71 ||| wM67 ||| wM59 ||| wM43 ||| wM11))) from by
  dsimp [fN0,wM75,wM74,wM73,wM71,wM67,wM59,wM43,wM11,id,save,keep]
  exact save _).val
def g76 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM76 wM75 ||| wM75 ||| wM74 ||| wM72 ||| wM68 ||| wM60 ||| wM44 ||| wM12))) from by
  dsimp [fN0,wM76,wM75,wM74,wM72,wM68,wM60,wM44,wM12,id,save,keep]
  exact save _).val
def g77 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM77 wM76 ||| wM76 ||| wM75 ||| wM73 ||| wM69 ||| wM61 ||| wM45 ||| wM13))) from by
  dsimp [fN0,wM77,wM76,wM75,wM73,wM69,wM61,wM45,wM13,id,save,keep]
  exact save _).val
def g78 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM78 wM77 ||| wM77 ||| wM76 ||| wM74 ||| wM70 ||| wM62 ||| wM46 ||| wM14))) from by
  dsimp [fN0,wM78,wM77,wM76,wM74,wM70,wM62,wM46,wM14,id,save,keep]
  exact save _).val
def g79 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM79 wM78 ||| wM78 ||| wM77 ||| wM75 ||| wM71 ||| wM63 ||| wM47 ||| wM15))) from by
  dsimp [fN0,wM79,wM78,wM77,wM75,wM71,wM63,wM47,wM15,id,save,keep]
  exact save _).val
def g80 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM80 wM79 ||| wM79 ||| wM78 ||| wM76 ||| wM72 ||| wM64 ||| wM48 ||| wM16))) from by
  dsimp [fN0,wM80,wM79,wM78,wM76,wM72,wM64,wM48,wM16,id,save,keep]
  exact save _).val
def g81 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM81 wM80 ||| wM80 ||| wM79 ||| wM77 ||| wM73 ||| wM65 ||| wM49 ||| wM17))) from by
  dsimp [fN0,wM81,wM80,wM79,wM77,wM73,wM65,wM49,wM17,id,save,keep]
  exact save _).val
def g82 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM82 wM81 ||| wM81 ||| wM80 ||| wM78 ||| wM74 ||| wM66 ||| wM50 ||| wM18))) from by
  dsimp [fN0,wM82,wM81,wM80,wM78,wM74,wM66,wM50,wM18,id,save,keep]
  exact save _).val
def g83 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM83 wM82 ||| wM82 ||| wM81 ||| wM79 ||| wM75 ||| wM67 ||| wM51 ||| wM19))) from by
  dsimp [fN0,wM83,wM82,wM81,wM79,wM75,wM67,wM51,wM19,id,save,keep]
  exact save _).val
def g84 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM84 wM83 ||| wM83 ||| wM82 ||| wM80 ||| wM76 ||| wM68 ||| wM52 ||| wM20))) from by
  dsimp [fN0,wM84,wM83,wM82,wM80,wM76,wM68,wM52,wM20,id,save,keep]
  exact save _).val
def g85 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM85 wM84 ||| wM84 ||| wM83 ||| wM81 ||| wM77 ||| wM69 ||| wM53 ||| wM21))) from by
  dsimp [fN0,wM85,wM84,wM83,wM81,wM77,wM69,wM53,wM21,id,save,keep]
  exact save _).val
def g86 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM86 wM85 ||| wM85 ||| wM84 ||| wM82 ||| wM78 ||| wM70 ||| wM54 ||| wM22))) from by
  dsimp [fN0,wM86,wM85,wM84,wM82,wM78,wM70,wM54,wM22,id,save,keep]
  exact save _).val
def g87 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM87 wM86 ||| wM86 ||| wM85 ||| wM83 ||| wM79 ||| wM71 ||| wM55 ||| wM23))) from by
  dsimp [fN0,wM87,wM86,wM85,wM83,wM79,wM71,wM55,wM23,id,save,keep]
  exact save _).val
def g88 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM88 wM87 ||| wM87 ||| wM86 ||| wM84 ||| wM80 ||| wM72 ||| wM56 ||| wM24))) from by
  dsimp [fN0,wM88,wM87,wM86,wM84,wM80,wM72,wM56,wM24,id,save,keep]
  exact save _).val
def g89 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM89 wM88 ||| wM88 ||| wM87 ||| wM85 ||| wM81 ||| wM73 ||| wM57 ||| wM25))) from by
  dsimp [fN0,wM89,wM88,wM87,wM85,wM81,wM73,wM57,wM25,id,save,keep]
  exact save _).val
def g90 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM90 wM89 ||| wM89 ||| wM88 ||| wM86 ||| wM82 ||| wM74 ||| wM58 ||| wM26))) from by
  dsimp [fN0,wM90,wM89,wM88,wM86,wM82,wM74,wM58,wM26,id,save,keep]
  exact save _).val
def g91 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM91 wM90 ||| wM90 ||| wM89 ||| wM87 ||| wM83 ||| wM75 ||| wM59 ||| wM27))) from by
  dsimp [fN0,wM91,wM90,wM89,wM87,wM83,wM75,wM59,wM27,id,save,keep]
  exact save _).val
def g92 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM92 wM91 ||| wM91 ||| wM90 ||| wM88 ||| wM84 ||| wM76 ||| wM60 ||| wM28))) from by
  dsimp [fN0,wM92,wM91,wM90,wM88,wM84,wM76,wM60,wM28,id,save,keep]
  exact save _).val
def g93 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM93 wM92 ||| wM92 ||| wM91 ||| wM89 ||| wM85 ||| wM77 ||| wM61 ||| wM29))) from by
  dsimp [fN0,wM93,wM92,wM91,wM89,wM85,wM77,wM61,wM29,id,save,keep]
  exact save _).val
def g94 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM94 wM93 ||| wM93 ||| wM92 ||| wM90 ||| wM86 ||| wM78 ||| wM62 ||| wM30))) from by
  dsimp [fN0,wM94,wM93,wM92,wM90,wM86,wM78,wM62,wM30,id,save,keep]
  exact save _).val
def g95 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM95 wM94 ||| wM94 ||| wM93 ||| wM91 ||| wM87 ||| wM79 ||| wM63 ||| wM31))) from by
  dsimp [fN0,wM95,wM94,wM93,wM91,wM87,wM79,wM63,wM31,id,save,keep]
  exact save _).val
def g96 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM96 wM95 ||| wM95 ||| wM94 ||| wM92 ||| wM88 ||| wM80 ||| wM64 ||| wM32))) from by
  dsimp [fN0,wM96,wM95,wM94,wM92,wM88,wM80,wM64,wM32,id,save,keep]
  exact save _).val
def g97 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM97 wM96 ||| wM96 ||| wM95 ||| wM93 ||| wM89 ||| wM81 ||| wM65 ||| wM33))) from by
  dsimp [fN0,wM97,wM96,wM95,wM93,wM89,wM81,wM65,wM33,id,save,keep]
  exact save _).val
def g98 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM98 wM97 ||| wM97 ||| wM96 ||| wM94 ||| wM90 ||| wM82 ||| wM66 ||| wM34))) from by
  dsimp [fN0,wM98,wM97,wM96,wM94,wM90,wM82,wM66,wM34,id,save,keep]
  exact save _).val
def g99 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM99 wM98 ||| wM98 ||| wM97 ||| wM95 ||| wM91 ||| wM83 ||| wM67 ||| wM35))) from by
  dsimp [fN0,wM99,wM98,wM97,wM95,wM91,wM83,wM67,wM35,id,save,keep]
  exact save _).val
def g100 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM100 wM99 ||| wM99 ||| wM98 ||| wM96 ||| wM92 ||| wM84 ||| wM68 ||| wM36))) from by
  dsimp [fN0,wM100,wM99,wM98,wM96,wM92,wM84,wM68,wM36,id,save,keep]
  exact save _).val
def g101 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM101 wM100 ||| wM100 ||| wM99 ||| wM97 ||| wM93 ||| wM85 ||| wM69 ||| wM37))) from by
  dsimp [fN0,wM101,wM100,wM99,wM97,wM93,wM85,wM69,wM37,id,save,keep]
  exact save _).val
def g102 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM102 wM101 ||| wM101 ||| wM100 ||| wM98 ||| wM94 ||| wM86 ||| wM70 ||| wM38))) from by
  dsimp [fN0,wM102,wM101,wM100,wM98,wM94,wM86,wM70,wM38,id,save,keep]
  exact save _).val
def g103 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM103 wM102 ||| wM102 ||| wM101 ||| wM99 ||| wM95 ||| wM87 ||| wM71 ||| wM39))) from by
  dsimp [fN0,wM103,wM102,wM101,wM99,wM95,wM87,wM71,wM39,id,save,keep]
  exact save _).val
def g104 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM104 wM103 ||| wM103 ||| wM102 ||| wM100 ||| wM96 ||| wM88 ||| wM72 ||| wM40))) from by
  dsimp [fN0,wM104,wM103,wM102,wM100,wM96,wM88,wM72,wM40,id,save,keep]
  exact save _).val
def g105 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM105 wM104 ||| wM104 ||| wM103 ||| wM101 ||| wM97 ||| wM89 ||| wM73 ||| wM41))) from by
  dsimp [fN0,wM105,wM104,wM103,wM101,wM97,wM89,wM73,wM41,id,save,keep]
  exact save _).val
def g106 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM106 wM105 ||| wM105 ||| wM104 ||| wM102 ||| wM98 ||| wM90 ||| wM74 ||| wM42))) from by
  dsimp [fN0,wM106,wM105,wM104,wM102,wM98,wM90,wM74,wM42,id,save,keep]
  exact save _).val
def g107 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM107 wM106 ||| wM106 ||| wM105 ||| wM103 ||| wM99 ||| wM91 ||| wM75 ||| wM43))) from by
  dsimp [fN0,wM107,wM106,wM105,wM103,wM99,wM91,wM75,wM43,id,save,keep]
  exact save _).val
def g108 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM108 wM107 ||| wM107 ||| wM106 ||| wM104 ||| wM100 ||| wM92 ||| wM76 ||| wM44))) from by
  dsimp [fN0,wM108,wM107,wM106,wM104,wM100,wM92,wM76,wM44,id,save,keep]
  exact save _).val
def g109 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM109 wM108 ||| wM108 ||| wM107 ||| wM105 ||| wM101 ||| wM93 ||| wM77 ||| wM45))) from by
  dsimp [fN0,wM109,wM108,wM107,wM105,wM101,wM93,wM77,wM45,id,save,keep]
  exact save _).val
def g110 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM110 wM109 ||| wM109 ||| wM108 ||| wM106 ||| wM102 ||| wM94 ||| wM78 ||| wM46))) from by
  dsimp [fN0,wM110,wM109,wM108,wM106,wM102,wM94,wM78,wM46,id,save,keep]
  exact save _).val
def g111 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM111 wM110 ||| wM110 ||| wM109 ||| wM107 ||| wM103 ||| wM95 ||| wM79 ||| wM47))) from by
  dsimp [fN0,wM111,wM110,wM109,wM107,wM103,wM95,wM79,wM47,id,save,keep]
  exact save _).val
def g112 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM112 wM111 ||| wM111 ||| wM110 ||| wM108 ||| wM104 ||| wM96 ||| wM80 ||| wM48))) from by
  dsimp [fN0,wM112,wM111,wM110,wM108,wM104,wM96,wM80,wM48,id,save,keep]
  exact save _).val
def g113 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM113 wM112 ||| wM112 ||| wM111 ||| wM109 ||| wM105 ||| wM97 ||| wM81 ||| wM49))) from by
  dsimp [fN0,wM113,wM112,wM111,wM109,wM105,wM97,wM81,wM49,id,save,keep]
  exact save _).val
def g114 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM114 wM113 ||| wM113 ||| wM112 ||| wM110 ||| wM106 ||| wM98 ||| wM82 ||| wM50))) from by
  dsimp [fN0,wM114,wM113,wM112,wM110,wM106,wM98,wM82,wM50,id,save,keep]
  exact save _).val
def g115 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM115 wM114 ||| wM114 ||| wM113 ||| wM111 ||| wM107 ||| wM99 ||| wM83 ||| wM51))) from by
  dsimp [fN0,wM115,wM114,wM113,wM111,wM107,wM99,wM83,wM51,id,save,keep]
  exact save _).val
def g116 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM116 wM115 ||| wM115 ||| wM114 ||| wM112 ||| wM108 ||| wM100 ||| wM84 ||| wM52))) from by
  dsimp [fN0,wM116,wM115,wM114,wM112,wM108,wM100,wM84,wM52,id,save,keep]
  exact save _).val
def g117 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM117 wM116 ||| wM116 ||| wM115 ||| wM113 ||| wM109 ||| wM101 ||| wM85 ||| wM53))) from by
  dsimp [fN0,wM117,wM116,wM115,wM113,wM109,wM101,wM85,wM53,id,save,keep]
  exact save _).val
def g118 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM118 wM117 ||| wM117 ||| wM116 ||| wM114 ||| wM110 ||| wM102 ||| wM86 ||| wM54))) from by
  dsimp [fN0,wM118,wM117,wM116,wM114,wM110,wM102,wM86,wM54,id,save,keep]
  exact save _).val
def g119 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM119 wM118 ||| wM118 ||| wM117 ||| wM115 ||| wM111 ||| wM103 ||| wM87 ||| wM55))) from by
  dsimp [fN0,wM119,wM118,wM117,wM115,wM111,wM103,wM87,wM55,id,save,keep]
  exact save _).val
def g120 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM120 wM119 ||| wM119 ||| wM118 ||| wM116 ||| wM112 ||| wM104 ||| wM88 ||| wM56))) from by
  dsimp [fN0,wM120,wM119,wM118,wM116,wM112,wM104,wM88,wM56,id,save,keep]
  exact save _).val
def g121 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM121 wM120 ||| wM120 ||| wM119 ||| wM117 ||| wM113 ||| wM105 ||| wM89 ||| wM57))) from by
  dsimp [fN0,wM121,wM120,wM119,wM117,wM113,wM105,wM89,wM57,id,save,keep]
  exact save _).val
def g122 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM122 wM121 ||| wM121 ||| wM120 ||| wM118 ||| wM114 ||| wM106 ||| wM90 ||| wM58))) from by
  dsimp [fN0,wM122,wM121,wM120,wM118,wM114,wM106,wM90,wM58,id,save,keep]
  exact save _).val
def g123 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM123 wM122 ||| wM122 ||| wM121 ||| wM119 ||| wM115 ||| wM107 ||| wM91 ||| wM59))) from by
  dsimp [fN0,wM123,wM122,wM121,wM119,wM115,wM107,wM91,wM59,id,save,keep]
  exact save _).val
def g124 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM124 wM123 ||| wM123 ||| wM122 ||| wM120 ||| wM116 ||| wM108 ||| wM92 ||| wM60))) from by
  dsimp [fN0,wM124,wM123,wM122,wM120,wM116,wM108,wM92,wM60,id,save,keep]
  exact save _).val
def g125 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM125 wM124 ||| wM124 ||| wM123 ||| wM121 ||| wM117 ||| wM109 ||| wM93 ||| wM61))) from by
  dsimp [fN0,wM125,wM124,wM123,wM121,wM117,wM109,wM93,wM61,id,save,keep]
  exact save _).val
def g126 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM126 wM125 ||| wM125 ||| wM124 ||| wM122 ||| wM118 ||| wM110 ||| wM94 ||| wM62))) from by
  dsimp [fN0,wM126,wM125,wM124,wM122,wM118,wM110,wM94,wM62,id,save,keep]
  exact save _).val
def g127 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fN0 wM127 wM126 ||| wM126 ||| wM125 ||| wM123 ||| wM119 ||| wM111 ||| wM95 ||| wM63))) from by
  dsimp [fN0,wM127,wM126,wM125,wM123,wM119,wM111,wM95,wM63,id,save,keep]
  exact save _).val
def finalWord (b : Nat) := block 33554432 rM m1 b
def first := [m14,m13,m11,m9,m12,m10,m8,m7,m6,m5,m4,m3,m2,m1,m0]
def second := [m16,m13,m11,m9,m12,m10,m8,m7,m6,m5,m4,m3,m2,m1,m15]

theorem useful (j : Nat) (b : j<128) (i : Nat) (h : (finalWord j).testBit i = true) :
    Reach first (33554432*j+i) ∨ Reach second (33554432*j+i) := by
  have a : Reach [m1,m2,m3,m4,m13,m17,m11,m5,m7,m6,m10,m9,m12,m8] (33554432*j+i) := takeSource (by decide : 0<33554432) hM b m1 (seen h).2
  have eq : List.Perm [m1,m2,m3,m4,m13,m17,m11,m5,m7,m6,m10,m9,m12,m8] [m17,m1,m2,m3,m4,m13,m11,m5,m7,m6,m10,m9,m12,m8] := by
    decide +kernel
  obtain ⟨v,hv,t,r,e⟩ := viaOrder eq a
  rcases List.mem_append.mp hv with l|l
  · have z := (convert m0 m14 _ _).mp (show Reach (pairList m0 m14 :: [m1,m2,m3,m4,m13,m11,m5,m7,m6,m10,m9,m12,m8]) (33554432*j+i) from ⟨v,l,t,r,e⟩)
    left
    exact viaOrder (by decide +kernel) z
  · have z := (convert m15 m16 _ _).mp (show Reach (pairList m15 m16 :: [m1,m2,m3,m4,m13,m11,m5,m7,m6,m10,m9,m12,m8]) (33554432*j+i) from ⟨v,l,t,r,e⟩)
    right
    exact viaOrder (by decide +kernel) z
def marked : List Nat := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79,g80,g81,g82,g83,g84,g85,g86,g87,g88,g89,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119,g120,g121,g122,g123,g124,g125,g126,g127]
def holes (j : Nat) := marked.getD j 0
def Missing (m : Nat) : Prop := (holes (m/33554432)).testBit (m%33554432) = true


def filled (b : Nat) :=
  (finalWord b ||| holes b ||| mask (4194304-33554432*b)) == mask 33554432

def CheckedRows (j n : Nat) := ∀ b : Nat, j ≤ b → b < j+n → filled b = true

theorem checkStep {j n : Nat} (h : filled j = true) (ht : CheckedRows (j+1) n) :
    CheckedRows j (n+1) := by
  intro b lo hi
  by_cases e : j=b
  · exact e ▸ h
  exact ht b (by omega) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem checkedRows : CheckedRows 0 128 := by
  iterate 128
    refine checkStep ?_ ?_
    decide +kernel
  intro b lo hi
  omega

theorem column480 (m : Nat) (lo : 4194304 ≤ m) (hi : m < 4294967296) :
    Reach first m ∨ Reach second m ∨ Missing m := by
  have b : m/33554432 < 128 := by omega
  have ok := checkedRows _ (Nat.zero_le _) b
  unfold filled at ok
  have chk := congrArg (fun t : Nat => t.testBit (m%33554432)) (eq_of_beq ok)
  have bit (t i : Nat) : (mask t).testBit i = decide (i<t) := by
    rw [mask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  rw [Nat.testBit_or,bit,bit,decide_eq_true (Nat.mod_lt _ (by decide)),
    decide_eq_false (show ¬ m%33554432 < 4194304 - 33554432*(m/33554432) by omega),
    Bool.or_false,Nat.testBit_or,Bool.or_eq_true] at chk
  rcases chk with seen|extra
  · have reach := useful _ b _ seen
    rw [Nat.div_add_mod] at reach
    exact reach.imp_right Or.inl
  · exact Or.inr (Or.inr extra)

def addBlock (p j : Nat) : Nat :=
  let v := holes j
  let s := (33554432*j)%p
  ((v <<< s) ||| (v >>> (p-s)) ||| (v >>> (2*p-s))) &&& ((1 <<< p)-1)

def merge (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => addBlock p n ||| merge p n

theorem inside (p j n i : Nat) (jn : j < n) (h : (addBlock p j).testBit i = true) :
    (merge p n).testBit i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [merge,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : j = n
    · exact Or.inl (e ▸ h)
    · exact Or.inr (ih (by omega))

theorem atResidue (p j i : Nat) (hp : 16777216 ≤ p) (hi : i < 33554432)
    (hit : (holes j).testBit i = true) :
    (addBlock p j).testBit ((33554432*j+i)%p) = true := by
  have pos : 0 < p := by omega
  let s := (33554432*j)%p
  have sl : s<p := Nat.mod_lt _ pos
  have eq : (33554432*j+i)%p = (s+i)%p := (Nat.mod_add_mod _ _ _).symm
  change (((holes j <<< s) ||| (holes j >>> (p-s)) ||| (holes j >>> (2*p-s))) &&&
    ((1 <<< p)-1)).testBit ((33554432*j+i)%p) = true
  rw [Nat.testBit_and,Bool.and_eq_true,show (1:Nat) <<< p = 2^p by rw [Nat.shiftLeft_eq,Nat.one_mul],
    Nat.testBit_two_pow_sub_one,decide_eq_true (Nat.mod_lt _ pos)]
  refine ⟨?_,rfl⟩
  rw [eq,
    Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true,
    Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  by_cases a : s+i < p
  · rw [Nat.mod_eq_of_lt a]
    exact Or.inl (Or.inl ⟨by omega,by rw [show s+i-s=i by omega];exact hit⟩)
  by_cases b : s+i < 2*p
  · have e : (s+i)%p = s+i-p := by
      calc
        _ = (s+i-p+p)%p := by congr 1;omega
        _ = _ := by rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    exact Or.inl (Or.inr (by rw [show (p-s) + (s+i)%p = i by omega];exact hit))
  have e : (s+i)%p = s+i-2*p := by
    calc
      _ = (s+i-2*p+p+p)%p := by congr 1;omega
      _ = _ := by rw [Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  exact Or.inr (by rw [show (2*p-s) + (s+i)%p = i by omega];exact hit)

theorem project (p m : Nat) (hp : 16777216 ≤ p) (hm : m < 4294967296) (h : Missing m) :
    (merge p 128).testBit (m%p) = true := by
  have a := atResidue p (m/33554432) (m%33554432) hp (by omega) h
  rw [Nat.div_add_mod] at a
  exact inside _ _ _ _ (by omega) a



/-- The two menus with offset 2048 give a single necessary test for a miss. -/
theorem firstColumn (p : Nat) (hp : 16777216 ≤ p)
    (m : Nat) (low : 4194304 ≤ m) (high : m < 4294967296) :
    Reach first m ∨ Reach second m ∨ (merge p 128).testBit (m % p) = true := by
  rcases column480 m low high with a|b|miss
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr (project p m hp high miss))
#print axioms firstColumn
end
end OMA.Linear393032
