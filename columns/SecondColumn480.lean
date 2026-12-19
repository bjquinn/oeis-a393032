import Std
namespace OMA.Dense480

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
def wE0 : Nat := (show Entry (keep (wD0)) from by
  dsimp [wD0,id,save,keep]
  exact save _).val
def wE1 : Nat := (show Entry (keep (wD1)) from by
  dsimp [wD1,id,save,keep]
  exact save _).val
def rE : List Nat := [wE0,wE1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tE : Segment 33554432 rD m16 rE 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hE : Holds 33554432 128 [m16,m9,m12,m8] rE := stage _ _ (by decide) _ _ _ _ hD tE
#print axioms hE
def fF0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 1024) ||| (a <<< 1048576) ||| (b >>> 33554431) ||| (b >>> 33553408) ||| (b >>> 32505856)
def wF0 : Nat := (show Entry (keep (fF0 wE0 0)) from by
  dsimp [fF0,wE0,id,save,keep]
  exact save _).val
def wF1 : Nat := (show Entry (keep (fF0 wE1 wE0)) from by
  dsimp [fF0,wE1,wE0,id,save,keep]
  exact save _).val
def wF32 : Nat := (show Entry (keep (wE0)) from by
  dsimp [wE0,id,save,keep]
  exact save _).val
def wF33 : Nat := (show Entry (keep (wE1)) from by
  dsimp [wE1,id,save,keep]
  exact save _).val
def rF : List Nat := [wF0,wF1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wF32,wF33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tF : Segment 33554432 rE m10 rF 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hF : Holds 33554432 128 [m10,m16,m9,m12,m8] rF := stage _ _ (by decide) _ _ _ _ hE tF
#print axioms hF
def fG0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 64) ||| (a <<< 4096) ||| (a <<< 262144) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554368) ||| (b >>> 33550336) ||| (b >>> 33292288) ||| (b >>> 16777216)
def wG0 : Nat := (show Entry (keep (fG0 wF0 0)) from by
  dsimp [fG0,wF0,id,save,keep]
  exact save _).val
def wG1 : Nat := (show Entry (keep (fG0 wF1 wF0)) from by
  dsimp [fG0,wF1,wF0,id,save,keep]
  exact save _).val
def wG2 : Nat := (show Entry (keep (fG0 0 wF1)) from by
  dsimp [fG0,wF1,id,save,keep]
  exact save _).val
def wG32 : Nat := (show Entry (keep (fG0 wF32 0 ||| wF0)) from by
  dsimp [fG0,wF32,wF0,id,save,keep]
  exact save _).val
def wG33 : Nat := (show Entry (keep (fG0 wF33 wF32 ||| wF1)) from by
  dsimp [fG0,wF33,wF32,wF1,id,save,keep]
  exact save _).val
def wG34 : Nat := (show Entry (keep (fG0 0 wF33)) from by
  dsimp [fG0,wF33,id,save,keep]
  exact save _).val
def wG64 : Nat := (show Entry (keep (wF32)) from by
  dsimp [wF32,id,save,keep]
  exact save _).val
def wG65 : Nat := (show Entry (keep (wF33)) from by
  dsimp [wF33,id,save,keep]
  exact save _).val
def rG : List Nat := [wG0,wG1,wG2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wG32,wG33,wG34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wG64,wG65,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tG : Segment 33554432 rF m6 rG 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hG : Holds 33554432 128 [m6,m10,m16,m9,m12,m8] rG := stage _ _ (by decide) _ _ _ _ hF tG
#print axioms hG
def fH0 (a b : Nat) := a ||| (a <<< 8) ||| (a <<< 1024) ||| (a <<< 131072) ||| (a <<< 16777216) ||| (b >>> 33554424) ||| (b >>> 33553408) ||| (b >>> 33423360) ||| (b >>> 16777216)
def wH0 : Nat := (show Entry (keep (fH0 wG0 0)) from by
  dsimp [fH0,wG0,id,save,keep]
  exact save _).val
def wH1 : Nat := (show Entry (keep (fH0 wG1 wG0)) from by
  dsimp [fH0,wG1,wG0,id,save,keep]
  exact save _).val
def wH2 : Nat := (show Entry (keep (fH0 wG2 wG1)) from by
  dsimp [fH0,wG2,wG1,id,save,keep]
  exact save _).val
def wH32 : Nat := (show Entry (keep (fH0 wG32 0)) from by
  dsimp [fH0,wG32,id,save,keep]
  exact save _).val
def wH33 : Nat := (show Entry (keep (fH0 wG33 wG32)) from by
  dsimp [fH0,wG33,wG32,id,save,keep]
  exact save _).val
def wH34 : Nat := (show Entry (keep (fH0 wG34 wG33)) from by
  dsimp [fH0,wG34,wG33,id,save,keep]
  exact save _).val
def wH64 : Nat := (show Entry (keep (fH0 wG64 0 ||| wG0)) from by
  dsimp [fH0,wG64,wG0,id,save,keep]
  exact save _).val
def wH65 : Nat := (show Entry (keep (fH0 wG65 wG64 ||| wG1)) from by
  dsimp [fH0,wG65,wG64,wG1,id,save,keep]
  exact save _).val
def wH66 : Nat := (show Entry (keep (fH0 0 wG65 ||| wG2)) from by
  dsimp [fH0,wG65,wG2,id,save,keep]
  exact save _).val
def wH96 : Nat := (show Entry (keep (wG32)) from by
  dsimp [wG32,id,save,keep]
  exact save _).val
def wH97 : Nat := (show Entry (keep (wG33)) from by
  dsimp [wG33,id,save,keep]
  exact save _).val
def wH98 : Nat := (show Entry (keep (wG34)) from by
  dsimp [wG34,id,save,keep]
  exact save _).val
def rH : List Nat := [wH0,wH1,wH2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wH32,wH33,wH34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wH64,wH65,wH66,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wH96,wH97,wH98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tH : Segment 33554432 rG m7 rH 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hH : Holds 33554432 128 [m7,m6,m10,m16,m9,m12,m8] rH := stage _ _ (by decide) _ _ _ _ hG tH
#print axioms hH
def fI0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 32) ||| (a <<< 1024) ||| (a <<< 32768) ||| (a <<< 1048576) ||| (b >>> 33554431) ||| (b >>> 33554400) ||| (b >>> 33553408) ||| (b >>> 33521664) ||| (b >>> 32505856)
def wI0 : Nat := (show Entry (keep (fI0 wH0 0)) from by
  dsimp [fI0,wH0,id,save,keep]
  exact save _).val
def wI1 : Nat := (show Entry (keep (fI0 wH1 wH0 ||| wH0)) from by
  dsimp [fI0,wH1,wH0,id,save,keep]
  exact save _).val
def wI2 : Nat := (show Entry (keep (fI0 wH2 wH1 ||| wH1)) from by
  dsimp [fI0,wH2,wH1,id,save,keep]
  exact save _).val
def wI3 : Nat := (show Entry (keep (wH2)) from by
  dsimp [wH2,id,save,keep]
  exact save _).val
def wI32 : Nat := (show Entry (keep (fI0 wH32 0 ||| wH0)) from by
  dsimp [fI0,wH32,wH0,id,save,keep]
  exact save _).val
def wI33 : Nat := (show Entry (keep (fI0 wH33 wH32 ||| wH32 ||| wH1)) from by
  dsimp [fI0,wH33,wH32,wH1,id,save,keep]
  exact save _).val
def wI34 : Nat := (show Entry (keep (fI0 wH34 wH33 ||| wH33 ||| wH2)) from by
  dsimp [fI0,wH34,wH33,wH2,id,save,keep]
  exact save _).val
def wI35 : Nat := (show Entry (keep (wH34)) from by
  dsimp [wH34,id,save,keep]
  exact save _).val
def wI64 : Nat := (show Entry (keep (fI0 wH64 0 ||| wH32)) from by
  dsimp [fI0,wH64,wH32,id,save,keep]
  exact save _).val
def wI65 : Nat := (show Entry (keep (fI0 wH65 wH64 ||| wH64 ||| wH33)) from by
  dsimp [fI0,wH65,wH64,wH33,id,save,keep]
  exact save _).val
def wI66 : Nat := (show Entry (keep (fI0 wH66 wH65 ||| wH65 ||| wH34)) from by
  dsimp [fI0,wH66,wH65,wH34,id,save,keep]
  exact save _).val
def wI67 : Nat := (show Entry (keep (wH66)) from by
  dsimp [wH66,id,save,keep]
  exact save _).val
def wI96 : Nat := (show Entry (keep (fI0 wH96 0 ||| wH64)) from by
  dsimp [fI0,wH96,wH64,id,save,keep]
  exact save _).val
def wI97 : Nat := (show Entry (keep (fI0 wH97 wH96 ||| wH96 ||| wH65)) from by
  dsimp [fI0,wH97,wH96,wH65,id,save,keep]
  exact save _).val
def wI98 : Nat := (show Entry (keep (fI0 wH98 wH97 ||| wH97 ||| wH66)) from by
  dsimp [fI0,wH98,wH97,wH66,id,save,keep]
  exact save _).val
def wI99 : Nat := (show Entry (keep (wH98)) from by
  dsimp [wH98,id,save,keep]
  exact save _).val
def rI : List Nat := [wI0,wI1,wI2,wI3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wI32,wI33,wI34,wI35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wI64,wI65,wI66,wI67,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wI96,wI97,wI98,wI99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tI : Segment 33554432 rH m5 rI 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hI : Holds 33554432 128 [m5,m7,m6,m10,m16,m9,m12,m8] rI := stage _ _ (by decide) _ _ _ _ hH tI
#print axioms hI
def fJ0 (a b : Nat) := a ||| (a <<< 16) ||| (a <<< 32768) ||| (b >>> 33554416) ||| (b >>> 33521664)
def wJ0 : Nat := (show Entry (keep (fJ0 wI0 0)) from by
  dsimp [fJ0,wI0,id,save,keep]
  exact save _).val
def wJ1 : Nat := (show Entry (keep (fJ0 wI1 wI0)) from by
  dsimp [fJ0,wI1,wI0,id,save,keep]
  exact save _).val
def wJ2 : Nat := (show Entry (keep (fJ0 wI2 wI1 ||| wI0)) from by
  dsimp [fJ0,wI2,wI1,wI0,id,save,keep]
  exact save _).val
def wJ3 : Nat := (show Entry (keep (fJ0 wI3 wI2 ||| wI1)) from by
  dsimp [fJ0,wI3,wI2,wI1,id,save,keep]
  exact save _).val
def wJ4 : Nat := (show Entry (keep (wI2)) from by
  dsimp [wI2,id,save,keep]
  exact save _).val
def wJ5 : Nat := (show Entry (keep (wI3)) from by
  dsimp [wI3,id,save,keep]
  exact save _).val
def wJ32 : Nat := (show Entry (keep (fJ0 wI32 0)) from by
  dsimp [fJ0,wI32,id,save,keep]
  exact save _).val
def wJ33 : Nat := (show Entry (keep (fJ0 wI33 wI32)) from by
  dsimp [fJ0,wI33,wI32,id,save,keep]
  exact save _).val
def wJ34 : Nat := (show Entry (keep (fJ0 wI34 wI33 ||| wI32)) from by
  dsimp [fJ0,wI34,wI33,wI32,id,save,keep]
  exact save _).val
def wJ35 : Nat := (show Entry (keep (fJ0 wI35 wI34 ||| wI33)) from by
  dsimp [fJ0,wI35,wI34,wI33,id,save,keep]
  exact save _).val
def wJ36 : Nat := (show Entry (keep (wI34)) from by
  dsimp [wI34,id,save,keep]
  exact save _).val
def wJ37 : Nat := (show Entry (keep (wI35)) from by
  dsimp [wI35,id,save,keep]
  exact save _).val
def wJ64 : Nat := (show Entry (keep (fJ0 wI64 0)) from by
  dsimp [fJ0,wI64,id,save,keep]
  exact save _).val
def wJ65 : Nat := (show Entry (keep (fJ0 wI65 wI64)) from by
  dsimp [fJ0,wI65,wI64,id,save,keep]
  exact save _).val
def wJ66 : Nat := (show Entry (keep (fJ0 wI66 wI65 ||| wI64)) from by
  dsimp [fJ0,wI66,wI65,wI64,id,save,keep]
  exact save _).val
def wJ67 : Nat := (show Entry (keep (fJ0 wI67 wI66 ||| wI65)) from by
  dsimp [fJ0,wI67,wI66,wI65,id,save,keep]
  exact save _).val
def wJ68 : Nat := (show Entry (keep (wI66)) from by
  dsimp [wI66,id,save,keep]
  exact save _).val
def wJ69 : Nat := (show Entry (keep (wI67)) from by
  dsimp [wI67,id,save,keep]
  exact save _).val
def wJ96 : Nat := (show Entry (keep (fJ0 wI96 0)) from by
  dsimp [fJ0,wI96,id,save,keep]
  exact save _).val
def wJ97 : Nat := (show Entry (keep (fJ0 wI97 wI96)) from by
  dsimp [fJ0,wI97,wI96,id,save,keep]
  exact save _).val
def wJ98 : Nat := (show Entry (keep (fJ0 wI98 wI97 ||| wI96)) from by
  dsimp [fJ0,wI98,wI97,wI96,id,save,keep]
  exact save _).val
def wJ99 : Nat := (show Entry (keep (fJ0 wI99 wI98 ||| wI97)) from by
  dsimp [fJ0,wI99,wI98,wI97,id,save,keep]
  exact save _).val
def wJ100 : Nat := (show Entry (keep (wI98)) from by
  dsimp [wI98,id,save,keep]
  exact save _).val
def wJ101 : Nat := (show Entry (keep (wI99)) from by
  dsimp [wI99,id,save,keep]
  exact save _).val
def rJ : List Nat := [wJ0,wJ1,wJ2,wJ3,wJ4,wJ5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wJ32,wJ33,wJ34,wJ35,wJ36,wJ37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wJ64,wJ65,wJ66,wJ67,wJ68,wJ69,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wJ96,wJ97,wJ98,wJ99,wJ100,wJ101,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tJ : Segment 33554432 rI m11 rJ 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hJ : Holds 33554432 128 [m11,m5,m7,m6,m10,m16,m9,m12,m8] rJ := stage _ _ (by decide) _ _ _ _ hI tJ
#print axioms hJ
def fK0 (a b : Nat) := a ||| (a <<< 2) ||| (a <<< 16384) ||| (b >>> 33554430) ||| (b >>> 33538048)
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
def wK4 : Nat := (show Entry (keep (fK0 wJ4 wJ3 ||| wJ0)) from by
  dsimp [fK0,wJ4,wJ3,wJ0,id,save,keep]
  exact save _).val
def wK5 : Nat := (show Entry (keep (fK0 wJ5 wJ4 ||| wJ1)) from by
  dsimp [fK0,wJ5,wJ4,wJ1,id,save,keep]
  exact save _).val
def wK6 : Nat := (show Entry (keep (wJ2)) from by
  dsimp [wJ2,id,save,keep]
  exact save _).val
def wK7 : Nat := (show Entry (keep (wJ3)) from by
  dsimp [wJ3,id,save,keep]
  exact save _).val
def wK8 : Nat := (show Entry (keep (wJ4)) from by
  dsimp [wJ4,id,save,keep]
  exact save _).val
def wK9 : Nat := (show Entry (keep (wJ5)) from by
  dsimp [wJ5,id,save,keep]
  exact save _).val
def wK32 : Nat := (show Entry (keep (fK0 wJ32 0)) from by
  dsimp [fK0,wJ32,id,save,keep]
  exact save _).val
def wK33 : Nat := (show Entry (keep (fK0 wJ33 wJ32)) from by
  dsimp [fK0,wJ33,wJ32,id,save,keep]
  exact save _).val
def wK34 : Nat := (show Entry (keep (fK0 wJ34 wJ33)) from by
  dsimp [fK0,wJ34,wJ33,id,save,keep]
  exact save _).val
def wK35 : Nat := (show Entry (keep (fK0 wJ35 wJ34)) from by
  dsimp [fK0,wJ35,wJ34,id,save,keep]
  exact save _).val
def wK36 : Nat := (show Entry (keep (fK0 wJ36 wJ35 ||| wJ32)) from by
  dsimp [fK0,wJ36,wJ35,wJ32,id,save,keep]
  exact save _).val
def wK37 : Nat := (show Entry (keep (fK0 wJ37 wJ36 ||| wJ33)) from by
  dsimp [fK0,wJ37,wJ36,wJ33,id,save,keep]
  exact save _).val
def wK38 : Nat := (show Entry (keep (wJ34)) from by
  dsimp [wJ34,id,save,keep]
  exact save _).val
def wK39 : Nat := (show Entry (keep (wJ35)) from by
  dsimp [wJ35,id,save,keep]
  exact save _).val
def wK40 : Nat := (show Entry (keep (wJ36)) from by
  dsimp [wJ36,id,save,keep]
  exact save _).val
def wK41 : Nat := (show Entry (keep (wJ37)) from by
  dsimp [wJ37,id,save,keep]
  exact save _).val
def wK64 : Nat := (show Entry (keep (fK0 wJ64 0)) from by
  dsimp [fK0,wJ64,id,save,keep]
  exact save _).val
def wK65 : Nat := (show Entry (keep (fK0 wJ65 wJ64)) from by
  dsimp [fK0,wJ65,wJ64,id,save,keep]
  exact save _).val
def wK66 : Nat := (show Entry (keep (fK0 wJ66 wJ65)) from by
  dsimp [fK0,wJ66,wJ65,id,save,keep]
  exact save _).val
def wK67 : Nat := (show Entry (keep (fK0 wJ67 wJ66)) from by
  dsimp [fK0,wJ67,wJ66,id,save,keep]
  exact save _).val
def wK68 : Nat := (show Entry (keep (fK0 wJ68 wJ67 ||| wJ64)) from by
  dsimp [fK0,wJ68,wJ67,wJ64,id,save,keep]
  exact save _).val
def wK69 : Nat := (show Entry (keep (fK0 wJ69 wJ68 ||| wJ65)) from by
  dsimp [fK0,wJ69,wJ68,wJ65,id,save,keep]
  exact save _).val
def wK70 : Nat := (show Entry (keep (wJ66)) from by
  dsimp [wJ66,id,save,keep]
  exact save _).val
def wK71 : Nat := (show Entry (keep (wJ67)) from by
  dsimp [wJ67,id,save,keep]
  exact save _).val
def wK72 : Nat := (show Entry (keep (wJ68)) from by
  dsimp [wJ68,id,save,keep]
  exact save _).val
def wK73 : Nat := (show Entry (keep (wJ69)) from by
  dsimp [wJ69,id,save,keep]
  exact save _).val
def wK96 : Nat := (show Entry (keep (fK0 wJ96 0)) from by
  dsimp [fK0,wJ96,id,save,keep]
  exact save _).val
def wK97 : Nat := (show Entry (keep (fK0 wJ97 wJ96)) from by
  dsimp [fK0,wJ97,wJ96,id,save,keep]
  exact save _).val
def wK98 : Nat := (show Entry (keep (fK0 wJ98 wJ97)) from by
  dsimp [fK0,wJ98,wJ97,id,save,keep]
  exact save _).val
def wK99 : Nat := (show Entry (keep (fK0 wJ99 wJ98)) from by
  dsimp [fK0,wJ99,wJ98,id,save,keep]
  exact save _).val
def wK100 : Nat := (show Entry (keep (fK0 wJ100 wJ99 ||| wJ96)) from by
  dsimp [fK0,wJ100,wJ99,wJ96,id,save,keep]
  exact save _).val
def wK101 : Nat := (show Entry (keep (fK0 wJ101 wJ100 ||| wJ97)) from by
  dsimp [fK0,wJ101,wJ100,wJ97,id,save,keep]
  exact save _).val
def wK102 : Nat := (show Entry (keep (wJ98)) from by
  dsimp [wJ98,id,save,keep]
  exact save _).val
def wK103 : Nat := (show Entry (keep (wJ99)) from by
  dsimp [wJ99,id,save,keep]
  exact save _).val
def wK104 : Nat := (show Entry (keep (wJ100)) from by
  dsimp [wJ100,id,save,keep]
  exact save _).val
def wK105 : Nat := (show Entry (keep (wJ101)) from by
  dsimp [wJ101,id,save,keep]
  exact save _).val
def rK : List Nat := [wK0,wK1,wK2,wK3,wK4,wK5,wK6,wK7,wK8,wK9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wK32,wK33,wK34,wK35,wK36,wK37,wK38,wK39,wK40,wK41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wK64,wK65,wK66,wK67,wK68,wK69,wK70,wK71,wK72,wK73,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wK96,wK97,wK98,wK99,wK100,wK101,wK102,wK103,wK104,wK105,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tK : Segment 33554432 rJ m13 rK 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hK : Holds 33554432 128 [m13,m11,m5,m7,m6,m10,m16,m9,m12,m8] rK := stage _ _ (by decide) _ _ _ _ hJ tK
#print axioms hK
def fL0 (a b : Nat) := a ||| (a <<< 5) ||| (a <<< 39) ||| (a <<< 150) ||| (a <<< 410) ||| (a <<< 915) ||| (a <<< 1785) ||| (a <<< 3164) ||| (a <<< 5220) ||| (a <<< 8145) ||| (a <<< 12155) ||| (a <<< 17490) ||| (a <<< 24414) ||| (a <<< 33215) ||| (a <<< 44205) ||| (a <<< 57720) ||| (a <<< 74120) ||| (a <<< 93789) ||| (a <<< 117135) ||| (a <<< 144590) ||| (a <<< 176610) ||| (a <<< 213675) ||| (a <<< 256289) ||| (a <<< 304980) ||| (a <<< 360300) ||| (a <<< 422825) ||| (a <<< 493155) ||| (a <<< 571914) ||| (a <<< 659750) ||| (a <<< 757335) ||| (a <<< 865365) ||| (a <<< 984560) ||| (a <<< 1115664) ||| (a <<< 1259445) ||| (a <<< 1416695) ||| (a <<< 1588230) ||| (a <<< 1774890) ||| (a <<< 1977539) ||| (a <<< 2197065) ||| (a <<< 2434380) ||| (a <<< 2690420) ||| (a <<< 2966145) ||| (a <<< 3262539) ||| (a <<< 3580610) ||| (a <<< 3921390) ||| (a <<< 4285935) ||| (a <<< 4675325) ||| (a <<< 5090664) ||| (a <<< 5533080) ||| (a <<< 6003725) ||| (a <<< 6503775) ||| (a <<< 7034430) ||| (a <<< 7596914) ||| (a <<< 8192475) ||| (a <<< 8822385) ||| (a <<< 9487940) ||| (a <<< 10190460) ||| (a <<< 10931289) ||| (a <<< 11711795) ||| (a <<< 12533370) ||| (a <<< 13397430) ||| (a <<< 14305415) ||| (a <<< 15258789) ||| (a <<< 16259040) ||| (a <<< 17307680) ||| (a <<< 18406245) ||| (a <<< 19556295) ||| (a <<< 20759414) ||| (a <<< 22017210) ||| (a <<< 23331315) ||| (a <<< 24703385) ||| (a <<< 26135100) ||| (a <<< 27628164) ||| (a <<< 29184305) ||| (a <<< 30805275) ||| (a <<< 32492850) ||| (b >>> 33554427) ||| (b >>> 33554393) ||| (b >>> 33554282) ||| (b >>> 33554022) ||| (b >>> 33553517) ||| (b >>> 33552647) ||| (b >>> 33551268) ||| (b >>> 33549212) ||| (b >>> 33546287) ||| (b >>> 33542277) ||| (b >>> 33536942) ||| (b >>> 33530018) ||| (b >>> 33521217) ||| (b >>> 33510227) ||| (b >>> 33496712) ||| (b >>> 33480312) ||| (b >>> 33460643) ||| (b >>> 33437297) ||| (b >>> 33409842) ||| (b >>> 33377822) ||| (b >>> 33340757) ||| (b >>> 33298143) ||| (b >>> 33249452) ||| (b >>> 33194132) ||| (b >>> 33131607) ||| (b >>> 33061277) ||| (b >>> 32982518) ||| (b >>> 32894682) ||| (b >>> 32797097) ||| (b >>> 32689067) ||| (b >>> 32569872) ||| (b >>> 32438768) ||| (b >>> 32294987) ||| (b >>> 32137737) ||| (b >>> 31966202) ||| (b >>> 31779542) ||| (b >>> 31576893) ||| (b >>> 31357367) ||| (b >>> 31120052) ||| (b >>> 30864012) ||| (b >>> 30588287) ||| (b >>> 30291893) ||| (b >>> 29973822) ||| (b >>> 29633042) ||| (b >>> 29268497) ||| (b >>> 28879107) ||| (b >>> 28463768) ||| (b >>> 28021352) ||| (b >>> 27550707) ||| (b >>> 27050657) ||| (b >>> 26520002) ||| (b >>> 25957518) ||| (b >>> 25361957) ||| (b >>> 24732047) ||| (b >>> 24066492) ||| (b >>> 23363972) ||| (b >>> 22623143) ||| (b >>> 21842637) ||| (b >>> 21021062) ||| (b >>> 20157002) ||| (b >>> 19249017) ||| (b >>> 18295643) ||| (b >>> 17295392) ||| (b >>> 16246752) ||| (b >>> 15148187) ||| (b >>> 13998137) ||| (b >>> 12795018) ||| (b >>> 11537222) ||| (b >>> 10223117) ||| (b >>> 8851047) ||| (b >>> 7419332) ||| (b >>> 5926268) ||| (b >>> 4370127) ||| (b >>> 2749157) ||| (b >>> 1061582)
def fL1 (a b : Nat) := (a <<< 694398) ||| (a <<< 2520607) ||| (a <<< 4418893) ||| (a <<< 6391128) ||| (a <<< 8439208) ||| (a <<< 10565053) ||| (a <<< 12770607) ||| (a <<< 15057838) ||| (a <<< 17428738) ||| (a <<< 19885323) ||| (a <<< 22429633) ||| (a <<< 25063732) ||| (a <<< 27789708) ||| (a <<< 30609673) ||| (a <<< 33525763) ||| (b >>> 32860034) ||| (b >>> 31033825) ||| (b >>> 29135539) ||| (b >>> 27163304) ||| (b >>> 25115224) ||| (b >>> 22989379) ||| (b >>> 20783825) ||| (b >>> 18496594) ||| (b >>> 16125694) ||| (b >>> 13669109) ||| (b >>> 11124799) ||| (b >>> 8490700) ||| (b >>> 5764724) ||| (b >>> 2944759) ||| (b >>> 28669)
def fL2 (a b : Nat) := (a <<< 2985706) ||| (a <<< 6100550) ||| (a <<< 9318071) ||| (a <<< 12640501) ||| (a <<< 16070096) ||| (a <<< 19609136) ||| (a <<< 23259925) ||| (a <<< 27024791) ||| (a <<< 30906086) ||| (b >>> 30568726) ||| (b >>> 27453882) ||| (b >>> 24236361) ||| (b >>> 20913931) ||| (b >>> 17484336) ||| (b >>> 13945296) ||| (b >>> 10294507) ||| (b >>> 6529641) ||| (b >>> 2648346)
def fL3 (a b : Nat) := (a <<< 1351754) ||| (a <<< 5473059) ||| (a <<< 9717993) ||| (a <<< 14089004) ||| (a <<< 18588564) ||| (a <<< 23219169) ||| (a <<< 27983339) ||| (a <<< 32883618) ||| (b >>> 32202678) ||| (b >>> 28081373) ||| (b >>> 23836439) ||| (b >>> 19465428) ||| (b >>> 14965868) ||| (b >>> 10335263) ||| (b >>> 5571093) ||| (b >>> 670814)
def fL4 (a b : Nat) := (a <<< 4368142) ||| (a <<< 9548367) ||| (a <<< 14872477) ||| (a <<< 20343112) ||| (a <<< 25962936) ||| (a <<< 31734637) ||| (b >>> 29186290) ||| (b >>> 24006065) ||| (b >>> 18681955) ||| (b >>> 13211320) ||| (b >>> 7591496) ||| (b >>> 1819795)
def fL5 (a b : Nat) := (a <<< 4106495) ||| (a <<< 10190110) ||| (a <<< 16433810) ||| (a <<< 22840379) ||| (a <<< 29412625) ||| (b >>> 29447937) ||| (b >>> 23364322) ||| (b >>> 17120622) ||| (b >>> 10714053) ||| (b >>> 4141807)
def fL6 (a b : Nat) := (a <<< 2598948) ||| (a <<< 9511068) ||| (a <<< 16597433) ||| (a <<< 23860947) ||| (a <<< 31304538) ||| (b >>> 30955484) ||| (b >>> 24043364) ||| (b >>> 16956999) ||| (b >>> 9693485) ||| (b >>> 2249894)
def fL7 (a b : Nat) := (a <<< 5376726) ||| (a <<< 13189351) ||| (a <<< 21190981) ||| (a <<< 29384640) ||| (b >>> 28177706) ||| (b >>> 20365081) ||| (b >>> 12363451) ||| (b >>> 4169792)
def fL8 (a b : Nat) := (a <<< 4218944) ||| (a <<< 12805829) ||| (a <<< 21593959) ||| (a <<< 30586454) ||| (b >>> 29335488) ||| (b >>> 20748603) ||| (b >>> 11960473) ||| (b >>> 2967978)
def fL9 (a b : Nat) := (a <<< 6232026) ||| (a <<< 15642707) ||| (a <<< 25267257) ||| (b >>> 27322406) ||| (b >>> 17911725) ||| (b >>> 8287175)
def fL10 (a b : Nat) := (a <<< 1554460) ||| (a <<< 11616420) ||| (a <<< 21901969) ||| (a <<< 32414395) ||| (b >>> 31999972) ||| (b >>> 21938012) ||| (b >>> 11652463) ||| (b >>> 1140037)
def fL11 (a b : Nat) := (a <<< 9602578) ||| (a <<< 20578718) ||| (a <<< 31791743) ||| (b >>> 23951854) ||| (b >>> 12975714) ||| (b >>> 1762689)
def fL12 (a b : Nat) := (a <<< 9690605) ||| (a <<< 21387576) ||| (a <<< 33331656) ||| (b >>> 23863827) ||| (b >>> 12166856) ||| (b >>> 222776)
def fL13 (a b : Nat) := (a <<< 11971869) ||| (a <<< 24420559) ||| (b >>> 21582563) ||| (b >>> 9133873)
def fL14 (a b : Nat) := (a <<< 3572366) ||| (a <<< 16539682) ||| (a <<< 29771627) ||| (b >>> 29982066) ||| (b >>> 17014750) ||| (b >>> 3782805)
def fL15 (a b : Nat) := (a <<< 9717345) ||| (a <<< 23489300) ||| (b >>> 23837087) ||| (b >>> 10065132)
def fL16 (a b : Nat) := (a <<< 3982252) ||| (a <<< 18308713) ||| (a <<< 32917923) ||| (b >>> 29572180) ||| (b >>> 15245719) ||| (b >>> 636509)
def fL17 (a b : Nat) := (a <<< 14259146) ||| (a <<< 29444966) ||| (b >>> 19295286) ||| (b >>> 4109466)
def fL18 (a b : Nat) := (a <<< 11370263) ||| (a <<< 27147669) ||| (b >>> 22184169) ||| (b >>> 6406763)
def fL19 (a b : Nat) := (a <<< 9672112) ||| (a <<< 26056272) ||| (b >>> 23882320) ||| (b >>> 7498160)
def fL20 (a b : Nat) := (a <<< 9195125) ||| (a <<< 26201399) ||| (b >>> 24359307) ||| (b >>> 7353033)
def fL21 (a b : Nat) := (a <<< 9970118) ||| (a <<< 27614058) ||| (b >>> 23584314) ||| (b >>> 5940374)
def fL22 (a b : Nat) := (a <<< 12028291) ||| (a <<< 30325641) ||| (b >>> 21526141) ||| (b >>> 3228791)
def fL23 (a b : Nat) := (a <<< 15401228) ||| (b >>> 18153204)
def fL24 (a b : Nat) := (a <<< 813492) ||| (a <<< 20120897) ||| (b >>> 32740940) ||| (b >>> 13433535)
def fL25 (a b : Nat) := (a <<< 6218635) ||| (a <<< 26219650) ||| (b >>> 27335797) ||| (b >>> 7334782)
def fL26 (a b : Nat) := (a <<< 13019182) ||| (b >>> 20535250)
def fL27 (a b : Nat) := (a <<< 175791) ||| (a <<< 21248061) ||| (b >>> 33378641) ||| (b >>> 12306371)
def fL28 (a b : Nat) := (a <<< 9131304) ||| (a <<< 30938584) ||| (b >>> 24423128) ||| (b >>> 2615848)
def fL29 (a b : Nat) := (a <<< 19565261) ||| (b >>> 13989171)
def fL30 (a b : Nat) := (a <<< 8570015) ||| (a <<< 31511550) ||| (b >>> 24984417) ||| (b >>> 2042882)
def fL31 (a b : Nat) := (a <<< 21285298) ||| (b >>> 12269134)
def fL32 (a b : Nat) := (a <<< 11450011) ||| (b >>> 22104421)
def fL33 (a b : Nat) := (a <<< 2010033) ||| (a <<< 26524164) ||| (b >>> 31544399) ||| (b >>> 7030268)
def fL34 (a b : Nat) := (a <<< 17887932) ||| (b >>> 15666500)
def fL35 (a b : Nat) := (a <<< 9660185) ||| (b >>> 23894247)
def fL36 (a b : Nat) := (a <<< 1845363) ||| (a <<< 28002362) ||| (b >>> 31709069) ||| (b >>> 5552070)
def fL37 (a b : Nat) := (a <<< 21026806) ||| (b >>> 12527626)
def fL38 (a b : Nat) := (a <<< 14477639) ||| (b >>> 19076793)
def fL39 (a b : Nat) := (a <<< 8359397) ||| (b >>> 25195035)
def fL40 (a b : Nat) := (a <<< 2676640) ||| (a <<< 30988384) ||| (b >>> 30877792) ||| (b >>> 2566048)
def fL41 (a b : Nat) := (a <<< 26190373) ||| (b >>> 7364059)
def fL42 (a b : Nat) := (a <<< 21841671) ||| (b >>> 11712761)
def fL43 (a b : Nat) := (a <<< 17946934) ||| (b >>> 15607498)
def fL44 (a b : Nat) := (a <<< 14510842) ||| (b >>> 19043590)
def fL45 (a b : Nat) := (a <<< 11538099) ||| (b >>> 22016333)
def fL46 (a b : Nat) := (a <<< 9033433) ||| (b >>> 24520999)
def fL47 (a b : Nat) := (a <<< 7001596) ||| (b >>> 26552836)
def fL48 (a b : Nat) := (a <<< 5447364) ||| (b >>> 28107068)
def fL49 (a b : Nat) := (a <<< 4375537) ||| (b >>> 29178895)
def fL50 (a b : Nat) := (a <<< 3790939) ||| (b >>> 29763493)
def fL51 (a b : Nat) := (a <<< 3698418) ||| (b >>> 29856014)
def fL52 (a b : Nat) := (a <<< 4102846) ||| (b >>> 29451586)
def fL53 (a b : Nat) := (a <<< 5009119) ||| (b >>> 28545313)
def fL54 (a b : Nat) := (a <<< 6422157) ||| (b >>> 27132275)
def fL55 (a b : Nat) := (a <<< 8346904) ||| (b >>> 25207528)
def fL56 (a b : Nat) := (a <<< 10788328) ||| (b >>> 22766104)
def fL57 (a b : Nat) := (a <<< 13751421) ||| (b >>> 19803011)
def fL58 (a b : Nat) := (a <<< 17241199) ||| (b >>> 16313233)
def fL59 (a b : Nat) := (a <<< 21262702) ||| (b >>> 12291730)
def fL60 (a b : Nat) := (a <<< 25820994) ||| (b >>> 7733438)
def fL61 (a b : Nat) := (a <<< 30921163) ||| (b >>> 2633269)
def fL63 (a b : Nat) := (a <<< 3013889) ||| (b >>> 30540543)
def fL64 (a b : Nat) := (a <<< 9213172) ||| (b >>> 24341260)
def fL65 (a b : Nat) := (a <<< 15969740) ||| (b >>> 17584692)
def fL66 (a b : Nat) := (a <<< 23288777) ||| (b >>> 10265655)
def fL67 (a b : Nat) := (a <<< 31175491) ||| (b >>> 2378941)
def fL69 (a b : Nat) := (a <<< 6080682) ||| (b >>> 27473750)
def fL70 (a b : Nat) := (a <<< 15118470) ||| (b >>> 18435962)
def fL71 (a b : Nat) := (a <<< 24739703) ||| (b >>> 8814729)
def fL73 (a b : Nat) := (a <<< 1395253) ||| (b >>> 32159179)
def fL74 (a b : Nat) := (a <<< 12199312) ||| (b >>> 21355120)
def fL75 (a b : Nat) := (a <<< 23602800) ||| (b >>> 9951632)
def fL77 (a b : Nat) := (a <<< 2056661) ||| (b >>> 31497771)
def fL78 (a b : Nat) := (a <<< 14675159) ||| (b >>> 18879273)
def fL79 (a b : Nat) := (a <<< 27909286) ||| (b >>> 5645146)
def fL81 (a b : Nat) := (a <<< 8210058) ||| (b >>> 25344374)
def fL82 (a b : Nat) := (a <<< 22691811) ||| (b >>> 10862621)
def fL84 (a b : Nat) := (a <<< 4251177) ||| (b >>> 29303255)
def fL85 (a b : Nat) := (a <<< 20002540) ||| (b >>> 13551892)
def fL87 (a b : Nat) := (a <<< 2842580) ||| (b >>> 30711852)
def fL88 (a b : Nat) := (a <<< 19885729) ||| (b >>> 13668703)
def fL90 (a b : Nat) := (a <<< 4028715) ||| (b >>> 29525717)
def fL91 (a b : Nat) := (a <<< 22386018) ||| (b >>> 11168414)
def fL93 (a b : Nat) := (a <<< 7854414) ||| (b >>> 25700018)
def fL94 (a b : Nat) := (a <<< 27548431) ||| (b >>> 6006001)
def fL96 (a b : Nat) := (a <<< 14364893) ||| (b >>> 19189539)
def fL98 (a b : Nat) := (a <<< 1863944) ||| (b >>> 31690488)
def fL99 (a b : Nat) := (a <<< 23605752) ||| (b >>> 9948680)
def fL101 (a b : Nat) := (a <<< 12487213) ||| (b >>> 21067219)
def fL103 (a b : Nat) := (a <<< 2068543) ||| (b >>> 31485889)
def fL104 (a b : Nat) := (a <<< 25909982) ||| (b >>> 7644450)
def fL106 (a b : Nat) := (a <<< 16908498) ||| (b >>> 16645934)
def fL108 (a b : Nat) := (a <<< 8624379) ||| (b >>> 24930053)
def fL110 (a b : Nat) := (a <<< 1063505) ||| (b >>> 32490927)
def fL111 (a b : Nat) := (a <<< 27786212) ||| (b >>> 5768220)
def fL113 (a b : Nat) := (a <<< 21689564) ||| (b >>> 11864868)
def fL115 (a b : Nat) := (a <<< 16333945) ||| (b >>> 17220487)
def fL117 (a b : Nat) := (a <<< 11725331) ||| (b >>> 21829101)
def fL119 (a b : Nat) := (a <<< 7869722) ||| (b >>> 25684710)
def fL121 (a b : Nat) := (a <<< 4773142) ||| (b >>> 28781290)
def fL123 (a b : Nat) := (a <<< 2441639) ||| (b >>> 31112793)
def fL125 (a b : Nat) := (a <<< 881285) ||| (b >>> 32673147)
def fL127 (a b : Nat) := (a <<< 98176) ||| (b >>> 33456256)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL0 : Nat := (show Entry (keep (fL0 wK0 0)) from by
  dsimp [fL0,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL1 : Nat := (show Entry (keep (fL0 wK1 wK0 ||| fL1 wK0 0)) from by
  dsimp [fL0,fL1,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL2 : Nat := (show Entry (keep (fL0 wK2 wK1 ||| fL1 wK1 wK0 ||| fL2 wK0 0)) from by
  dsimp [fL0,fL1,fL2,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL3 : Nat := (show Entry (keep (fL0 wK3 wK2 ||| fL1 wK2 wK1 ||| fL2 wK1 wK0 ||| fL3 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL3,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL4 : Nat := (show Entry (keep (fL0 wK4 wK3 ||| fL1 wK3 wK2 ||| fL2 wK2 wK1 ||| fL3 wK1 wK0 ||| fL4 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL3,fL4,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL5 : Nat := (show Entry (keep (fL0 wK5 wK4 ||| fL1 wK4 wK3 ||| fL2 wK3 wK2 ||| fL3 wK2 wK1 ||| fL4 wK1 wK0 ||| fL5 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL3,fL4,fL5,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL6 : Nat := (show Entry (keep (fL0 wK6 wK5 ||| fL1 wK5 wK4 ||| fL2 wK4 wK3 ||| fL3 wK3 wK2 ||| fL4 wK2 wK1 ||| fL5 wK1 wK0 ||| fL6 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL3,fL4,fL5,fL6,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL7 : Nat := (show Entry (keep (fL0 wK7 wK6 ||| fL1 wK6 wK5 ||| fL2 wK5 wK4 ||| fL3 wK4 wK3 ||| fL4 wK3 wK2 ||| fL5 wK2 wK1 ||| fL6 wK1 wK0 ||| fL7 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL3,fL4,fL5,fL6,fL7,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL8 : Nat := (show Entry (keep (fL0 wK8 wK7 ||| fL1 wK7 wK6 ||| fL2 wK6 wK5 ||| fL3 wK5 wK4 ||| fL4 wK4 wK3 ||| fL5 wK3 wK2 ||| fL6 wK2 wK1 ||| fL7 wK1 wK0 ||| fL8 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL3,fL4,fL5,fL6,fL7,fL8,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL9 : Nat := (show Entry (keep (fL0 wK9 wK8 ||| fL1 wK8 wK7 ||| fL2 wK7 wK6 ||| fL3 wK6 wK5 ||| fL4 wK5 wK4 ||| fL5 wK4 wK3 ||| fL6 wK3 wK2 ||| fL7 wK2 wK1 ||| fL8 wK1 wK0 ||| fL9 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL3,fL4,fL5,fL6,fL7,fL8,fL9,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL10 : Nat := (show Entry (keep (fL0 0 wK9 ||| fL1 wK9 wK8 ||| fL2 wK8 wK7 ||| fL3 wK7 wK6 ||| fL4 wK6 wK5 ||| fL5 wK5 wK4 ||| fL6 wK4 wK3 ||| fL7 wK3 wK2 ||| fL8 wK2 wK1 ||| fL9 wK1 wK0 ||| fL10 wK0 0)) from by
  dsimp [fL0,fL1,fL10,fL2,fL3,fL4,fL5,fL6,fL7,fL8,fL9,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL11 : Nat := (show Entry (keep (fL1 0 wK9 ||| fL2 wK9 wK8 ||| fL3 wK8 wK7 ||| fL4 wK7 wK6 ||| fL5 wK6 wK5 ||| fL6 wK5 wK4 ||| fL7 wK4 wK3 ||| fL8 wK3 wK2 ||| fL9 wK2 wK1 ||| fL10 wK1 wK0 ||| fL11 wK0 0)) from by
  dsimp [fL1,fL10,fL11,fL2,fL3,fL4,fL5,fL6,fL7,fL8,fL9,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL12 : Nat := (show Entry (keep (fL2 0 wK9 ||| fL3 wK9 wK8 ||| fL4 wK8 wK7 ||| fL5 wK7 wK6 ||| fL6 wK6 wK5 ||| fL7 wK5 wK4 ||| fL8 wK4 wK3 ||| fL9 wK3 wK2 ||| fL10 wK2 wK1 ||| fL11 wK1 wK0 ||| fL12 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL2,fL3,fL4,fL5,fL6,fL7,fL8,fL9,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL13 : Nat := (show Entry (keep (fL3 0 wK9 ||| fL4 wK9 wK8 ||| fL5 wK8 wK7 ||| fL6 wK7 wK6 ||| fL7 wK6 wK5 ||| fL8 wK5 wK4 ||| fL9 wK4 wK3 ||| fL10 wK3 wK2 ||| fL11 wK2 wK1 ||| fL12 wK1 wK0 ||| fL13 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL3,fL4,fL5,fL6,fL7,fL8,fL9,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL14 : Nat := (show Entry (keep (fL4 0 wK9 ||| fL5 wK9 wK8 ||| fL6 wK8 wK7 ||| fL7 wK7 wK6 ||| fL8 wK6 wK5 ||| fL9 wK5 wK4 ||| fL10 wK4 wK3 ||| fL11 wK3 wK2 ||| fL12 wK2 wK1 ||| fL13 wK1 wK0 ||| fL14 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL4,fL5,fL6,fL7,fL8,fL9,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL15 : Nat := (show Entry (keep (fL5 0 wK9 ||| fL6 wK9 wK8 ||| fL7 wK8 wK7 ||| fL8 wK7 wK6 ||| fL9 wK6 wK5 ||| fL10 wK5 wK4 ||| fL11 wK4 wK3 ||| fL12 wK3 wK2 ||| fL13 wK2 wK1 ||| fL14 wK1 wK0 ||| fL15 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL15,fL5,fL6,fL7,fL8,fL9,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL16 : Nat := (show Entry (keep (fL6 0 wK9 ||| fL7 wK9 wK8 ||| fL8 wK8 wK7 ||| fL9 wK7 wK6 ||| fL10 wK6 wK5 ||| fL11 wK5 wK4 ||| fL12 wK4 wK3 ||| fL13 wK3 wK2 ||| fL14 wK2 wK1 ||| fL15 wK1 wK0 ||| fL16 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL6,fL7,fL8,fL9,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL17 : Nat := (show Entry (keep (fL7 0 wK9 ||| fL8 wK9 wK8 ||| fL9 wK8 wK7 ||| fL10 wK7 wK6 ||| fL11 wK6 wK5 ||| fL12 wK5 wK4 ||| fL13 wK4 wK3 ||| fL14 wK3 wK2 ||| fL15 wK2 wK1 ||| fL16 wK1 wK0 ||| fL17 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL7,fL8,fL9,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL18 : Nat := (show Entry (keep (fL8 0 wK9 ||| fL9 wK9 wK8 ||| fL10 wK8 wK7 ||| fL11 wK7 wK6 ||| fL12 wK6 wK5 ||| fL13 wK5 wK4 ||| fL14 wK4 wK3 ||| fL15 wK3 wK2 ||| fL16 wK2 wK1 ||| fL17 wK1 wK0 ||| fL18 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL8,fL9,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL19 : Nat := (show Entry (keep (fL9 0 wK9 ||| fL10 wK9 wK8 ||| fL11 wK8 wK7 ||| fL12 wK7 wK6 ||| fL13 wK6 wK5 ||| fL14 wK5 wK4 ||| fL15 wK4 wK3 ||| fL16 wK3 wK2 ||| fL17 wK2 wK1 ||| fL18 wK1 wK0 ||| fL19 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL9,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL20 : Nat := (show Entry (keep (fL10 0 wK9 ||| fL11 wK9 wK8 ||| fL12 wK8 wK7 ||| fL13 wK7 wK6 ||| fL14 wK6 wK5 ||| fL15 wK5 wK4 ||| fL16 wK4 wK3 ||| fL17 wK3 wK2 ||| fL18 wK2 wK1 ||| fL19 wK1 wK0 ||| fL20 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL21 : Nat := (show Entry (keep (fL11 0 wK9 ||| fL12 wK9 wK8 ||| fL13 wK8 wK7 ||| fL14 wK7 wK6 ||| fL15 wK6 wK5 ||| fL16 wK5 wK4 ||| fL17 wK4 wK3 ||| fL18 wK3 wK2 ||| fL19 wK2 wK1 ||| fL20 wK1 wK0 ||| fL21 wK0 0)) from by
  dsimp [fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL22 : Nat := (show Entry (keep (fL12 0 wK9 ||| fL13 wK9 wK8 ||| fL14 wK8 wK7 ||| fL15 wK7 wK6 ||| fL16 wK6 wK5 ||| fL17 wK5 wK4 ||| fL18 wK4 wK3 ||| fL19 wK3 wK2 ||| fL20 wK2 wK1 ||| fL21 wK1 wK0 ||| fL22 wK0 0)) from by
  dsimp [fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL23 : Nat := (show Entry (keep (fL13 0 wK9 ||| fL14 wK9 wK8 ||| fL15 wK8 wK7 ||| fL16 wK7 wK6 ||| fL17 wK6 wK5 ||| fL18 wK5 wK4 ||| fL19 wK4 wK3 ||| fL20 wK3 wK2 ||| fL21 wK2 wK1 ||| fL22 wK1 wK0 ||| fL23 wK0 0)) from by
  dsimp [fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL24 : Nat := (show Entry (keep (fL14 0 wK9 ||| fL15 wK9 wK8 ||| fL16 wK8 wK7 ||| fL17 wK7 wK6 ||| fL18 wK6 wK5 ||| fL19 wK5 wK4 ||| fL20 wK4 wK3 ||| fL21 wK3 wK2 ||| fL22 wK2 wK1 ||| fL23 wK1 wK0 ||| fL24 wK0 0)) from by
  dsimp [fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL25 : Nat := (show Entry (keep (fL15 0 wK9 ||| fL16 wK9 wK8 ||| fL17 wK8 wK7 ||| fL18 wK7 wK6 ||| fL19 wK6 wK5 ||| fL20 wK5 wK4 ||| fL21 wK4 wK3 ||| fL22 wK3 wK2 ||| fL23 wK2 wK1 ||| fL24 wK1 wK0 ||| fL25 wK0 0)) from by
  dsimp [fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL26 : Nat := (show Entry (keep (fL16 0 wK9 ||| fL17 wK9 wK8 ||| fL18 wK8 wK7 ||| fL19 wK7 wK6 ||| fL20 wK6 wK5 ||| fL21 wK5 wK4 ||| fL22 wK4 wK3 ||| fL23 wK3 wK2 ||| fL24 wK2 wK1 ||| fL25 wK1 wK0 ||| fL26 wK0 0)) from by
  dsimp [fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL27 : Nat := (show Entry (keep (fL17 0 wK9 ||| fL18 wK9 wK8 ||| fL19 wK8 wK7 ||| fL20 wK7 wK6 ||| fL21 wK6 wK5 ||| fL22 wK5 wK4 ||| fL23 wK4 wK3 ||| fL24 wK3 wK2 ||| fL25 wK2 wK1 ||| fL26 wK1 wK0 ||| fL27 wK0 0)) from by
  dsimp [fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL28 : Nat := (show Entry (keep (fL18 0 wK9 ||| fL19 wK9 wK8 ||| fL20 wK8 wK7 ||| fL21 wK7 wK6 ||| fL22 wK6 wK5 ||| fL23 wK5 wK4 ||| fL24 wK4 wK3 ||| fL25 wK3 wK2 ||| fL26 wK2 wK1 ||| fL27 wK1 wK0 ||| fL28 wK0 0)) from by
  dsimp [fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL29 : Nat := (show Entry (keep (fL19 0 wK9 ||| fL20 wK9 wK8 ||| fL21 wK8 wK7 ||| fL22 wK7 wK6 ||| fL23 wK6 wK5 ||| fL24 wK5 wK4 ||| fL25 wK4 wK3 ||| fL26 wK3 wK2 ||| fL27 wK2 wK1 ||| fL28 wK1 wK0 ||| fL29 wK0 0)) from by
  dsimp [fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL30 : Nat := (show Entry (keep (fL20 0 wK9 ||| fL21 wK9 wK8 ||| fL22 wK8 wK7 ||| fL23 wK7 wK6 ||| fL24 wK6 wK5 ||| fL25 wK5 wK4 ||| fL26 wK4 wK3 ||| fL27 wK3 wK2 ||| fL28 wK2 wK1 ||| fL29 wK1 wK0 ||| fL30 wK0 0)) from by
  dsimp [fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL31 : Nat := (show Entry (keep (fL21 0 wK9 ||| fL22 wK9 wK8 ||| fL23 wK8 wK7 ||| fL24 wK7 wK6 ||| fL25 wK6 wK5 ||| fL26 wK5 wK4 ||| fL27 wK4 wK3 ||| fL28 wK3 wK2 ||| fL29 wK2 wK1 ||| fL30 wK1 wK0 ||| fL31 wK0 0)) from by
  dsimp [fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL32 : Nat := (show Entry (keep (fL0 wK32 0 ||| fL22 0 wK9 ||| fL23 wK9 wK8 ||| fL24 wK8 wK7 ||| fL25 wK7 wK6 ||| fL26 wK6 wK5 ||| fL27 wK5 wK4 ||| fL28 wK4 wK3 ||| fL29 wK3 wK2 ||| fL30 wK2 wK1 ||| fL31 wK1 wK0 ||| fL32 wK0 0)) from by
  dsimp [fL0,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL33 : Nat := (show Entry (keep (fL0 wK33 wK32 ||| fL1 wK32 0 ||| fL24 wK9 wK8 ||| fL25 wK8 wK7 ||| fL26 wK7 wK6 ||| fL27 wK6 wK5 ||| fL28 wK5 wK4 ||| fL29 wK4 wK3 ||| fL30 wK3 wK2 ||| fL31 wK2 wK1 ||| fL32 wK1 wK0 ||| fL33 wK0 0)) from by
  dsimp [fL0,fL1,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,fL33,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL34 : Nat := (show Entry (keep (fL0 wK34 wK33 ||| fL1 wK33 wK32 ||| fL2 wK32 0 ||| fL24 0 wK9 ||| fL25 wK9 wK8 ||| fL26 wK8 wK7 ||| fL27 wK7 wK6 ||| fL28 wK6 wK5 ||| fL29 wK5 wK4 ||| fL30 wK4 wK3 ||| fL31 wK3 wK2 ||| fL32 wK2 wK1 ||| fL33 wK1 wK0 ||| fL34 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,fL33,fL34,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL35 : Nat := (show Entry (keep (fL0 wK35 wK34 ||| fL1 wK34 wK33 ||| fL2 wK33 wK32 ||| fL3 wK32 0 ||| fL25 0 wK9 ||| fL26 wK9 wK8 ||| fL27 wK8 wK7 ||| fL28 wK7 wK6 ||| fL29 wK6 wK5 ||| fL30 wK5 wK4 ||| fL31 wK4 wK3 ||| fL32 wK3 wK2 ||| fL33 wK2 wK1 ||| fL34 wK1 wK0 ||| fL35 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL25,fL26,fL27,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL36 : Nat := (show Entry (keep (fL0 wK36 wK35 ||| fL1 wK35 wK34 ||| fL2 wK34 wK33 ||| fL3 wK33 wK32 ||| fL4 wK32 0 ||| fL27 wK9 wK8 ||| fL28 wK8 wK7 ||| fL29 wK7 wK6 ||| fL30 wK6 wK5 ||| fL31 wK5 wK4 ||| fL32 wK4 wK3 ||| fL33 wK3 wK2 ||| fL34 wK2 wK1 ||| fL35 wK1 wK0 ||| fL36 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL27,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL4,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL37 : Nat := (show Entry (keep (fL0 wK37 wK36 ||| fL1 wK36 wK35 ||| fL2 wK35 wK34 ||| fL3 wK34 wK33 ||| fL4 wK33 wK32 ||| fL5 wK32 0 ||| fL27 0 wK9 ||| fL28 wK9 wK8 ||| fL29 wK8 wK7 ||| fL30 wK7 wK6 ||| fL31 wK6 wK5 ||| fL32 wK5 wK4 ||| fL33 wK4 wK3 ||| fL34 wK3 wK2 ||| fL35 wK2 wK1 ||| fL36 wK1 wK0 ||| fL37 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL27,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL4,fL5,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL38 : Nat := (show Entry (keep (fL0 wK38 wK37 ||| fL1 wK37 wK36 ||| fL2 wK36 wK35 ||| fL3 wK35 wK34 ||| fL4 wK34 wK33 ||| fL5 wK33 wK32 ||| fL6 wK32 0 ||| fL28 0 wK9 ||| fL29 wK9 wK8 ||| fL30 wK8 wK7 ||| fL31 wK7 wK6 ||| fL32 wK6 wK5 ||| fL33 wK5 wK4 ||| fL34 wK4 wK3 ||| fL35 wK3 wK2 ||| fL36 wK2 wK1 ||| fL37 wK1 wK0 ||| fL38 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL4,fL5,fL6,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL39 : Nat := (show Entry (keep (fL0 wK39 wK38 ||| fL1 wK38 wK37 ||| fL2 wK37 wK36 ||| fL3 wK36 wK35 ||| fL4 wK35 wK34 ||| fL5 wK34 wK33 ||| fL6 wK33 wK32 ||| fL7 wK32 0 ||| fL29 0 wK9 ||| fL30 wK9 wK8 ||| fL31 wK8 wK7 ||| fL32 wK7 wK6 ||| fL33 wK6 wK5 ||| fL34 wK5 wK4 ||| fL35 wK4 wK3 ||| fL36 wK3 wK2 ||| fL37 wK2 wK1 ||| fL38 wK1 wK0 ||| fL39 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL5,fL6,fL7,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL40 : Nat := (show Entry (keep (fL0 wK40 wK39 ||| fL1 wK39 wK38 ||| fL2 wK38 wK37 ||| fL3 wK37 wK36 ||| fL4 wK36 wK35 ||| fL5 wK35 wK34 ||| fL6 wK34 wK33 ||| fL7 wK33 wK32 ||| fL8 wK32 0 ||| fL30 0 wK9 ||| fL31 wK9 wK8 ||| fL32 wK8 wK7 ||| fL33 wK7 wK6 ||| fL34 wK6 wK5 ||| fL35 wK5 wK4 ||| fL36 wK4 wK3 ||| fL37 wK3 wK2 ||| fL38 wK2 wK1 ||| fL39 wK1 wK0 ||| fL40 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL5,fL6,fL7,fL8,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL41 : Nat := (show Entry (keep (fL0 wK41 wK40 ||| fL1 wK40 wK39 ||| fL2 wK39 wK38 ||| fL3 wK38 wK37 ||| fL4 wK37 wK36 ||| fL5 wK36 wK35 ||| fL6 wK35 wK34 ||| fL7 wK34 wK33 ||| fL8 wK33 wK32 ||| fL9 wK32 0 ||| fL31 0 wK9 ||| fL32 wK9 wK8 ||| fL33 wK8 wK7 ||| fL34 wK7 wK6 ||| fL35 wK6 wK5 ||| fL36 wK5 wK4 ||| fL37 wK4 wK3 ||| fL38 wK3 wK2 ||| fL39 wK2 wK1 ||| fL40 wK1 wK0 ||| fL41 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL3,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL5,fL6,fL7,fL8,fL9,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL42 : Nat := (show Entry (keep (fL0 0 wK41 ||| fL1 wK41 wK40 ||| fL2 wK40 wK39 ||| fL3 wK39 wK38 ||| fL4 wK38 wK37 ||| fL5 wK37 wK36 ||| fL6 wK36 wK35 ||| fL7 wK35 wK34 ||| fL8 wK34 wK33 ||| fL9 wK33 wK32 ||| fL10 wK32 0 ||| fL33 wK9 wK8 ||| fL34 wK8 wK7 ||| fL35 wK7 wK6 ||| fL36 wK6 wK5 ||| fL37 wK5 wK4 ||| fL38 wK4 wK3 ||| fL39 wK3 wK2 ||| fL40 wK2 wK1 ||| fL41 wK1 wK0 ||| fL42 wK0 0)) from by
  dsimp [fL0,fL1,fL10,fL2,fL3,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL5,fL6,fL7,fL8,fL9,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL43 : Nat := (show Entry (keep (fL1 0 wK41 ||| fL2 wK41 wK40 ||| fL3 wK40 wK39 ||| fL4 wK39 wK38 ||| fL5 wK38 wK37 ||| fL6 wK37 wK36 ||| fL7 wK36 wK35 ||| fL8 wK35 wK34 ||| fL9 wK34 wK33 ||| fL10 wK33 wK32 ||| fL11 wK32 0 ||| fL33 0 wK9 ||| fL34 wK9 wK8 ||| fL35 wK8 wK7 ||| fL36 wK7 wK6 ||| fL37 wK6 wK5 ||| fL38 wK5 wK4 ||| fL39 wK4 wK3 ||| fL40 wK3 wK2 ||| fL41 wK2 wK1 ||| fL42 wK1 wK0 ||| fL43 wK0 0)) from by
  dsimp [fL1,fL10,fL11,fL2,fL3,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL5,fL6,fL7,fL8,fL9,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL44 : Nat := (show Entry (keep (fL2 0 wK41 ||| fL3 wK41 wK40 ||| fL4 wK40 wK39 ||| fL5 wK39 wK38 ||| fL6 wK38 wK37 ||| fL7 wK37 wK36 ||| fL8 wK36 wK35 ||| fL9 wK35 wK34 ||| fL10 wK34 wK33 ||| fL11 wK33 wK32 ||| fL12 wK32 0 ||| fL34 0 wK9 ||| fL35 wK9 wK8 ||| fL36 wK8 wK7 ||| fL37 wK7 wK6 ||| fL38 wK6 wK5 ||| fL39 wK5 wK4 ||| fL40 wK4 wK3 ||| fL41 wK3 wK2 ||| fL42 wK2 wK1 ||| fL43 wK1 wK0 ||| fL44 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL2,fL3,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL44,fL5,fL6,fL7,fL8,fL9,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL45 : Nat := (show Entry (keep (fL3 0 wK41 ||| fL4 wK41 wK40 ||| fL5 wK40 wK39 ||| fL6 wK39 wK38 ||| fL7 wK38 wK37 ||| fL8 wK37 wK36 ||| fL9 wK36 wK35 ||| fL10 wK35 wK34 ||| fL11 wK34 wK33 ||| fL12 wK33 wK32 ||| fL13 wK32 0 ||| fL36 wK9 wK8 ||| fL37 wK8 wK7 ||| fL38 wK7 wK6 ||| fL39 wK6 wK5 ||| fL40 wK5 wK4 ||| fL41 wK4 wK3 ||| fL42 wK3 wK2 ||| fL43 wK2 wK1 ||| fL44 wK1 wK0 ||| fL45 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL3,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL44,fL45,fL5,fL6,fL7,fL8,fL9,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL46 : Nat := (show Entry (keep (fL4 0 wK41 ||| fL5 wK41 wK40 ||| fL6 wK40 wK39 ||| fL7 wK39 wK38 ||| fL8 wK38 wK37 ||| fL9 wK37 wK36 ||| fL10 wK36 wK35 ||| fL11 wK35 wK34 ||| fL12 wK34 wK33 ||| fL13 wK33 wK32 ||| fL14 wK32 0 ||| fL36 0 wK9 ||| fL37 wK9 wK8 ||| fL38 wK8 wK7 ||| fL39 wK7 wK6 ||| fL40 wK6 wK5 ||| fL41 wK5 wK4 ||| fL42 wK4 wK3 ||| fL43 wK3 wK2 ||| fL44 wK2 wK1 ||| fL45 wK1 wK0 ||| fL46 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL5,fL6,fL7,fL8,fL9,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL47 : Nat := (show Entry (keep (fL5 0 wK41 ||| fL6 wK41 wK40 ||| fL7 wK40 wK39 ||| fL8 wK39 wK38 ||| fL9 wK38 wK37 ||| fL10 wK37 wK36 ||| fL11 wK36 wK35 ||| fL12 wK35 wK34 ||| fL13 wK34 wK33 ||| fL14 wK33 wK32 ||| fL15 wK32 0 ||| fL37 0 wK9 ||| fL38 wK9 wK8 ||| fL39 wK8 wK7 ||| fL40 wK7 wK6 ||| fL41 wK6 wK5 ||| fL42 wK5 wK4 ||| fL43 wK4 wK3 ||| fL44 wK3 wK2 ||| fL45 wK2 wK1 ||| fL46 wK1 wK0 ||| fL47 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL15,fL37,fL38,fL39,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL5,fL6,fL7,fL8,fL9,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL48 : Nat := (show Entry (keep (fL6 0 wK41 ||| fL7 wK41 wK40 ||| fL8 wK40 wK39 ||| fL9 wK39 wK38 ||| fL10 wK38 wK37 ||| fL11 wK37 wK36 ||| fL12 wK36 wK35 ||| fL13 wK35 wK34 ||| fL14 wK34 wK33 ||| fL15 wK33 wK32 ||| fL16 wK32 0 ||| fL39 wK9 wK8 ||| fL40 wK8 wK7 ||| fL41 wK7 wK6 ||| fL42 wK6 wK5 ||| fL43 wK5 wK4 ||| fL44 wK4 wK3 ||| fL45 wK3 wK2 ||| fL46 wK2 wK1 ||| fL47 wK1 wK0 ||| fL48 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL39,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL6,fL7,fL8,fL9,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL49 : Nat := (show Entry (keep (fL7 0 wK41 ||| fL8 wK41 wK40 ||| fL9 wK40 wK39 ||| fL10 wK39 wK38 ||| fL11 wK38 wK37 ||| fL12 wK37 wK36 ||| fL13 wK36 wK35 ||| fL14 wK35 wK34 ||| fL15 wK34 wK33 ||| fL16 wK33 wK32 ||| fL17 wK32 0 ||| fL40 wK9 wK8 ||| fL41 wK8 wK7 ||| fL42 wK7 wK6 ||| fL43 wK6 wK5 ||| fL44 wK5 wK4 ||| fL45 wK4 wK3 ||| fL46 wK3 wK2 ||| fL47 wK2 wK1 ||| fL48 wK1 wK0 ||| fL49 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL7,fL8,fL9,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL50 : Nat := (show Entry (keep (fL8 0 wK41 ||| fL9 wK41 wK40 ||| fL10 wK40 wK39 ||| fL11 wK39 wK38 ||| fL12 wK38 wK37 ||| fL13 wK37 wK36 ||| fL14 wK36 wK35 ||| fL15 wK35 wK34 ||| fL16 wK34 wK33 ||| fL17 wK33 wK32 ||| fL18 wK32 0 ||| fL40 0 wK9 ||| fL41 wK9 wK8 ||| fL42 wK8 wK7 ||| fL43 wK7 wK6 ||| fL44 wK6 wK5 ||| fL45 wK5 wK4 ||| fL46 wK4 wK3 ||| fL47 wK3 wK2 ||| fL48 wK2 wK1 ||| fL49 wK1 wK0 ||| fL50 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL8,fL9,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL51 : Nat := (show Entry (keep (fL9 0 wK41 ||| fL10 wK41 wK40 ||| fL11 wK40 wK39 ||| fL12 wK39 wK38 ||| fL13 wK38 wK37 ||| fL14 wK37 wK36 ||| fL15 wK36 wK35 ||| fL16 wK35 wK34 ||| fL17 wK34 wK33 ||| fL18 wK33 wK32 ||| fL19 wK32 0 ||| fL41 0 wK9 ||| fL42 wK9 wK8 ||| fL43 wK8 wK7 ||| fL44 wK7 wK6 ||| fL45 wK6 wK5 ||| fL46 wK5 wK4 ||| fL47 wK4 wK3 ||| fL48 wK3 wK2 ||| fL49 wK2 wK1 ||| fL50 wK1 wK0 ||| fL51 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL9,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL52 : Nat := (show Entry (keep (fL10 0 wK41 ||| fL11 wK41 wK40 ||| fL12 wK40 wK39 ||| fL13 wK39 wK38 ||| fL14 wK38 wK37 ||| fL15 wK37 wK36 ||| fL16 wK36 wK35 ||| fL17 wK35 wK34 ||| fL18 wK34 wK33 ||| fL19 wK33 wK32 ||| fL20 wK32 0 ||| fL42 0 wK9 ||| fL43 wK9 wK8 ||| fL44 wK8 wK7 ||| fL45 wK7 wK6 ||| fL46 wK6 wK5 ||| fL47 wK5 wK4 ||| fL48 wK4 wK3 ||| fL49 wK3 wK2 ||| fL50 wK2 wK1 ||| fL51 wK1 wK0 ||| fL52 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL53 : Nat := (show Entry (keep (fL11 0 wK41 ||| fL12 wK41 wK40 ||| fL13 wK40 wK39 ||| fL14 wK39 wK38 ||| fL15 wK38 wK37 ||| fL16 wK37 wK36 ||| fL17 wK36 wK35 ||| fL18 wK35 wK34 ||| fL19 wK34 wK33 ||| fL20 wK33 wK32 ||| fL21 wK32 0 ||| fL43 0 wK9 ||| fL44 wK9 wK8 ||| fL45 wK8 wK7 ||| fL46 wK7 wK6 ||| fL47 wK6 wK5 ||| fL48 wK5 wK4 ||| fL49 wK4 wK3 ||| fL50 wK3 wK2 ||| fL51 wK2 wK1 ||| fL52 wK1 wK0 ||| fL53 wK0 0)) from by
  dsimp [fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL54 : Nat := (show Entry (keep (fL12 0 wK41 ||| fL13 wK41 wK40 ||| fL14 wK40 wK39 ||| fL15 wK39 wK38 ||| fL16 wK38 wK37 ||| fL17 wK37 wK36 ||| fL18 wK36 wK35 ||| fL19 wK35 wK34 ||| fL20 wK34 wK33 ||| fL21 wK33 wK32 ||| fL22 wK32 0 ||| fL45 wK9 wK8 ||| fL46 wK8 wK7 ||| fL47 wK7 wK6 ||| fL48 wK6 wK5 ||| fL49 wK5 wK4 ||| fL50 wK4 wK3 ||| fL51 wK3 wK2 ||| fL52 wK2 wK1 ||| fL53 wK1 wK0 ||| fL54 wK0 0)) from by
  dsimp [fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL55 : Nat := (show Entry (keep (fL13 0 wK41 ||| fL14 wK41 wK40 ||| fL15 wK40 wK39 ||| fL16 wK39 wK38 ||| fL17 wK38 wK37 ||| fL18 wK37 wK36 ||| fL19 wK36 wK35 ||| fL20 wK35 wK34 ||| fL21 wK34 wK33 ||| fL22 wK33 wK32 ||| fL23 wK32 0 ||| fL46 wK9 wK8 ||| fL47 wK8 wK7 ||| fL48 wK7 wK6 ||| fL49 wK6 wK5 ||| fL50 wK5 wK4 ||| fL51 wK4 wK3 ||| fL52 wK3 wK2 ||| fL53 wK2 wK1 ||| fL54 wK1 wK0 ||| fL55 wK0 0)) from by
  dsimp [fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL56 : Nat := (show Entry (keep (fL14 0 wK41 ||| fL15 wK41 wK40 ||| fL16 wK40 wK39 ||| fL17 wK39 wK38 ||| fL18 wK38 wK37 ||| fL19 wK37 wK36 ||| fL20 wK36 wK35 ||| fL21 wK35 wK34 ||| fL22 wK34 wK33 ||| fL23 wK33 wK32 ||| fL24 wK32 0 ||| fL47 wK9 wK8 ||| fL48 wK8 wK7 ||| fL49 wK7 wK6 ||| fL50 wK6 wK5 ||| fL51 wK5 wK4 ||| fL52 wK4 wK3 ||| fL53 wK3 wK2 ||| fL54 wK2 wK1 ||| fL55 wK1 wK0 ||| fL56 wK0 0)) from by
  dsimp [fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL57 : Nat := (show Entry (keep (fL15 0 wK41 ||| fL16 wK41 wK40 ||| fL17 wK40 wK39 ||| fL18 wK39 wK38 ||| fL19 wK38 wK37 ||| fL20 wK37 wK36 ||| fL21 wK36 wK35 ||| fL22 wK35 wK34 ||| fL23 wK34 wK33 ||| fL24 wK33 wK32 ||| fL25 wK32 0 ||| fL48 wK9 wK8 ||| fL49 wK8 wK7 ||| fL50 wK7 wK6 ||| fL51 wK6 wK5 ||| fL52 wK5 wK4 ||| fL53 wK4 wK3 ||| fL54 wK3 wK2 ||| fL55 wK2 wK1 ||| fL56 wK1 wK0 ||| fL57 wK0 0)) from by
  dsimp [fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL58 : Nat := (show Entry (keep (fL16 0 wK41 ||| fL17 wK41 wK40 ||| fL18 wK40 wK39 ||| fL19 wK39 wK38 ||| fL20 wK38 wK37 ||| fL21 wK37 wK36 ||| fL22 wK36 wK35 ||| fL23 wK35 wK34 ||| fL24 wK34 wK33 ||| fL25 wK33 wK32 ||| fL26 wK32 0 ||| fL49 wK9 wK8 ||| fL50 wK8 wK7 ||| fL51 wK7 wK6 ||| fL52 wK6 wK5 ||| fL53 wK5 wK4 ||| fL54 wK4 wK3 ||| fL55 wK3 wK2 ||| fL56 wK2 wK1 ||| fL57 wK1 wK0 ||| fL58 wK0 0)) from by
  dsimp [fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL59 : Nat := (show Entry (keep (fL17 0 wK41 ||| fL18 wK41 wK40 ||| fL19 wK40 wK39 ||| fL20 wK39 wK38 ||| fL21 wK38 wK37 ||| fL22 wK37 wK36 ||| fL23 wK36 wK35 ||| fL24 wK35 wK34 ||| fL25 wK34 wK33 ||| fL26 wK33 wK32 ||| fL27 wK32 0 ||| fL50 wK9 wK8 ||| fL51 wK8 wK7 ||| fL52 wK7 wK6 ||| fL53 wK6 wK5 ||| fL54 wK5 wK4 ||| fL55 wK4 wK3 ||| fL56 wK3 wK2 ||| fL57 wK2 wK1 ||| fL58 wK1 wK0 ||| fL59 wK0 0)) from by
  dsimp [fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL60 : Nat := (show Entry (keep (fL18 0 wK41 ||| fL19 wK41 wK40 ||| fL20 wK40 wK39 ||| fL21 wK39 wK38 ||| fL22 wK38 wK37 ||| fL23 wK37 wK36 ||| fL24 wK36 wK35 ||| fL25 wK35 wK34 ||| fL26 wK34 wK33 ||| fL27 wK33 wK32 ||| fL28 wK32 0 ||| fL51 wK9 wK8 ||| fL52 wK8 wK7 ||| fL53 wK7 wK6 ||| fL54 wK6 wK5 ||| fL55 wK5 wK4 ||| fL56 wK4 wK3 ||| fL57 wK3 wK2 ||| fL58 wK2 wK1 ||| fL59 wK1 wK0 ||| fL60 wK0 0)) from by
  dsimp [fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL61 : Nat := (show Entry (keep (fL19 0 wK41 ||| fL20 wK41 wK40 ||| fL21 wK40 wK39 ||| fL22 wK39 wK38 ||| fL23 wK38 wK37 ||| fL24 wK37 wK36 ||| fL25 wK36 wK35 ||| fL26 wK35 wK34 ||| fL27 wK34 wK33 ||| fL28 wK33 wK32 ||| fL29 wK32 0 ||| fL52 wK9 wK8 ||| fL53 wK8 wK7 ||| fL54 wK7 wK6 ||| fL55 wK6 wK5 ||| fL56 wK5 wK4 ||| fL57 wK4 wK3 ||| fL58 wK3 wK2 ||| fL59 wK2 wK1 ||| fL60 wK1 wK0 ||| fL61 wK0 0)) from by
  dsimp [fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL62 : Nat := (show Entry (keep (fL20 0 wK41 ||| fL21 wK41 wK40 ||| fL22 wK40 wK39 ||| fL23 wK39 wK38 ||| fL24 wK38 wK37 ||| fL25 wK37 wK36 ||| fL26 wK36 wK35 ||| fL27 wK35 wK34 ||| fL28 wK34 wK33 ||| fL29 wK33 wK32 ||| fL30 wK32 0 ||| fL53 wK9 wK8 ||| fL54 wK8 wK7 ||| fL55 wK7 wK6 ||| fL56 wK6 wK5 ||| fL57 wK5 wK4 ||| fL58 wK4 wK3 ||| fL59 wK3 wK2 ||| fL60 wK2 wK1 ||| fL61 wK1 wK0)) from by
  dsimp [fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL63 : Nat := (show Entry (keep (fL21 0 wK41 ||| fL22 wK41 wK40 ||| fL23 wK40 wK39 ||| fL24 wK39 wK38 ||| fL25 wK38 wK37 ||| fL26 wK37 wK36 ||| fL27 wK36 wK35 ||| fL28 wK35 wK34 ||| fL29 wK34 wK33 ||| fL30 wK33 wK32 ||| fL31 wK32 0 ||| fL54 wK9 wK8 ||| fL55 wK8 wK7 ||| fL56 wK7 wK6 ||| fL57 wK6 wK5 ||| fL58 wK5 wK4 ||| fL59 wK4 wK3 ||| fL60 wK3 wK2 ||| fL61 wK2 wK1 ||| fL63 wK0 0)) from by
  dsimp [fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL63,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL64 : Nat := (show Entry (keep (fL0 wK64 0 ||| fL22 0 wK41 ||| fL23 wK41 wK40 ||| fL24 wK40 wK39 ||| fL25 wK39 wK38 ||| fL26 wK38 wK37 ||| fL27 wK37 wK36 ||| fL28 wK36 wK35 ||| fL29 wK35 wK34 ||| fL30 wK34 wK33 ||| fL31 wK33 wK32 ||| fL32 wK32 0 ||| fL55 wK9 wK8 ||| fL56 wK8 wK7 ||| fL57 wK7 wK6 ||| fL58 wK6 wK5 ||| fL59 wK5 wK4 ||| fL60 wK4 wK3 ||| fL61 wK3 wK2 ||| fL63 wK1 wK0 ||| fL64 wK0 0)) from by
  dsimp [fL0,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL63,fL64,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL65 : Nat := (show Entry (keep (fL0 wK65 wK64 ||| fL1 wK64 0 ||| fL24 wK41 wK40 ||| fL25 wK40 wK39 ||| fL26 wK39 wK38 ||| fL27 wK38 wK37 ||| fL28 wK37 wK36 ||| fL29 wK36 wK35 ||| fL30 wK35 wK34 ||| fL31 wK34 wK33 ||| fL32 wK33 wK32 ||| fL33 wK32 0 ||| fL56 wK9 wK8 ||| fL57 wK8 wK7 ||| fL58 wK7 wK6 ||| fL59 wK6 wK5 ||| fL60 wK5 wK4 ||| fL61 wK4 wK3 ||| fL63 wK2 wK1 ||| fL64 wK1 wK0 ||| fL65 wK0 0)) from by
  dsimp [fL0,fL1,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,fL33,fL56,fL57,fL58,fL59,fL60,fL61,fL63,fL64,fL65,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL66 : Nat := (show Entry (keep (fL0 wK66 wK65 ||| fL1 wK65 wK64 ||| fL2 wK64 0 ||| fL24 0 wK41 ||| fL25 wK41 wK40 ||| fL26 wK40 wK39 ||| fL27 wK39 wK38 ||| fL28 wK38 wK37 ||| fL29 wK37 wK36 ||| fL30 wK36 wK35 ||| fL31 wK35 wK34 ||| fL32 wK34 wK33 ||| fL33 wK33 wK32 ||| fL34 wK32 0 ||| fL57 wK9 wK8 ||| fL58 wK8 wK7 ||| fL59 wK7 wK6 ||| fL60 wK6 wK5 ||| fL61 wK5 wK4 ||| fL63 wK3 wK2 ||| fL64 wK2 wK1 ||| fL65 wK1 wK0 ||| fL66 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,fL33,fL34,fL57,fL58,fL59,fL60,fL61,fL63,fL64,fL65,fL66,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL67 : Nat := (show Entry (keep (fL0 wK67 wK66 ||| fL1 wK66 wK65 ||| fL2 wK65 wK64 ||| fL3 wK64 0 ||| fL25 0 wK41 ||| fL26 wK41 wK40 ||| fL27 wK40 wK39 ||| fL28 wK39 wK38 ||| fL29 wK38 wK37 ||| fL30 wK37 wK36 ||| fL31 wK36 wK35 ||| fL32 wK35 wK34 ||| fL33 wK34 wK33 ||| fL34 wK33 wK32 ||| fL35 wK32 0 ||| fL58 wK9 wK8 ||| fL59 wK8 wK7 ||| fL60 wK7 wK6 ||| fL61 wK6 wK5 ||| fL63 wK4 wK3 ||| fL64 wK3 wK2 ||| fL65 wK2 wK1 ||| fL66 wK1 wK0 ||| fL67 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL25,fL26,fL27,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL58,fL59,fL60,fL61,fL63,fL64,fL65,fL66,fL67,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL68 : Nat := (show Entry (keep (fL0 wK68 wK67 ||| fL1 wK67 wK66 ||| fL2 wK66 wK65 ||| fL3 wK65 wK64 ||| fL4 wK64 0 ||| fL27 wK41 wK40 ||| fL28 wK40 wK39 ||| fL29 wK39 wK38 ||| fL30 wK38 wK37 ||| fL31 wK37 wK36 ||| fL32 wK36 wK35 ||| fL33 wK35 wK34 ||| fL34 wK34 wK33 ||| fL35 wK33 wK32 ||| fL36 wK32 0 ||| fL58 0 wK9 ||| fL59 wK9 wK8 ||| fL60 wK8 wK7 ||| fL61 wK7 wK6 ||| fL63 wK5 wK4 ||| fL64 wK4 wK3 ||| fL65 wK3 wK2 ||| fL66 wK2 wK1 ||| fL67 wK1 wK0)) from by
  dsimp [fL0,fL1,fL2,fL27,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL4,fL58,fL59,fL60,fL61,fL63,fL64,fL65,fL66,fL67,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL69 : Nat := (show Entry (keep (fL0 wK69 wK68 ||| fL1 wK68 wK67 ||| fL2 wK67 wK66 ||| fL3 wK66 wK65 ||| fL4 wK65 wK64 ||| fL5 wK64 0 ||| fL27 0 wK41 ||| fL28 wK41 wK40 ||| fL29 wK40 wK39 ||| fL30 wK39 wK38 ||| fL31 wK38 wK37 ||| fL32 wK37 wK36 ||| fL33 wK36 wK35 ||| fL34 wK35 wK34 ||| fL35 wK34 wK33 ||| fL36 wK33 wK32 ||| fL37 wK32 0 ||| fL59 0 wK9 ||| fL60 wK9 wK8 ||| fL61 wK8 wK7 ||| fL63 wK6 wK5 ||| fL64 wK5 wK4 ||| fL65 wK4 wK3 ||| fL66 wK3 wK2 ||| fL67 wK2 wK1 ||| fL69 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL27,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL4,fL5,fL59,fL60,fL61,fL63,fL64,fL65,fL66,fL67,fL69,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL70 : Nat := (show Entry (keep (fL0 wK70 wK69 ||| fL1 wK69 wK68 ||| fL2 wK68 wK67 ||| fL3 wK67 wK66 ||| fL4 wK66 wK65 ||| fL5 wK65 wK64 ||| fL6 wK64 0 ||| fL28 0 wK41 ||| fL29 wK41 wK40 ||| fL30 wK40 wK39 ||| fL31 wK39 wK38 ||| fL32 wK38 wK37 ||| fL33 wK37 wK36 ||| fL34 wK36 wK35 ||| fL35 wK35 wK34 ||| fL36 wK34 wK33 ||| fL37 wK33 wK32 ||| fL38 wK32 0 ||| fL60 0 wK9 ||| fL61 wK9 wK8 ||| fL63 wK7 wK6 ||| fL64 wK6 wK5 ||| fL65 wK5 wK4 ||| fL66 wK4 wK3 ||| fL67 wK3 wK2 ||| fL69 wK1 wK0 ||| fL70 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL4,fL5,fL6,fL60,fL61,fL63,fL64,fL65,fL66,fL67,fL69,fL70,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL71 : Nat := (show Entry (keep (fL0 wK71 wK70 ||| fL1 wK70 wK69 ||| fL2 wK69 wK68 ||| fL3 wK68 wK67 ||| fL4 wK67 wK66 ||| fL5 wK66 wK65 ||| fL6 wK65 wK64 ||| fL7 wK64 0 ||| fL29 0 wK41 ||| fL30 wK41 wK40 ||| fL31 wK40 wK39 ||| fL32 wK39 wK38 ||| fL33 wK38 wK37 ||| fL34 wK37 wK36 ||| fL35 wK36 wK35 ||| fL36 wK35 wK34 ||| fL37 wK34 wK33 ||| fL38 wK33 wK32 ||| fL39 wK32 0 ||| fL61 0 wK9 ||| fL63 wK8 wK7 ||| fL64 wK7 wK6 ||| fL65 wK6 wK5 ||| fL66 wK5 wK4 ||| fL67 wK4 wK3 ||| fL69 wK2 wK1 ||| fL70 wK1 wK0 ||| fL71 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL5,fL6,fL61,fL63,fL64,fL65,fL66,fL67,fL69,fL7,fL70,fL71,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL72 : Nat := (show Entry (keep (fL0 wK72 wK71 ||| fL1 wK71 wK70 ||| fL2 wK70 wK69 ||| fL3 wK69 wK68 ||| fL4 wK68 wK67 ||| fL5 wK67 wK66 ||| fL6 wK66 wK65 ||| fL7 wK65 wK64 ||| fL8 wK64 0 ||| fL30 0 wK41 ||| fL31 wK41 wK40 ||| fL32 wK40 wK39 ||| fL33 wK39 wK38 ||| fL34 wK38 wK37 ||| fL35 wK37 wK36 ||| fL36 wK36 wK35 ||| fL37 wK35 wK34 ||| fL38 wK34 wK33 ||| fL39 wK33 wK32 ||| fL40 wK32 0 ||| fL63 wK9 wK8 ||| fL64 wK8 wK7 ||| fL65 wK7 wK6 ||| fL66 wK6 wK5 ||| fL67 wK5 wK4 ||| fL69 wK3 wK2 ||| fL70 wK2 wK1 ||| fL71 wK1 wK0)) from by
  dsimp [fL0,fL1,fL2,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL5,fL6,fL63,fL64,fL65,fL66,fL67,fL69,fL7,fL70,fL71,fL8,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL73 : Nat := (show Entry (keep (fL0 wK73 wK72 ||| fL1 wK72 wK71 ||| fL2 wK71 wK70 ||| fL3 wK70 wK69 ||| fL4 wK69 wK68 ||| fL5 wK68 wK67 ||| fL6 wK67 wK66 ||| fL7 wK66 wK65 ||| fL8 wK65 wK64 ||| fL9 wK64 0 ||| fL31 0 wK41 ||| fL32 wK41 wK40 ||| fL33 wK40 wK39 ||| fL34 wK39 wK38 ||| fL35 wK38 wK37 ||| fL36 wK37 wK36 ||| fL37 wK36 wK35 ||| fL38 wK35 wK34 ||| fL39 wK34 wK33 ||| fL40 wK33 wK32 ||| fL41 wK32 0 ||| fL64 wK9 wK8 ||| fL65 wK8 wK7 ||| fL66 wK7 wK6 ||| fL67 wK6 wK5 ||| fL69 wK4 wK3 ||| fL70 wK3 wK2 ||| fL71 wK2 wK1 ||| fL73 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL3,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL5,fL6,fL64,fL65,fL66,fL67,fL69,fL7,fL70,fL71,fL73,fL8,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL74 : Nat := (show Entry (keep (fL1 wK73 wK72 ||| fL2 wK72 wK71 ||| fL3 wK71 wK70 ||| fL4 wK70 wK69 ||| fL5 wK69 wK68 ||| fL6 wK68 wK67 ||| fL7 wK67 wK66 ||| fL8 wK66 wK65 ||| fL9 wK65 wK64 ||| fL10 wK64 0 ||| fL33 wK41 wK40 ||| fL34 wK40 wK39 ||| fL35 wK39 wK38 ||| fL36 wK38 wK37 ||| fL37 wK37 wK36 ||| fL38 wK36 wK35 ||| fL39 wK35 wK34 ||| fL40 wK34 wK33 ||| fL41 wK33 wK32 ||| fL42 wK32 0 ||| fL65 wK9 wK8 ||| fL66 wK8 wK7 ||| fL67 wK7 wK6 ||| fL69 wK5 wK4 ||| fL70 wK4 wK3 ||| fL71 wK3 wK2 ||| fL73 wK1 wK0 ||| fL74 wK0 0)) from by
  dsimp [fL1,fL10,fL2,fL3,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL5,fL6,fL65,fL66,fL67,fL69,fL7,fL70,fL71,fL73,fL74,fL8,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL75 : Nat := (show Entry (keep (fL1 0 wK73 ||| fL2 wK73 wK72 ||| fL3 wK72 wK71 ||| fL4 wK71 wK70 ||| fL5 wK70 wK69 ||| fL6 wK69 wK68 ||| fL7 wK68 wK67 ||| fL8 wK67 wK66 ||| fL9 wK66 wK65 ||| fL10 wK65 wK64 ||| fL11 wK64 0 ||| fL33 0 wK41 ||| fL34 wK41 wK40 ||| fL35 wK40 wK39 ||| fL36 wK39 wK38 ||| fL37 wK38 wK37 ||| fL38 wK37 wK36 ||| fL39 wK36 wK35 ||| fL40 wK35 wK34 ||| fL41 wK34 wK33 ||| fL42 wK33 wK32 ||| fL43 wK32 0 ||| fL65 0 wK9 ||| fL66 wK9 wK8 ||| fL67 wK8 wK7 ||| fL69 wK6 wK5 ||| fL70 wK5 wK4 ||| fL71 wK4 wK3 ||| fL73 wK2 wK1 ||| fL74 wK1 wK0 ||| fL75 wK0 0)) from by
  dsimp [fL1,fL10,fL11,fL2,fL3,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL5,fL6,fL65,fL66,fL67,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL8,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL76 : Nat := (show Entry (keep (fL3 wK73 wK72 ||| fL4 wK72 wK71 ||| fL5 wK71 wK70 ||| fL6 wK70 wK69 ||| fL7 wK69 wK68 ||| fL8 wK68 wK67 ||| fL9 wK67 wK66 ||| fL10 wK66 wK65 ||| fL11 wK65 wK64 ||| fL12 wK64 0 ||| fL34 0 wK41 ||| fL35 wK41 wK40 ||| fL36 wK40 wK39 ||| fL37 wK39 wK38 ||| fL38 wK38 wK37 ||| fL39 wK37 wK36 ||| fL40 wK36 wK35 ||| fL41 wK35 wK34 ||| fL42 wK34 wK33 ||| fL43 wK33 wK32 ||| fL44 wK32 0 ||| fL66 0 wK9 ||| fL67 wK9 wK8 ||| fL69 wK7 wK6 ||| fL70 wK6 wK5 ||| fL71 wK5 wK4 ||| fL73 wK3 wK2 ||| fL74 wK2 wK1 ||| fL75 wK1 wK0)) from by
  dsimp [fL10,fL11,fL12,fL3,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL44,fL5,fL6,fL66,fL67,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL8,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL77 : Nat := (show Entry (keep (fL3 0 wK73 ||| fL4 wK73 wK72 ||| fL5 wK72 wK71 ||| fL6 wK71 wK70 ||| fL7 wK70 wK69 ||| fL8 wK69 wK68 ||| fL9 wK68 wK67 ||| fL10 wK67 wK66 ||| fL11 wK66 wK65 ||| fL12 wK65 wK64 ||| fL13 wK64 0 ||| fL36 wK41 wK40 ||| fL37 wK40 wK39 ||| fL38 wK39 wK38 ||| fL39 wK38 wK37 ||| fL40 wK37 wK36 ||| fL41 wK36 wK35 ||| fL42 wK35 wK34 ||| fL43 wK34 wK33 ||| fL44 wK33 wK32 ||| fL45 wK32 0 ||| fL67 0 wK9 ||| fL69 wK8 wK7 ||| fL70 wK7 wK6 ||| fL71 wK6 wK5 ||| fL73 wK4 wK3 ||| fL74 wK3 wK2 ||| fL75 wK2 wK1 ||| fL77 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL3,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL44,fL45,fL5,fL6,fL67,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL77,fL8,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL78 : Nat := (show Entry (keep (fL5 wK73 wK72 ||| fL6 wK72 wK71 ||| fL7 wK71 wK70 ||| fL8 wK70 wK69 ||| fL9 wK69 wK68 ||| fL10 wK68 wK67 ||| fL11 wK67 wK66 ||| fL12 wK66 wK65 ||| fL13 wK65 wK64 ||| fL14 wK64 0 ||| fL36 0 wK41 ||| fL37 wK41 wK40 ||| fL38 wK40 wK39 ||| fL39 wK39 wK38 ||| fL40 wK38 wK37 ||| fL41 wK37 wK36 ||| fL42 wK36 wK35 ||| fL43 wK35 wK34 ||| fL44 wK34 wK33 ||| fL45 wK33 wK32 ||| fL46 wK32 0 ||| fL69 wK9 wK8 ||| fL70 wK8 wK7 ||| fL71 wK7 wK6 ||| fL73 wK5 wK4 ||| fL74 wK4 wK3 ||| fL75 wK3 wK2 ||| fL77 wK1 wK0 ||| fL78 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL36,fL37,fL38,fL39,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL5,fL6,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL77,fL78,fL8,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL79 : Nat := (show Entry (keep (fL6 wK73 wK72 ||| fL7 wK72 wK71 ||| fL8 wK71 wK70 ||| fL9 wK70 wK69 ||| fL10 wK69 wK68 ||| fL11 wK68 wK67 ||| fL12 wK67 wK66 ||| fL13 wK66 wK65 ||| fL14 wK65 wK64 ||| fL15 wK64 0 ||| fL37 0 wK41 ||| fL38 wK41 wK40 ||| fL39 wK40 wK39 ||| fL40 wK39 wK38 ||| fL41 wK38 wK37 ||| fL42 wK37 wK36 ||| fL43 wK36 wK35 ||| fL44 wK35 wK34 ||| fL45 wK34 wK33 ||| fL46 wK33 wK32 ||| fL47 wK32 0 ||| fL70 wK9 wK8 ||| fL71 wK8 wK7 ||| fL73 wK6 wK5 ||| fL74 wK5 wK4 ||| fL75 wK4 wK3 ||| fL77 wK2 wK1 ||| fL78 wK1 wK0 ||| fL79 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL15,fL37,fL38,fL39,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL6,fL7,fL70,fL71,fL73,fL74,fL75,fL77,fL78,fL79,fL8,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL80 : Nat := (show Entry (keep (fL7 wK73 wK72 ||| fL8 wK72 wK71 ||| fL9 wK71 wK70 ||| fL10 wK70 wK69 ||| fL11 wK69 wK68 ||| fL12 wK68 wK67 ||| fL13 wK67 wK66 ||| fL14 wK66 wK65 ||| fL15 wK65 wK64 ||| fL16 wK64 0 ||| fL39 wK41 wK40 ||| fL40 wK40 wK39 ||| fL41 wK39 wK38 ||| fL42 wK38 wK37 ||| fL43 wK37 wK36 ||| fL44 wK36 wK35 ||| fL45 wK35 wK34 ||| fL46 wK34 wK33 ||| fL47 wK33 wK32 ||| fL48 wK32 0 ||| fL71 wK9 wK8 ||| fL73 wK7 wK6 ||| fL74 wK6 wK5 ||| fL75 wK5 wK4 ||| fL77 wK3 wK2 ||| fL78 wK2 wK1 ||| fL79 wK1 wK0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL39,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL7,fL71,fL73,fL74,fL75,fL77,fL78,fL79,fL8,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL81 : Nat := (show Entry (keep (fL8 wK73 wK72 ||| fL9 wK72 wK71 ||| fL10 wK71 wK70 ||| fL11 wK70 wK69 ||| fL12 wK69 wK68 ||| fL13 wK68 wK67 ||| fL14 wK67 wK66 ||| fL15 wK66 wK65 ||| fL16 wK65 wK64 ||| fL17 wK64 0 ||| fL40 wK41 wK40 ||| fL41 wK40 wK39 ||| fL42 wK39 wK38 ||| fL43 wK38 wK37 ||| fL44 wK37 wK36 ||| fL45 wK36 wK35 ||| fL46 wK35 wK34 ||| fL47 wK34 wK33 ||| fL48 wK33 wK32 ||| fL49 wK32 0 ||| fL71 0 wK9 ||| fL73 wK8 wK7 ||| fL74 wK7 wK6 ||| fL75 wK6 wK5 ||| fL77 wK4 wK3 ||| fL78 wK3 wK2 ||| fL79 wK2 wK1 ||| fL81 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL71,fL73,fL74,fL75,fL77,fL78,fL79,fL8,fL81,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL82 : Nat := (show Entry (keep (fL9 wK73 wK72 ||| fL10 wK72 wK71 ||| fL11 wK71 wK70 ||| fL12 wK70 wK69 ||| fL13 wK69 wK68 ||| fL14 wK68 wK67 ||| fL15 wK67 wK66 ||| fL16 wK66 wK65 ||| fL17 wK65 wK64 ||| fL18 wK64 0 ||| fL40 0 wK41 ||| fL41 wK41 wK40 ||| fL42 wK40 wK39 ||| fL43 wK39 wK38 ||| fL44 wK38 wK37 ||| fL45 wK37 wK36 ||| fL46 wK36 wK35 ||| fL47 wK35 wK34 ||| fL48 wK34 wK33 ||| fL49 wK33 wK32 ||| fL50 wK32 0 ||| fL73 wK9 wK8 ||| fL74 wK8 wK7 ||| fL75 wK7 wK6 ||| fL77 wK5 wK4 ||| fL78 wK4 wK3 ||| fL79 wK3 wK2 ||| fL81 wK1 wK0 ||| fL82 wK0 0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL73,fL74,fL75,fL77,fL78,fL79,fL81,fL82,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL83 : Nat := (show Entry (keep (fL10 wK73 wK72 ||| fL11 wK72 wK71 ||| fL12 wK71 wK70 ||| fL13 wK70 wK69 ||| fL14 wK69 wK68 ||| fL15 wK68 wK67 ||| fL16 wK67 wK66 ||| fL17 wK66 wK65 ||| fL18 wK65 wK64 ||| fL19 wK64 0 ||| fL41 0 wK41 ||| fL42 wK41 wK40 ||| fL43 wK40 wK39 ||| fL44 wK39 wK38 ||| fL45 wK38 wK37 ||| fL46 wK37 wK36 ||| fL47 wK36 wK35 ||| fL48 wK35 wK34 ||| fL49 wK34 wK33 ||| fL50 wK33 wK32 ||| fL51 wK32 0 ||| fL74 wK9 wK8 ||| fL75 wK8 wK7 ||| fL77 wK6 wK5 ||| fL78 wK5 wK4 ||| fL79 wK4 wK3 ||| fL81 wK2 wK1 ||| fL82 wK1 wK0)) from by
  dsimp [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL74,fL75,fL77,fL78,fL79,fL81,fL82,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL84 : Nat := (show Entry (keep (fL11 wK73 wK72 ||| fL12 wK72 wK71 ||| fL13 wK71 wK70 ||| fL14 wK70 wK69 ||| fL15 wK69 wK68 ||| fL16 wK68 wK67 ||| fL17 wK67 wK66 ||| fL18 wK66 wK65 ||| fL19 wK65 wK64 ||| fL20 wK64 0 ||| fL42 0 wK41 ||| fL43 wK41 wK40 ||| fL44 wK40 wK39 ||| fL45 wK39 wK38 ||| fL46 wK38 wK37 ||| fL47 wK37 wK36 ||| fL48 wK36 wK35 ||| fL49 wK35 wK34 ||| fL50 wK34 wK33 ||| fL51 wK33 wK32 ||| fL52 wK32 0 ||| fL75 wK9 wK8 ||| fL77 wK7 wK6 ||| fL78 wK6 wK5 ||| fL79 wK5 wK4 ||| fL81 wK3 wK2 ||| fL82 wK2 wK1 ||| fL84 wK0 0)) from by
  dsimp [fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL75,fL77,fL78,fL79,fL81,fL82,fL84,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL85 : Nat := (show Entry (keep (fL12 wK73 wK72 ||| fL13 wK72 wK71 ||| fL14 wK71 wK70 ||| fL15 wK70 wK69 ||| fL16 wK69 wK68 ||| fL17 wK68 wK67 ||| fL18 wK67 wK66 ||| fL19 wK66 wK65 ||| fL20 wK65 wK64 ||| fL21 wK64 0 ||| fL43 0 wK41 ||| fL44 wK41 wK40 ||| fL45 wK40 wK39 ||| fL46 wK39 wK38 ||| fL47 wK38 wK37 ||| fL48 wK37 wK36 ||| fL49 wK36 wK35 ||| fL50 wK35 wK34 ||| fL51 wK34 wK33 ||| fL52 wK33 wK32 ||| fL53 wK32 0 ||| fL75 0 wK9 ||| fL77 wK8 wK7 ||| fL78 wK7 wK6 ||| fL79 wK6 wK5 ||| fL81 wK4 wK3 ||| fL82 wK3 wK2 ||| fL84 wK1 wK0 ||| fL85 wK0 0)) from by
  dsimp [fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL75,fL77,fL78,fL79,fL81,fL82,fL84,fL85,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL86 : Nat := (show Entry (keep (fL12 0 wK73 ||| fL13 wK73 wK72 ||| fL14 wK72 wK71 ||| fL15 wK71 wK70 ||| fL16 wK70 wK69 ||| fL17 wK69 wK68 ||| fL18 wK68 wK67 ||| fL19 wK67 wK66 ||| fL20 wK66 wK65 ||| fL21 wK65 wK64 ||| fL22 wK64 0 ||| fL45 wK41 wK40 ||| fL46 wK40 wK39 ||| fL47 wK39 wK38 ||| fL48 wK38 wK37 ||| fL49 wK37 wK36 ||| fL50 wK36 wK35 ||| fL51 wK35 wK34 ||| fL52 wK34 wK33 ||| fL53 wK33 wK32 ||| fL54 wK32 0 ||| fL77 wK9 wK8 ||| fL78 wK8 wK7 ||| fL79 wK7 wK6 ||| fL81 wK5 wK4 ||| fL82 wK4 wK3 ||| fL84 wK2 wK1 ||| fL85 wK1 wK0)) from by
  dsimp [fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL77,fL78,fL79,fL81,fL82,fL84,fL85,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL87 : Nat := (show Entry (keep (fL14 wK73 wK72 ||| fL15 wK72 wK71 ||| fL16 wK71 wK70 ||| fL17 wK70 wK69 ||| fL18 wK69 wK68 ||| fL19 wK68 wK67 ||| fL20 wK67 wK66 ||| fL21 wK66 wK65 ||| fL22 wK65 wK64 ||| fL23 wK64 0 ||| fL46 wK41 wK40 ||| fL47 wK40 wK39 ||| fL48 wK39 wK38 ||| fL49 wK38 wK37 ||| fL50 wK37 wK36 ||| fL51 wK36 wK35 ||| fL52 wK35 wK34 ||| fL53 wK34 wK33 ||| fL54 wK33 wK32 ||| fL55 wK32 0 ||| fL78 wK9 wK8 ||| fL79 wK8 wK7 ||| fL81 wK6 wK5 ||| fL82 wK5 wK4 ||| fL84 wK3 wK2 ||| fL85 wK2 wK1 ||| fL87 wK0 0)) from by
  dsimp [fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL78,fL79,fL81,fL82,fL84,fL85,fL87,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL88 : Nat := (show Entry (keep (fL15 wK73 wK72 ||| fL16 wK72 wK71 ||| fL17 wK71 wK70 ||| fL18 wK70 wK69 ||| fL19 wK69 wK68 ||| fL20 wK68 wK67 ||| fL21 wK67 wK66 ||| fL22 wK66 wK65 ||| fL23 wK65 wK64 ||| fL24 wK64 0 ||| fL47 wK41 wK40 ||| fL48 wK40 wK39 ||| fL49 wK39 wK38 ||| fL50 wK38 wK37 ||| fL51 wK37 wK36 ||| fL52 wK36 wK35 ||| fL53 wK35 wK34 ||| fL54 wK34 wK33 ||| fL55 wK33 wK32 ||| fL56 wK32 0 ||| fL79 wK9 wK8 ||| fL81 wK7 wK6 ||| fL82 wK6 wK5 ||| fL84 wK4 wK3 ||| fL85 wK3 wK2 ||| fL87 wK1 wK0 ||| fL88 wK0 0)) from by
  dsimp [fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL79,fL81,fL82,fL84,fL85,fL87,fL88,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL89 : Nat := (show Entry (keep (fL16 wK73 wK72 ||| fL17 wK72 wK71 ||| fL18 wK71 wK70 ||| fL19 wK70 wK69 ||| fL20 wK69 wK68 ||| fL21 wK68 wK67 ||| fL22 wK67 wK66 ||| fL23 wK66 wK65 ||| fL24 wK65 wK64 ||| fL25 wK64 0 ||| fL48 wK41 wK40 ||| fL49 wK40 wK39 ||| fL50 wK39 wK38 ||| fL51 wK38 wK37 ||| fL52 wK37 wK36 ||| fL53 wK36 wK35 ||| fL54 wK35 wK34 ||| fL55 wK34 wK33 ||| fL56 wK33 wK32 ||| fL57 wK32 0 ||| fL79 0 wK9 ||| fL81 wK8 wK7 ||| fL82 wK7 wK6 ||| fL84 wK5 wK4 ||| fL85 wK4 wK3 ||| fL87 wK2 wK1 ||| fL88 wK1 wK0)) from by
  dsimp [fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL79,fL81,fL82,fL84,fL85,fL87,fL88,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL90 : Nat := (show Entry (keep (fL16 0 wK73 ||| fL17 wK73 wK72 ||| fL18 wK72 wK71 ||| fL19 wK71 wK70 ||| fL20 wK70 wK69 ||| fL21 wK69 wK68 ||| fL22 wK68 wK67 ||| fL23 wK67 wK66 ||| fL24 wK66 wK65 ||| fL25 wK65 wK64 ||| fL26 wK64 0 ||| fL49 wK41 wK40 ||| fL50 wK40 wK39 ||| fL51 wK39 wK38 ||| fL52 wK38 wK37 ||| fL53 wK37 wK36 ||| fL54 wK36 wK35 ||| fL55 wK35 wK34 ||| fL56 wK34 wK33 ||| fL57 wK33 wK32 ||| fL58 wK32 0 ||| fL81 wK9 wK8 ||| fL82 wK8 wK7 ||| fL84 wK6 wK5 ||| fL85 wK5 wK4 ||| fL87 wK3 wK2 ||| fL88 wK2 wK1 ||| fL90 wK0 0)) from by
  dsimp [fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL81,fL82,fL84,fL85,fL87,fL88,fL90,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL91 : Nat := (show Entry (keep (fL18 wK73 wK72 ||| fL19 wK72 wK71 ||| fL20 wK71 wK70 ||| fL21 wK70 wK69 ||| fL22 wK69 wK68 ||| fL23 wK68 wK67 ||| fL24 wK67 wK66 ||| fL25 wK66 wK65 ||| fL26 wK65 wK64 ||| fL27 wK64 0 ||| fL50 wK41 wK40 ||| fL51 wK40 wK39 ||| fL52 wK39 wK38 ||| fL53 wK38 wK37 ||| fL54 wK37 wK36 ||| fL55 wK36 wK35 ||| fL56 wK35 wK34 ||| fL57 wK34 wK33 ||| fL58 wK33 wK32 ||| fL59 wK32 0 ||| fL82 wK9 wK8 ||| fL84 wK7 wK6 ||| fL85 wK6 wK5 ||| fL87 wK4 wK3 ||| fL88 wK3 wK2 ||| fL90 wK1 wK0 ||| fL91 wK0 0)) from by
  dsimp [fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL82,fL84,fL85,fL87,fL88,fL90,fL91,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL92 : Nat := (show Entry (keep (fL19 wK73 wK72 ||| fL20 wK72 wK71 ||| fL21 wK71 wK70 ||| fL22 wK70 wK69 ||| fL23 wK69 wK68 ||| fL24 wK68 wK67 ||| fL25 wK67 wK66 ||| fL26 wK66 wK65 ||| fL27 wK65 wK64 ||| fL28 wK64 0 ||| fL51 wK41 wK40 ||| fL52 wK40 wK39 ||| fL53 wK39 wK38 ||| fL54 wK38 wK37 ||| fL55 wK37 wK36 ||| fL56 wK36 wK35 ||| fL57 wK35 wK34 ||| fL58 wK34 wK33 ||| fL59 wK33 wK32 ||| fL60 wK32 0 ||| fL82 0 wK9 ||| fL84 wK8 wK7 ||| fL85 wK7 wK6 ||| fL87 wK5 wK4 ||| fL88 wK4 wK3 ||| fL90 wK2 wK1 ||| fL91 wK1 wK0)) from by
  dsimp [fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL82,fL84,fL85,fL87,fL88,fL90,fL91,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL93 : Nat := (show Entry (keep (fL20 wK73 wK72 ||| fL21 wK72 wK71 ||| fL22 wK71 wK70 ||| fL23 wK70 wK69 ||| fL24 wK69 wK68 ||| fL25 wK68 wK67 ||| fL26 wK67 wK66 ||| fL27 wK66 wK65 ||| fL28 wK65 wK64 ||| fL29 wK64 0 ||| fL52 wK41 wK40 ||| fL53 wK40 wK39 ||| fL54 wK39 wK38 ||| fL55 wK38 wK37 ||| fL56 wK37 wK36 ||| fL57 wK36 wK35 ||| fL58 wK35 wK34 ||| fL59 wK34 wK33 ||| fL60 wK33 wK32 ||| fL61 wK32 0 ||| fL84 wK9 wK8 ||| fL85 wK8 wK7 ||| fL87 wK6 wK5 ||| fL88 wK5 wK4 ||| fL90 wK3 wK2 ||| fL91 wK2 wK1 ||| fL93 wK0 0)) from by
  dsimp [fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL84,fL85,fL87,fL88,fL90,fL91,fL93,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL94 : Nat := (show Entry (keep (fL21 wK73 wK72 ||| fL22 wK72 wK71 ||| fL23 wK71 wK70 ||| fL24 wK70 wK69 ||| fL25 wK69 wK68 ||| fL26 wK68 wK67 ||| fL27 wK67 wK66 ||| fL28 wK66 wK65 ||| fL29 wK65 wK64 ||| fL30 wK64 0 ||| fL53 wK41 wK40 ||| fL54 wK40 wK39 ||| fL55 wK39 wK38 ||| fL56 wK38 wK37 ||| fL57 wK37 wK36 ||| fL58 wK36 wK35 ||| fL59 wK35 wK34 ||| fL60 wK34 wK33 ||| fL61 wK33 wK32 ||| fL85 wK9 wK8 ||| fL87 wK7 wK6 ||| fL88 wK6 wK5 ||| fL90 wK4 wK3 ||| fL91 wK3 wK2 ||| fL93 wK1 wK0 ||| fL94 wK0 0)) from by
  dsimp [fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL85,fL87,fL88,fL90,fL91,fL93,fL94,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL95 : Nat := (show Entry (keep (fL22 wK73 wK72 ||| fL23 wK72 wK71 ||| fL24 wK71 wK70 ||| fL25 wK70 wK69 ||| fL26 wK69 wK68 ||| fL27 wK68 wK67 ||| fL28 wK67 wK66 ||| fL29 wK66 wK65 ||| fL30 wK65 wK64 ||| fL31 wK64 0 ||| fL54 wK41 wK40 ||| fL55 wK40 wK39 ||| fL56 wK39 wK38 ||| fL57 wK38 wK37 ||| fL58 wK37 wK36 ||| fL59 wK36 wK35 ||| fL60 wK35 wK34 ||| fL61 wK34 wK33 ||| fL63 wK32 0 ||| fL85 0 wK9 ||| fL87 wK8 wK7 ||| fL88 wK7 wK6 ||| fL90 wK5 wK4 ||| fL91 wK4 wK3 ||| fL93 wK2 wK1 ||| fL94 wK1 wK0)) from by
  dsimp [fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL63,fL85,fL87,fL88,fL90,fL91,fL93,fL94,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL96 : Nat := (show Entry (keep (fL0 wK96 0 ||| fL23 wK73 wK72 ||| fL24 wK72 wK71 ||| fL25 wK71 wK70 ||| fL26 wK70 wK69 ||| fL27 wK69 wK68 ||| fL28 wK68 wK67 ||| fL29 wK67 wK66 ||| fL30 wK66 wK65 ||| fL31 wK65 wK64 ||| fL32 wK64 0 ||| fL55 wK41 wK40 ||| fL56 wK40 wK39 ||| fL57 wK39 wK38 ||| fL58 wK38 wK37 ||| fL59 wK37 wK36 ||| fL60 wK36 wK35 ||| fL61 wK35 wK34 ||| fL63 wK33 wK32 ||| fL64 wK32 0 ||| fL87 wK9 wK8 ||| fL88 wK8 wK7 ||| fL90 wK6 wK5 ||| fL91 wK5 wK4 ||| fL93 wK3 wK2 ||| fL94 wK2 wK1 ||| fL96 wK0 0)) from by
  dsimp [fL0,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL63,fL64,fL87,fL88,fL90,fL91,fL93,fL94,fL96,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL97 : Nat := (show Entry (keep (fL0 wK97 wK96 ||| fL1 wK96 0 ||| fL24 wK73 wK72 ||| fL25 wK72 wK71 ||| fL26 wK71 wK70 ||| fL27 wK70 wK69 ||| fL28 wK69 wK68 ||| fL29 wK68 wK67 ||| fL30 wK67 wK66 ||| fL31 wK66 wK65 ||| fL32 wK65 wK64 ||| fL33 wK64 0 ||| fL56 wK41 wK40 ||| fL57 wK40 wK39 ||| fL58 wK39 wK38 ||| fL59 wK38 wK37 ||| fL60 wK37 wK36 ||| fL61 wK36 wK35 ||| fL63 wK34 wK33 ||| fL64 wK33 wK32 ||| fL65 wK32 0 ||| fL88 wK9 wK8 ||| fL90 wK7 wK6 ||| fL91 wK6 wK5 ||| fL93 wK4 wK3 ||| fL94 wK3 wK2 ||| fL96 wK1 wK0)) from by
  dsimp [fL0,fL1,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,fL33,fL56,fL57,fL58,fL59,fL60,fL61,fL63,fL64,fL65,fL88,fL90,fL91,fL93,fL94,fL96,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL98 : Nat := (show Entry (keep (fL0 wK98 wK97 ||| fL1 wK97 wK96 ||| fL2 wK96 0 ||| fL25 wK73 wK72 ||| fL26 wK72 wK71 ||| fL27 wK71 wK70 ||| fL28 wK70 wK69 ||| fL29 wK69 wK68 ||| fL30 wK68 wK67 ||| fL31 wK67 wK66 ||| fL32 wK66 wK65 ||| fL33 wK65 wK64 ||| fL34 wK64 0 ||| fL57 wK41 wK40 ||| fL58 wK40 wK39 ||| fL59 wK39 wK38 ||| fL60 wK38 wK37 ||| fL61 wK37 wK36 ||| fL63 wK35 wK34 ||| fL64 wK34 wK33 ||| fL65 wK33 wK32 ||| fL66 wK32 0 ||| fL88 0 wK9 ||| fL90 wK8 wK7 ||| fL91 wK7 wK6 ||| fL93 wK5 wK4 ||| fL94 wK4 wK3 ||| fL96 wK2 wK1 ||| fL98 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,fL33,fL34,fL57,fL58,fL59,fL60,fL61,fL63,fL64,fL65,fL66,fL88,fL90,fL91,fL93,fL94,fL96,fL98,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL99 : Nat := (show Entry (keep (fL0 wK99 wK98 ||| fL1 wK98 wK97 ||| fL2 wK97 wK96 ||| fL3 wK96 0 ||| fL26 wK73 wK72 ||| fL27 wK72 wK71 ||| fL28 wK71 wK70 ||| fL29 wK70 wK69 ||| fL30 wK69 wK68 ||| fL31 wK68 wK67 ||| fL32 wK67 wK66 ||| fL33 wK66 wK65 ||| fL34 wK65 wK64 ||| fL35 wK64 0 ||| fL58 wK41 wK40 ||| fL59 wK40 wK39 ||| fL60 wK39 wK38 ||| fL61 wK38 wK37 ||| fL63 wK36 wK35 ||| fL64 wK35 wK34 ||| fL65 wK34 wK33 ||| fL66 wK33 wK32 ||| fL67 wK32 0 ||| fL90 wK9 wK8 ||| fL91 wK8 wK7 ||| fL93 wK6 wK5 ||| fL94 wK5 wK4 ||| fL96 wK3 wK2 ||| fL98 wK1 wK0 ||| fL99 wK0 0)) from by
  dsimp [fL0,fL1,fL2,fL26,fL27,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL58,fL59,fL60,fL61,fL63,fL64,fL65,fL66,fL67,fL90,fL91,fL93,fL94,fL96,fL98,fL99,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL100 : Nat := (show Entry (keep (fL0 wK100 wK99 ||| fL1 wK99 wK98 ||| fL2 wK98 wK97 ||| fL3 wK97 wK96 ||| fL4 wK96 0 ||| fL27 wK73 wK72 ||| fL28 wK72 wK71 ||| fL29 wK71 wK70 ||| fL30 wK70 wK69 ||| fL31 wK69 wK68 ||| fL32 wK68 wK67 ||| fL33 wK67 wK66 ||| fL34 wK66 wK65 ||| fL35 wK65 wK64 ||| fL36 wK64 0 ||| fL58 0 wK41 ||| fL59 wK41 wK40 ||| fL60 wK40 wK39 ||| fL61 wK39 wK38 ||| fL63 wK37 wK36 ||| fL64 wK36 wK35 ||| fL65 wK35 wK34 ||| fL66 wK34 wK33 ||| fL67 wK33 wK32 ||| fL91 wK9 wK8 ||| fL93 wK7 wK6 ||| fL94 wK6 wK5 ||| fL96 wK4 wK3 ||| fL98 wK2 wK1 ||| fL99 wK1 wK0)) from by
  dsimp [fL0,fL1,fL2,fL27,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL4,fL58,fL59,fL60,fL61,fL63,fL64,fL65,fL66,fL67,fL91,fL93,fL94,fL96,fL98,fL99,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL101 : Nat := (show Entry (keep (fL0 wK101 wK100 ||| fL1 wK100 wK99 ||| fL2 wK99 wK98 ||| fL3 wK98 wK97 ||| fL4 wK97 wK96 ||| fL5 wK96 0 ||| fL28 wK73 wK72 ||| fL29 wK72 wK71 ||| fL30 wK71 wK70 ||| fL31 wK70 wK69 ||| fL32 wK69 wK68 ||| fL33 wK68 wK67 ||| fL34 wK67 wK66 ||| fL35 wK66 wK65 ||| fL36 wK65 wK64 ||| fL37 wK64 0 ||| fL59 0 wK41 ||| fL60 wK41 wK40 ||| fL61 wK40 wK39 ||| fL63 wK38 wK37 ||| fL64 wK37 wK36 ||| fL65 wK36 wK35 ||| fL66 wK35 wK34 ||| fL67 wK34 wK33 ||| fL69 wK32 0 ||| fL91 0 wK9 ||| fL93 wK8 wK7 ||| fL94 wK7 wK6 ||| fL96 wK5 wK4 ||| fL98 wK3 wK2 ||| fL99 wK2 wK1 ||| fL101 wK0 0)) from by
  dsimp [fL0,fL1,fL101,fL2,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL4,fL5,fL59,fL60,fL61,fL63,fL64,fL65,fL66,fL67,fL69,fL91,fL93,fL94,fL96,fL98,fL99,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL102 : Nat := (show Entry (keep (fL0 wK102 wK101 ||| fL1 wK101 wK100 ||| fL2 wK100 wK99 ||| fL3 wK99 wK98 ||| fL4 wK98 wK97 ||| fL5 wK97 wK96 ||| fL6 wK96 0 ||| fL29 wK73 wK72 ||| fL30 wK72 wK71 ||| fL31 wK71 wK70 ||| fL32 wK70 wK69 ||| fL33 wK69 wK68 ||| fL34 wK68 wK67 ||| fL35 wK67 wK66 ||| fL36 wK66 wK65 ||| fL37 wK65 wK64 ||| fL38 wK64 0 ||| fL60 0 wK41 ||| fL61 wK41 wK40 ||| fL63 wK39 wK38 ||| fL64 wK38 wK37 ||| fL65 wK37 wK36 ||| fL66 wK36 wK35 ||| fL67 wK35 wK34 ||| fL69 wK33 wK32 ||| fL70 wK32 0 ||| fL93 wK9 wK8 ||| fL94 wK8 wK7 ||| fL96 wK6 wK5 ||| fL98 wK4 wK3 ||| fL99 wK3 wK2 ||| fL101 wK1 wK0)) from by
  dsimp [fL0,fL1,fL101,fL2,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL4,fL5,fL6,fL60,fL61,fL63,fL64,fL65,fL66,fL67,fL69,fL70,fL93,fL94,fL96,fL98,fL99,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL103 : Nat := (show Entry (keep (fL0 wK103 wK102 ||| fL1 wK102 wK101 ||| fL2 wK101 wK100 ||| fL3 wK100 wK99 ||| fL4 wK99 wK98 ||| fL5 wK98 wK97 ||| fL6 wK97 wK96 ||| fL7 wK96 0 ||| fL30 wK73 wK72 ||| fL31 wK72 wK71 ||| fL32 wK71 wK70 ||| fL33 wK70 wK69 ||| fL34 wK69 wK68 ||| fL35 wK68 wK67 ||| fL36 wK67 wK66 ||| fL37 wK66 wK65 ||| fL38 wK65 wK64 ||| fL39 wK64 0 ||| fL61 0 wK41 ||| fL63 wK40 wK39 ||| fL64 wK39 wK38 ||| fL65 wK38 wK37 ||| fL66 wK37 wK36 ||| fL67 wK36 wK35 ||| fL69 wK34 wK33 ||| fL70 wK33 wK32 ||| fL71 wK32 0 ||| fL94 wK9 wK8 ||| fL96 wK7 wK6 ||| fL98 wK5 wK4 ||| fL99 wK4 wK3 ||| fL101 wK2 wK1 ||| fL103 wK0 0)) from by
  dsimp [fL0,fL1,fL101,fL103,fL2,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL5,fL6,fL61,fL63,fL64,fL65,fL66,fL67,fL69,fL7,fL70,fL71,fL94,fL96,fL98,fL99,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL104 : Nat := (show Entry (keep (fL0 wK104 wK103 ||| fL1 wK103 wK102 ||| fL2 wK102 wK101 ||| fL3 wK101 wK100 ||| fL4 wK100 wK99 ||| fL5 wK99 wK98 ||| fL6 wK98 wK97 ||| fL7 wK97 wK96 ||| fL8 wK96 0 ||| fL31 wK73 wK72 ||| fL32 wK72 wK71 ||| fL33 wK71 wK70 ||| fL34 wK70 wK69 ||| fL35 wK69 wK68 ||| fL36 wK68 wK67 ||| fL37 wK67 wK66 ||| fL38 wK66 wK65 ||| fL39 wK65 wK64 ||| fL40 wK64 0 ||| fL63 wK41 wK40 ||| fL64 wK40 wK39 ||| fL65 wK39 wK38 ||| fL66 wK38 wK37 ||| fL67 wK37 wK36 ||| fL69 wK35 wK34 ||| fL70 wK34 wK33 ||| fL71 wK33 wK32 ||| fL94 0 wK9 ||| fL96 wK8 wK7 ||| fL98 wK6 wK5 ||| fL99 wK5 wK4 ||| fL101 wK3 wK2 ||| fL103 wK1 wK0 ||| fL104 wK0 0)) from by
  dsimp [fL0,fL1,fL101,fL103,fL104,fL2,fL3,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL5,fL6,fL63,fL64,fL65,fL66,fL67,fL69,fL7,fL70,fL71,fL8,fL94,fL96,fL98,fL99,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL105 : Nat := (show Entry (keep (fL0 wK105 wK104 ||| fL1 wK104 wK103 ||| fL2 wK103 wK102 ||| fL3 wK102 wK101 ||| fL4 wK101 wK100 ||| fL5 wK100 wK99 ||| fL6 wK99 wK98 ||| fL7 wK98 wK97 ||| fL8 wK97 wK96 ||| fL9 wK96 0 ||| fL32 wK73 wK72 ||| fL33 wK72 wK71 ||| fL34 wK71 wK70 ||| fL35 wK70 wK69 ||| fL36 wK69 wK68 ||| fL37 wK68 wK67 ||| fL38 wK67 wK66 ||| fL39 wK66 wK65 ||| fL40 wK65 wK64 ||| fL41 wK64 0 ||| fL64 wK41 wK40 ||| fL65 wK40 wK39 ||| fL66 wK39 wK38 ||| fL67 wK38 wK37 ||| fL69 wK36 wK35 ||| fL70 wK35 wK34 ||| fL71 wK34 wK33 ||| fL73 wK32 0 ||| fL96 wK9 wK8 ||| fL98 wK7 wK6 ||| fL99 wK6 wK5 ||| fL101 wK4 wK3 ||| fL103 wK2 wK1 ||| fL104 wK1 wK0)) from by
  dsimp [fL0,fL1,fL101,fL103,fL104,fL2,fL3,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL5,fL6,fL64,fL65,fL66,fL67,fL69,fL7,fL70,fL71,fL73,fL8,fL9,fL96,fL98,fL99,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL106 : Nat := (show Entry (keep (fL1 wK105 wK104 ||| fL2 wK104 wK103 ||| fL3 wK103 wK102 ||| fL4 wK102 wK101 ||| fL5 wK101 wK100 ||| fL6 wK100 wK99 ||| fL7 wK99 wK98 ||| fL8 wK98 wK97 ||| fL9 wK97 wK96 ||| fL10 wK96 0 ||| fL33 wK73 wK72 ||| fL34 wK72 wK71 ||| fL35 wK71 wK70 ||| fL36 wK70 wK69 ||| fL37 wK69 wK68 ||| fL38 wK68 wK67 ||| fL39 wK67 wK66 ||| fL40 wK66 wK65 ||| fL41 wK65 wK64 ||| fL42 wK64 0 ||| fL65 wK41 wK40 ||| fL66 wK40 wK39 ||| fL67 wK39 wK38 ||| fL69 wK37 wK36 ||| fL70 wK36 wK35 ||| fL71 wK35 wK34 ||| fL73 wK33 wK32 ||| fL74 wK32 0 ||| fL98 wK8 wK7 ||| fL99 wK7 wK6 ||| fL101 wK5 wK4 ||| fL103 wK3 wK2 ||| fL104 wK2 wK1 ||| fL106 wK0 0)) from by
  dsimp [fL1,fL10,fL101,fL103,fL104,fL106,fL2,fL3,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL5,fL6,fL65,fL66,fL67,fL69,fL7,fL70,fL71,fL73,fL74,fL8,fL9,fL98,fL99,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL107 : Nat := (show Entry (keep (fL2 wK105 wK104 ||| fL3 wK104 wK103 ||| fL4 wK103 wK102 ||| fL5 wK102 wK101 ||| fL6 wK101 wK100 ||| fL7 wK100 wK99 ||| fL8 wK99 wK98 ||| fL9 wK98 wK97 ||| fL10 wK97 wK96 ||| fL11 wK96 0 ||| fL34 wK73 wK72 ||| fL35 wK72 wK71 ||| fL36 wK71 wK70 ||| fL37 wK70 wK69 ||| fL38 wK69 wK68 ||| fL39 wK68 wK67 ||| fL40 wK67 wK66 ||| fL41 wK66 wK65 ||| fL42 wK65 wK64 ||| fL43 wK64 0 ||| fL66 wK41 wK40 ||| fL67 wK40 wK39 ||| fL69 wK38 wK37 ||| fL70 wK37 wK36 ||| fL71 wK36 wK35 ||| fL73 wK34 wK33 ||| fL74 wK33 wK32 ||| fL75 wK32 0 ||| fL98 wK9 wK8 ||| fL99 wK8 wK7 ||| fL101 wK6 wK5 ||| fL103 wK4 wK3 ||| fL104 wK3 wK2 ||| fL106 wK1 wK0)) from by
  dsimp [fL10,fL101,fL103,fL104,fL106,fL11,fL2,fL3,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL5,fL6,fL66,fL67,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL8,fL9,fL98,fL99,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL108 : Nat := (show Entry (keep (fL3 wK105 wK104 ||| fL4 wK104 wK103 ||| fL5 wK103 wK102 ||| fL6 wK102 wK101 ||| fL7 wK101 wK100 ||| fL8 wK100 wK99 ||| fL9 wK99 wK98 ||| fL10 wK98 wK97 ||| fL11 wK97 wK96 ||| fL12 wK96 0 ||| fL35 wK73 wK72 ||| fL36 wK72 wK71 ||| fL37 wK71 wK70 ||| fL38 wK70 wK69 ||| fL39 wK69 wK68 ||| fL40 wK68 wK67 ||| fL41 wK67 wK66 ||| fL42 wK66 wK65 ||| fL43 wK65 wK64 ||| fL44 wK64 0 ||| fL66 0 wK41 ||| fL67 wK41 wK40 ||| fL69 wK39 wK38 ||| fL70 wK38 wK37 ||| fL71 wK37 wK36 ||| fL73 wK35 wK34 ||| fL74 wK34 wK33 ||| fL75 wK33 wK32 ||| fL99 wK9 wK8 ||| fL101 wK7 wK6 ||| fL103 wK5 wK4 ||| fL104 wK4 wK3 ||| fL106 wK2 wK1 ||| fL108 wK0 0)) from by
  dsimp [fL10,fL101,fL103,fL104,fL106,fL108,fL11,fL12,fL3,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL44,fL5,fL6,fL66,fL67,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL8,fL9,fL99,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL109 : Nat := (show Entry (keep (fL4 wK105 wK104 ||| fL5 wK104 wK103 ||| fL6 wK103 wK102 ||| fL7 wK102 wK101 ||| fL8 wK101 wK100 ||| fL9 wK100 wK99 ||| fL10 wK99 wK98 ||| fL11 wK98 wK97 ||| fL12 wK97 wK96 ||| fL13 wK96 0 ||| fL36 wK73 wK72 ||| fL37 wK72 wK71 ||| fL38 wK71 wK70 ||| fL39 wK70 wK69 ||| fL40 wK69 wK68 ||| fL41 wK68 wK67 ||| fL42 wK67 wK66 ||| fL43 wK66 wK65 ||| fL44 wK65 wK64 ||| fL45 wK64 0 ||| fL67 0 wK41 ||| fL69 wK40 wK39 ||| fL70 wK39 wK38 ||| fL71 wK38 wK37 ||| fL73 wK36 wK35 ||| fL74 wK35 wK34 ||| fL75 wK34 wK33 ||| fL77 wK32 0 ||| fL99 0 wK9 ||| fL101 wK8 wK7 ||| fL103 wK6 wK5 ||| fL104 wK5 wK4 ||| fL106 wK3 wK2 ||| fL108 wK1 wK0)) from by
  dsimp [fL10,fL101,fL103,fL104,fL106,fL108,fL11,fL12,fL13,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL44,fL45,fL5,fL6,fL67,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL77,fL8,fL9,fL99,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL110 : Nat := (show Entry (keep (fL5 wK105 wK104 ||| fL6 wK104 wK103 ||| fL7 wK103 wK102 ||| fL8 wK102 wK101 ||| fL9 wK101 wK100 ||| fL10 wK100 wK99 ||| fL11 wK99 wK98 ||| fL12 wK98 wK97 ||| fL13 wK97 wK96 ||| fL14 wK96 0 ||| fL37 wK73 wK72 ||| fL38 wK72 wK71 ||| fL39 wK71 wK70 ||| fL40 wK70 wK69 ||| fL41 wK69 wK68 ||| fL42 wK68 wK67 ||| fL43 wK67 wK66 ||| fL44 wK66 wK65 ||| fL45 wK65 wK64 ||| fL46 wK64 0 ||| fL69 wK41 wK40 ||| fL70 wK40 wK39 ||| fL71 wK39 wK38 ||| fL73 wK37 wK36 ||| fL74 wK36 wK35 ||| fL75 wK35 wK34 ||| fL77 wK33 wK32 ||| fL78 wK32 0 ||| fL101 wK9 wK8 ||| fL103 wK7 wK6 ||| fL104 wK6 wK5 ||| fL106 wK4 wK3 ||| fL108 wK2 wK1 ||| fL110 wK0 0)) from by
  dsimp [fL10,fL101,fL103,fL104,fL106,fL108,fL11,fL110,fL12,fL13,fL14,fL37,fL38,fL39,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL5,fL6,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL77,fL78,fL8,fL9,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL111 : Nat := (show Entry (keep (fL6 wK105 wK104 ||| fL7 wK104 wK103 ||| fL8 wK103 wK102 ||| fL9 wK102 wK101 ||| fL10 wK101 wK100 ||| fL11 wK100 wK99 ||| fL12 wK99 wK98 ||| fL13 wK98 wK97 ||| fL14 wK97 wK96 ||| fL15 wK96 0 ||| fL38 wK73 wK72 ||| fL39 wK72 wK71 ||| fL40 wK71 wK70 ||| fL41 wK70 wK69 ||| fL42 wK69 wK68 ||| fL43 wK68 wK67 ||| fL44 wK67 wK66 ||| fL45 wK66 wK65 ||| fL46 wK65 wK64 ||| fL47 wK64 0 ||| fL70 wK41 wK40 ||| fL71 wK40 wK39 ||| fL73 wK38 wK37 ||| fL74 wK37 wK36 ||| fL75 wK36 wK35 ||| fL77 wK34 wK33 ||| fL78 wK33 wK32 ||| fL79 wK32 0 ||| fL103 wK8 wK7 ||| fL104 wK7 wK6 ||| fL106 wK5 wK4 ||| fL108 wK3 wK2 ||| fL110 wK1 wK0 ||| fL111 wK0 0)) from by
  dsimp [fL10,fL103,fL104,fL106,fL108,fL11,fL110,fL111,fL12,fL13,fL14,fL15,fL38,fL39,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL6,fL7,fL70,fL71,fL73,fL74,fL75,fL77,fL78,fL79,fL8,fL9,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL112 : Nat := (show Entry (keep (fL7 wK105 wK104 ||| fL8 wK104 wK103 ||| fL9 wK103 wK102 ||| fL10 wK102 wK101 ||| fL11 wK101 wK100 ||| fL12 wK100 wK99 ||| fL13 wK99 wK98 ||| fL14 wK98 wK97 ||| fL15 wK97 wK96 ||| fL16 wK96 0 ||| fL39 wK73 wK72 ||| fL40 wK72 wK71 ||| fL41 wK71 wK70 ||| fL42 wK70 wK69 ||| fL43 wK69 wK68 ||| fL44 wK68 wK67 ||| fL45 wK67 wK66 ||| fL46 wK66 wK65 ||| fL47 wK65 wK64 ||| fL48 wK64 0 ||| fL71 wK41 wK40 ||| fL73 wK39 wK38 ||| fL74 wK38 wK37 ||| fL75 wK37 wK36 ||| fL77 wK35 wK34 ||| fL78 wK34 wK33 ||| fL79 wK33 wK32 ||| fL103 wK9 wK8 ||| fL104 wK8 wK7 ||| fL106 wK6 wK5 ||| fL108 wK4 wK3 ||| fL110 wK2 wK1 ||| fL111 wK1 wK0)) from by
  dsimp [fL10,fL103,fL104,fL106,fL108,fL11,fL110,fL111,fL12,fL13,fL14,fL15,fL16,fL39,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL7,fL71,fL73,fL74,fL75,fL77,fL78,fL79,fL8,fL9,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL113 : Nat := (show Entry (keep (fL8 wK105 wK104 ||| fL9 wK104 wK103 ||| fL10 wK103 wK102 ||| fL11 wK102 wK101 ||| fL12 wK101 wK100 ||| fL13 wK100 wK99 ||| fL14 wK99 wK98 ||| fL15 wK98 wK97 ||| fL16 wK97 wK96 ||| fL17 wK96 0 ||| fL40 wK73 wK72 ||| fL41 wK72 wK71 ||| fL42 wK71 wK70 ||| fL43 wK70 wK69 ||| fL44 wK69 wK68 ||| fL45 wK68 wK67 ||| fL46 wK67 wK66 ||| fL47 wK66 wK65 ||| fL48 wK65 wK64 ||| fL49 wK64 0 ||| fL71 0 wK41 ||| fL73 wK40 wK39 ||| fL74 wK39 wK38 ||| fL75 wK38 wK37 ||| fL77 wK36 wK35 ||| fL78 wK35 wK34 ||| fL79 wK34 wK33 ||| fL81 wK32 0 ||| fL104 wK9 wK8 ||| fL106 wK7 wK6 ||| fL108 wK5 wK4 ||| fL110 wK3 wK2 ||| fL111 wK2 wK1 ||| fL113 wK0 0)) from by
  dsimp [fL10,fL104,fL106,fL108,fL11,fL110,fL111,fL113,fL12,fL13,fL14,fL15,fL16,fL17,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL71,fL73,fL74,fL75,fL77,fL78,fL79,fL8,fL81,fL9,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL114 : Nat := (show Entry (keep (fL9 wK105 wK104 ||| fL10 wK104 wK103 ||| fL11 wK103 wK102 ||| fL12 wK102 wK101 ||| fL13 wK101 wK100 ||| fL14 wK100 wK99 ||| fL15 wK99 wK98 ||| fL16 wK98 wK97 ||| fL17 wK97 wK96 ||| fL18 wK96 0 ||| fL41 wK73 wK72 ||| fL42 wK72 wK71 ||| fL43 wK71 wK70 ||| fL44 wK70 wK69 ||| fL45 wK69 wK68 ||| fL46 wK68 wK67 ||| fL47 wK67 wK66 ||| fL48 wK66 wK65 ||| fL49 wK65 wK64 ||| fL50 wK64 0 ||| fL73 wK41 wK40 ||| fL74 wK40 wK39 ||| fL75 wK39 wK38 ||| fL77 wK37 wK36 ||| fL78 wK36 wK35 ||| fL79 wK35 wK34 ||| fL81 wK33 wK32 ||| fL82 wK32 0 ||| fL104 0 wK9 ||| fL106 wK8 wK7 ||| fL108 wK6 wK5 ||| fL110 wK4 wK3 ||| fL111 wK3 wK2 ||| fL113 wK1 wK0)) from by
  dsimp [fL10,fL104,fL106,fL108,fL11,fL110,fL111,fL113,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL73,fL74,fL75,fL77,fL78,fL79,fL81,fL82,fL9,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL115 : Nat := (show Entry (keep (fL10 wK105 wK104 ||| fL11 wK104 wK103 ||| fL12 wK103 wK102 ||| fL13 wK102 wK101 ||| fL14 wK101 wK100 ||| fL15 wK100 wK99 ||| fL16 wK99 wK98 ||| fL17 wK98 wK97 ||| fL18 wK97 wK96 ||| fL19 wK96 0 ||| fL42 wK73 wK72 ||| fL43 wK72 wK71 ||| fL44 wK71 wK70 ||| fL45 wK70 wK69 ||| fL46 wK69 wK68 ||| fL47 wK68 wK67 ||| fL48 wK67 wK66 ||| fL49 wK66 wK65 ||| fL50 wK65 wK64 ||| fL51 wK64 0 ||| fL74 wK41 wK40 ||| fL75 wK40 wK39 ||| fL77 wK38 wK37 ||| fL78 wK37 wK36 ||| fL79 wK36 wK35 ||| fL81 wK34 wK33 ||| fL82 wK33 wK32 ||| fL106 wK9 wK8 ||| fL108 wK7 wK6 ||| fL110 wK5 wK4 ||| fL111 wK4 wK3 ||| fL113 wK2 wK1 ||| fL115 wK0 0)) from by
  dsimp [fL10,fL106,fL108,fL11,fL110,fL111,fL113,fL115,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL74,fL75,fL77,fL78,fL79,fL81,fL82,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL116 : Nat := (show Entry (keep (fL11 wK105 wK104 ||| fL12 wK104 wK103 ||| fL13 wK103 wK102 ||| fL14 wK102 wK101 ||| fL15 wK101 wK100 ||| fL16 wK100 wK99 ||| fL17 wK99 wK98 ||| fL18 wK98 wK97 ||| fL19 wK97 wK96 ||| fL20 wK96 0 ||| fL43 wK73 wK72 ||| fL44 wK72 wK71 ||| fL45 wK71 wK70 ||| fL46 wK70 wK69 ||| fL47 wK69 wK68 ||| fL48 wK68 wK67 ||| fL49 wK67 wK66 ||| fL50 wK66 wK65 ||| fL51 wK65 wK64 ||| fL52 wK64 0 ||| fL75 wK41 wK40 ||| fL77 wK39 wK38 ||| fL78 wK38 wK37 ||| fL79 wK37 wK36 ||| fL81 wK35 wK34 ||| fL82 wK34 wK33 ||| fL84 wK32 0 ||| fL106 0 wK9 ||| fL108 wK8 wK7 ||| fL110 wK6 wK5 ||| fL111 wK5 wK4 ||| fL113 wK3 wK2 ||| fL115 wK1 wK0)) from by
  dsimp [fL106,fL108,fL11,fL110,fL111,fL113,fL115,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL75,fL77,fL78,fL79,fL81,fL82,fL84,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL117 : Nat := (show Entry (keep (fL12 wK105 wK104 ||| fL13 wK104 wK103 ||| fL14 wK103 wK102 ||| fL15 wK102 wK101 ||| fL16 wK101 wK100 ||| fL17 wK100 wK99 ||| fL18 wK99 wK98 ||| fL19 wK98 wK97 ||| fL20 wK97 wK96 ||| fL21 wK96 0 ||| fL44 wK73 wK72 ||| fL45 wK72 wK71 ||| fL46 wK71 wK70 ||| fL47 wK70 wK69 ||| fL48 wK69 wK68 ||| fL49 wK68 wK67 ||| fL50 wK67 wK66 ||| fL51 wK66 wK65 ||| fL52 wK65 wK64 ||| fL53 wK64 0 ||| fL75 0 wK41 ||| fL77 wK40 wK39 ||| fL78 wK39 wK38 ||| fL79 wK38 wK37 ||| fL81 wK36 wK35 ||| fL82 wK35 wK34 ||| fL84 wK33 wK32 ||| fL85 wK32 0 ||| fL108 wK9 wK8 ||| fL110 wK7 wK6 ||| fL111 wK6 wK5 ||| fL113 wK4 wK3 ||| fL115 wK2 wK1 ||| fL117 wK0 0)) from by
  dsimp [fL108,fL110,fL111,fL113,fL115,fL117,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL75,fL77,fL78,fL79,fL81,fL82,fL84,fL85,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL118 : Nat := (show Entry (keep (fL13 wK105 wK104 ||| fL14 wK104 wK103 ||| fL15 wK103 wK102 ||| fL16 wK102 wK101 ||| fL17 wK101 wK100 ||| fL18 wK100 wK99 ||| fL19 wK99 wK98 ||| fL20 wK98 wK97 ||| fL21 wK97 wK96 ||| fL22 wK96 0 ||| fL45 wK73 wK72 ||| fL46 wK72 wK71 ||| fL47 wK71 wK70 ||| fL48 wK70 wK69 ||| fL49 wK69 wK68 ||| fL50 wK68 wK67 ||| fL51 wK67 wK66 ||| fL52 wK66 wK65 ||| fL53 wK65 wK64 ||| fL54 wK64 0 ||| fL77 wK41 wK40 ||| fL78 wK40 wK39 ||| fL79 wK39 wK38 ||| fL81 wK37 wK36 ||| fL82 wK36 wK35 ||| fL84 wK34 wK33 ||| fL85 wK33 wK32 ||| fL110 wK8 wK7 ||| fL111 wK7 wK6 ||| fL113 wK5 wK4 ||| fL115 wK3 wK2 ||| fL117 wK1 wK0)) from by
  dsimp [fL110,fL111,fL113,fL115,fL117,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL77,fL78,fL79,fL81,fL82,fL84,fL85,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL119 : Nat := (show Entry (keep (fL14 wK105 wK104 ||| fL15 wK104 wK103 ||| fL16 wK103 wK102 ||| fL17 wK102 wK101 ||| fL18 wK101 wK100 ||| fL19 wK100 wK99 ||| fL20 wK99 wK98 ||| fL21 wK98 wK97 ||| fL22 wK97 wK96 ||| fL23 wK96 0 ||| fL46 wK73 wK72 ||| fL47 wK72 wK71 ||| fL48 wK71 wK70 ||| fL49 wK70 wK69 ||| fL50 wK69 wK68 ||| fL51 wK68 wK67 ||| fL52 wK67 wK66 ||| fL53 wK66 wK65 ||| fL54 wK65 wK64 ||| fL55 wK64 0 ||| fL78 wK41 wK40 ||| fL79 wK40 wK39 ||| fL81 wK38 wK37 ||| fL82 wK37 wK36 ||| fL84 wK35 wK34 ||| fL85 wK34 wK33 ||| fL87 wK32 0 ||| fL110 wK9 wK8 ||| fL111 wK8 wK7 ||| fL113 wK6 wK5 ||| fL115 wK4 wK3 ||| fL117 wK2 wK1 ||| fL119 wK0 0)) from by
  dsimp [fL110,fL111,fL113,fL115,fL117,fL119,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL78,fL79,fL81,fL82,fL84,fL85,fL87,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL120 : Nat := (show Entry (keep (fL15 wK105 wK104 ||| fL16 wK104 wK103 ||| fL17 wK103 wK102 ||| fL18 wK102 wK101 ||| fL19 wK101 wK100 ||| fL20 wK100 wK99 ||| fL21 wK99 wK98 ||| fL22 wK98 wK97 ||| fL23 wK97 wK96 ||| fL24 wK96 0 ||| fL47 wK73 wK72 ||| fL48 wK72 wK71 ||| fL49 wK71 wK70 ||| fL50 wK70 wK69 ||| fL51 wK69 wK68 ||| fL52 wK68 wK67 ||| fL53 wK67 wK66 ||| fL54 wK66 wK65 ||| fL55 wK65 wK64 ||| fL56 wK64 0 ||| fL79 wK41 wK40 ||| fL81 wK39 wK38 ||| fL82 wK38 wK37 ||| fL84 wK36 wK35 ||| fL85 wK35 wK34 ||| fL87 wK33 wK32 ||| fL88 wK32 0 ||| fL111 wK9 wK8 ||| fL113 wK7 wK6 ||| fL115 wK5 wK4 ||| fL117 wK3 wK2 ||| fL119 wK1 wK0)) from by
  dsimp [fL111,fL113,fL115,fL117,fL119,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL79,fL81,fL82,fL84,fL85,fL87,fL88,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL121 : Nat := (show Entry (keep (fL16 wK105 wK104 ||| fL17 wK104 wK103 ||| fL18 wK103 wK102 ||| fL19 wK102 wK101 ||| fL20 wK101 wK100 ||| fL21 wK100 wK99 ||| fL22 wK99 wK98 ||| fL23 wK98 wK97 ||| fL24 wK97 wK96 ||| fL25 wK96 0 ||| fL48 wK73 wK72 ||| fL49 wK72 wK71 ||| fL50 wK71 wK70 ||| fL51 wK70 wK69 ||| fL52 wK69 wK68 ||| fL53 wK68 wK67 ||| fL54 wK67 wK66 ||| fL55 wK66 wK65 ||| fL56 wK65 wK64 ||| fL57 wK64 0 ||| fL79 0 wK41 ||| fL81 wK40 wK39 ||| fL82 wK39 wK38 ||| fL84 wK37 wK36 ||| fL85 wK36 wK35 ||| fL87 wK34 wK33 ||| fL88 wK33 wK32 ||| fL111 0 wK9 ||| fL113 wK8 wK7 ||| fL115 wK6 wK5 ||| fL117 wK4 wK3 ||| fL119 wK2 wK1 ||| fL121 wK0 0)) from by
  dsimp [fL111,fL113,fL115,fL117,fL119,fL121,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL79,fL81,fL82,fL84,fL85,fL87,fL88,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL122 : Nat := (show Entry (keep (fL17 wK105 wK104 ||| fL18 wK104 wK103 ||| fL19 wK103 wK102 ||| fL20 wK102 wK101 ||| fL21 wK101 wK100 ||| fL22 wK100 wK99 ||| fL23 wK99 wK98 ||| fL24 wK98 wK97 ||| fL25 wK97 wK96 ||| fL26 wK96 0 ||| fL49 wK73 wK72 ||| fL50 wK72 wK71 ||| fL51 wK71 wK70 ||| fL52 wK70 wK69 ||| fL53 wK69 wK68 ||| fL54 wK68 wK67 ||| fL55 wK67 wK66 ||| fL56 wK66 wK65 ||| fL57 wK65 wK64 ||| fL58 wK64 0 ||| fL81 wK41 wK40 ||| fL82 wK40 wK39 ||| fL84 wK38 wK37 ||| fL85 wK37 wK36 ||| fL87 wK35 wK34 ||| fL88 wK34 wK33 ||| fL90 wK32 0 ||| fL113 wK9 wK8 ||| fL115 wK7 wK6 ||| fL117 wK5 wK4 ||| fL119 wK3 wK2 ||| fL121 wK1 wK0)) from by
  dsimp [fL113,fL115,fL117,fL119,fL121,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL81,fL82,fL84,fL85,fL87,fL88,fL90,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL123 : Nat := (show Entry (keep (fL18 wK105 wK104 ||| fL19 wK104 wK103 ||| fL20 wK103 wK102 ||| fL21 wK102 wK101 ||| fL22 wK101 wK100 ||| fL23 wK100 wK99 ||| fL24 wK99 wK98 ||| fL25 wK98 wK97 ||| fL26 wK97 wK96 ||| fL27 wK96 0 ||| fL50 wK73 wK72 ||| fL51 wK72 wK71 ||| fL52 wK71 wK70 ||| fL53 wK70 wK69 ||| fL54 wK69 wK68 ||| fL55 wK68 wK67 ||| fL56 wK67 wK66 ||| fL57 wK66 wK65 ||| fL58 wK65 wK64 ||| fL59 wK64 0 ||| fL82 wK41 wK40 ||| fL84 wK39 wK38 ||| fL85 wK38 wK37 ||| fL87 wK36 wK35 ||| fL88 wK35 wK34 ||| fL90 wK33 wK32 ||| fL91 wK32 0 ||| fL113 0 wK9 ||| fL115 wK8 wK7 ||| fL117 wK6 wK5 ||| fL119 wK4 wK3 ||| fL121 wK2 wK1 ||| fL123 wK0 0)) from by
  dsimp [fL113,fL115,fL117,fL119,fL121,fL123,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL82,fL84,fL85,fL87,fL88,fL90,fL91,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL124 : Nat := (show Entry (keep (fL19 wK105 wK104 ||| fL20 wK104 wK103 ||| fL21 wK103 wK102 ||| fL22 wK102 wK101 ||| fL23 wK101 wK100 ||| fL24 wK100 wK99 ||| fL25 wK99 wK98 ||| fL26 wK98 wK97 ||| fL27 wK97 wK96 ||| fL28 wK96 0 ||| fL51 wK73 wK72 ||| fL52 wK72 wK71 ||| fL53 wK71 wK70 ||| fL54 wK70 wK69 ||| fL55 wK69 wK68 ||| fL56 wK68 wK67 ||| fL57 wK67 wK66 ||| fL58 wK66 wK65 ||| fL59 wK65 wK64 ||| fL60 wK64 0 ||| fL82 0 wK41 ||| fL84 wK40 wK39 ||| fL85 wK39 wK38 ||| fL87 wK37 wK36 ||| fL88 wK36 wK35 ||| fL90 wK34 wK33 ||| fL91 wK33 wK32 ||| fL115 wK9 wK8 ||| fL117 wK7 wK6 ||| fL119 wK5 wK4 ||| fL121 wK3 wK2 ||| fL123 wK1 wK0)) from by
  dsimp [fL115,fL117,fL119,fL121,fL123,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL82,fL84,fL85,fL87,fL88,fL90,fL91,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL125 : Nat := (show Entry (keep (fL20 wK105 wK104 ||| fL21 wK104 wK103 ||| fL22 wK103 wK102 ||| fL23 wK102 wK101 ||| fL24 wK101 wK100 ||| fL25 wK100 wK99 ||| fL26 wK99 wK98 ||| fL27 wK98 wK97 ||| fL28 wK97 wK96 ||| fL29 wK96 0 ||| fL52 wK73 wK72 ||| fL53 wK72 wK71 ||| fL54 wK71 wK70 ||| fL55 wK70 wK69 ||| fL56 wK69 wK68 ||| fL57 wK68 wK67 ||| fL58 wK67 wK66 ||| fL59 wK66 wK65 ||| fL60 wK65 wK64 ||| fL61 wK64 0 ||| fL84 wK41 wK40 ||| fL85 wK40 wK39 ||| fL87 wK38 wK37 ||| fL88 wK37 wK36 ||| fL90 wK35 wK34 ||| fL91 wK34 wK33 ||| fL93 wK32 0 ||| fL115 0 wK9 ||| fL117 wK8 wK7 ||| fL119 wK6 wK5 ||| fL121 wK4 wK3 ||| fL123 wK2 wK1 ||| fL125 wK0 0)) from by
  dsimp [fL115,fL117,fL119,fL121,fL123,fL125,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL84,fL85,fL87,fL88,fL90,fL91,fL93,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL126 : Nat := (show Entry (keep (fL21 wK105 wK104 ||| fL22 wK104 wK103 ||| fL23 wK103 wK102 ||| fL24 wK102 wK101 ||| fL25 wK101 wK100 ||| fL26 wK100 wK99 ||| fL27 wK99 wK98 ||| fL28 wK98 wK97 ||| fL29 wK97 wK96 ||| fL30 wK96 0 ||| fL53 wK73 wK72 ||| fL54 wK72 wK71 ||| fL55 wK71 wK70 ||| fL56 wK70 wK69 ||| fL57 wK69 wK68 ||| fL58 wK68 wK67 ||| fL59 wK67 wK66 ||| fL60 wK66 wK65 ||| fL61 wK65 wK64 ||| fL85 wK41 wK40 ||| fL87 wK39 wK38 ||| fL88 wK38 wK37 ||| fL90 wK36 wK35 ||| fL91 wK35 wK34 ||| fL93 wK33 wK32 ||| fL94 wK32 0 ||| fL117 wK9 wK8 ||| fL119 wK7 wK6 ||| fL121 wK5 wK4 ||| fL123 wK3 wK2 ||| fL125 wK1 wK0)) from by
  dsimp [fL117,fL119,fL121,fL123,fL125,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL85,fL87,fL88,fL90,fL91,fL93,fL94,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL127 : Nat := (show Entry (keep (fL22 wK105 wK104 ||| fL23 wK104 wK103 ||| fL24 wK103 wK102 ||| fL25 wK102 wK101 ||| fL26 wK101 wK100 ||| fL27 wK100 wK99 ||| fL28 wK99 wK98 ||| fL29 wK98 wK97 ||| fL30 wK97 wK96 ||| fL31 wK96 0 ||| fL54 wK73 wK72 ||| fL55 wK72 wK71 ||| fL56 wK71 wK70 ||| fL57 wK70 wK69 ||| fL58 wK69 wK68 ||| fL59 wK68 wK67 ||| fL60 wK67 wK66 ||| fL61 wK66 wK65 ||| fL63 wK64 0 ||| fL85 0 wK41 ||| fL87 wK40 wK39 ||| fL88 wK39 wK38 ||| fL90 wK37 wK36 ||| fL91 wK36 wK35 ||| fL93 wK34 wK33 ||| fL94 wK33 wK32 ||| fL119 wK8 wK7 ||| fL121 wK6 wK5 ||| fL123 wK4 wK3 ||| fL125 wK2 wK1 ||| fL127 wK0 0)) from by
  dsimp [fL119,fL121,fL123,fL125,fL127,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL63,fL85,fL87,fL88,fL90,fL91,fL93,fL94,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep]
  exact save _).val
def rL : List Nat := [wL0,wL1,wL2,wL3,wL4,wL5,wL6,wL7,wL8,wL9,wL10,wL11,wL12,wL13,wL14,wL15,wL16,wL17,wL18,wL19,wL20,wL21,wL22,wL23,wL24,wL25,wL26,wL27,wL28,wL29,wL30,wL31,wL32,wL33,wL34,wL35,wL36,wL37,wL38,wL39,wL40,wL41,wL42,wL43,wL44,wL45,wL46,wL47,wL48,wL49,wL50,wL51,wL52,wL53,wL54,wL55,wL56,wL57,wL58,wL59,wL60,wL61,wL62,wL63,wL64,wL65,wL66,wL67,wL68,wL69,wL70,wL71,wL72,wL73,wL74,wL75,wL76,wL77,wL78,wL79,wL80,wL81,wL82,wL83,wL84,wL85,wL86,wL87,wL88,wL89,wL90,wL91,wL92,wL93,wL94,wL95,wL96,wL97,wL98,wL99,wL100,wL101,wL102,wL103,wL104,wL105,wL106,wL107,wL108,wL109,wL110,wL111,wL112,wL113,wL114,wL115,wL116,wL117,wL118,wL119,wL120,wL121,wL122,wL123,wL124,wL125,wL126,wL127]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tL : Segment 33554432 rK m0 rL 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hL : Holds 33554432 128 [m0,m13,m11,m5,m7,m6,m10,m16,m9,m12,m8] rL := stage _ _ (by decide) _ _ _ _ hK tL
#print axioms hL
def fM0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 16) ||| (a <<< 256) ||| (a <<< 4096) ||| (a <<< 65536) ||| (a <<< 1048576) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554416) ||| (b >>> 33554176) ||| (b >>> 33550336) ||| (b >>> 33488896) ||| (b >>> 32505856) ||| (b >>> 16777216)
def wM0 : Nat := (show Entry (keep (fM0 wL0 0)) from by
  dsimp [fM0,wL0,id,save,keep]
  exact save _).val
def wM1 : Nat := (show Entry (keep (fM0 wL1 wL0)) from by
  dsimp [fM0,wL1,wL0,id,save,keep]
  exact save _).val
def wM2 : Nat := (show Entry (keep (fM0 wL2 wL1)) from by
  dsimp [fM0,wL2,wL1,id,save,keep]
  exact save _).val
def wM3 : Nat := (show Entry (keep (fM0 wL3 wL2)) from by
  dsimp [fM0,wL3,wL2,id,save,keep]
  exact save _).val
def wM4 : Nat := (show Entry (keep (fM0 wL4 wL3)) from by
  dsimp [fM0,wL4,wL3,id,save,keep]
  exact save _).val
def wM5 : Nat := (show Entry (keep (fM0 wL5 wL4)) from by
  dsimp [fM0,wL5,wL4,id,save,keep]
  exact save _).val
def wM6 : Nat := (show Entry (keep (fM0 wL6 wL5)) from by
  dsimp [fM0,wL6,wL5,id,save,keep]
  exact save _).val
def wM7 : Nat := (show Entry (keep (fM0 wL7 wL6)) from by
  dsimp [fM0,wL7,wL6,id,save,keep]
  exact save _).val
def wM8 : Nat := (show Entry (keep (fM0 wL8 wL7 ||| wL0)) from by
  dsimp [fM0,wL8,wL7,wL0,id,save,keep]
  exact save _).val
def wM9 : Nat := (show Entry (keep (fM0 wL9 wL8 ||| wL1)) from by
  dsimp [fM0,wL9,wL8,wL1,id,save,keep]
  exact save _).val
def wM10 : Nat := (show Entry (keep (fM0 wL10 wL9 ||| wL2)) from by
  dsimp [fM0,wL10,wL9,wL2,id,save,keep]
  exact save _).val
def wM11 : Nat := (show Entry (keep (fM0 wL11 wL10 ||| wL3)) from by
  dsimp [fM0,wL11,wL10,wL3,id,save,keep]
  exact save _).val
def wM12 : Nat := (show Entry (keep (fM0 wL12 wL11 ||| wL4)) from by
  dsimp [fM0,wL12,wL11,wL4,id,save,keep]
  exact save _).val
def wM13 : Nat := (show Entry (keep (fM0 wL13 wL12 ||| wL5)) from by
  dsimp [fM0,wL13,wL12,wL5,id,save,keep]
  exact save _).val
def wM14 : Nat := (show Entry (keep (fM0 wL14 wL13 ||| wL6)) from by
  dsimp [fM0,wL14,wL13,wL6,id,save,keep]
  exact save _).val
def wM15 : Nat := (show Entry (keep (fM0 wL15 wL14 ||| wL7)) from by
  dsimp [fM0,wL15,wL14,wL7,id,save,keep]
  exact save _).val
def wM16 : Nat := (show Entry (keep (fM0 wL16 wL15 ||| wL8)) from by
  dsimp [fM0,wL16,wL15,wL8,id,save,keep]
  exact save _).val
def wM17 : Nat := (show Entry (keep (fM0 wL17 wL16 ||| wL9)) from by
  dsimp [fM0,wL17,wL16,wL9,id,save,keep]
  exact save _).val
def wM18 : Nat := (show Entry (keep (fM0 wL18 wL17 ||| wL10)) from by
  dsimp [fM0,wL18,wL17,wL10,id,save,keep]
  exact save _).val
def wM19 : Nat := (show Entry (keep (fM0 wL19 wL18 ||| wL11)) from by
  dsimp [fM0,wL19,wL18,wL11,id,save,keep]
  exact save _).val
def wM20 : Nat := (show Entry (keep (fM0 wL20 wL19 ||| wL12)) from by
  dsimp [fM0,wL20,wL19,wL12,id,save,keep]
  exact save _).val
def wM21 : Nat := (show Entry (keep (fM0 wL21 wL20 ||| wL13)) from by
  dsimp [fM0,wL21,wL20,wL13,id,save,keep]
  exact save _).val
def wM22 : Nat := (show Entry (keep (fM0 wL22 wL21 ||| wL14)) from by
  dsimp [fM0,wL22,wL21,wL14,id,save,keep]
  exact save _).val
def wM23 : Nat := (show Entry (keep (fM0 wL23 wL22 ||| wL15)) from by
  dsimp [fM0,wL23,wL22,wL15,id,save,keep]
  exact save _).val
def wM24 : Nat := (show Entry (keep (fM0 wL24 wL23 ||| wL16)) from by
  dsimp [fM0,wL24,wL23,wL16,id,save,keep]
  exact save _).val
def wM25 : Nat := (show Entry (keep (fM0 wL25 wL24 ||| wL17)) from by
  dsimp [fM0,wL25,wL24,wL17,id,save,keep]
  exact save _).val
def wM26 : Nat := (show Entry (keep (fM0 wL26 wL25 ||| wL18)) from by
  dsimp [fM0,wL26,wL25,wL18,id,save,keep]
  exact save _).val
def wM27 : Nat := (show Entry (keep (fM0 wL27 wL26 ||| wL19)) from by
  dsimp [fM0,wL27,wL26,wL19,id,save,keep]
  exact save _).val
def wM28 : Nat := (show Entry (keep (fM0 wL28 wL27 ||| wL20)) from by
  dsimp [fM0,wL28,wL27,wL20,id,save,keep]
  exact save _).val
def wM29 : Nat := (show Entry (keep (fM0 wL29 wL28 ||| wL21)) from by
  dsimp [fM0,wL29,wL28,wL21,id,save,keep]
  exact save _).val
def wM30 : Nat := (show Entry (keep (fM0 wL30 wL29 ||| wL22)) from by
  dsimp [fM0,wL30,wL29,wL22,id,save,keep]
  exact save _).val
def wM31 : Nat := (show Entry (keep (fM0 wL31 wL30 ||| wL23)) from by
  dsimp [fM0,wL31,wL30,wL23,id,save,keep]
  exact save _).val
def wM32 : Nat := (show Entry (keep (fM0 wL32 wL31 ||| wL24)) from by
  dsimp [fM0,wL32,wL31,wL24,id,save,keep]
  exact save _).val
def wM33 : Nat := (show Entry (keep (fM0 wL33 wL32 ||| wL25)) from by
  dsimp [fM0,wL33,wL32,wL25,id,save,keep]
  exact save _).val
def wM34 : Nat := (show Entry (keep (fM0 wL34 wL33 ||| wL26)) from by
  dsimp [fM0,wL34,wL33,wL26,id,save,keep]
  exact save _).val
def wM35 : Nat := (show Entry (keep (fM0 wL35 wL34 ||| wL27)) from by
  dsimp [fM0,wL35,wL34,wL27,id,save,keep]
  exact save _).val
def wM36 : Nat := (show Entry (keep (fM0 wL36 wL35 ||| wL28)) from by
  dsimp [fM0,wL36,wL35,wL28,id,save,keep]
  exact save _).val
def wM37 : Nat := (show Entry (keep (fM0 wL37 wL36 ||| wL29)) from by
  dsimp [fM0,wL37,wL36,wL29,id,save,keep]
  exact save _).val
def wM38 : Nat := (show Entry (keep (fM0 wL38 wL37 ||| wL30)) from by
  dsimp [fM0,wL38,wL37,wL30,id,save,keep]
  exact save _).val
def wM39 : Nat := (show Entry (keep (fM0 wL39 wL38 ||| wL31)) from by
  dsimp [fM0,wL39,wL38,wL31,id,save,keep]
  exact save _).val
def wM40 : Nat := (show Entry (keep (fM0 wL40 wL39 ||| wL32)) from by
  dsimp [fM0,wL40,wL39,wL32,id,save,keep]
  exact save _).val
def wM41 : Nat := (show Entry (keep (fM0 wL41 wL40 ||| wL33)) from by
  dsimp [fM0,wL41,wL40,wL33,id,save,keep]
  exact save _).val
def wM42 : Nat := (show Entry (keep (fM0 wL42 wL41 ||| wL34)) from by
  dsimp [fM0,wL42,wL41,wL34,id,save,keep]
  exact save _).val
def wM43 : Nat := (show Entry (keep (fM0 wL43 wL42 ||| wL35)) from by
  dsimp [fM0,wL43,wL42,wL35,id,save,keep]
  exact save _).val
def wM44 : Nat := (show Entry (keep (fM0 wL44 wL43 ||| wL36)) from by
  dsimp [fM0,wL44,wL43,wL36,id,save,keep]
  exact save _).val
def wM45 : Nat := (show Entry (keep (fM0 wL45 wL44 ||| wL37)) from by
  dsimp [fM0,wL45,wL44,wL37,id,save,keep]
  exact save _).val
def wM46 : Nat := (show Entry (keep (fM0 wL46 wL45 ||| wL38)) from by
  dsimp [fM0,wL46,wL45,wL38,id,save,keep]
  exact save _).val
def wM47 : Nat := (show Entry (keep (fM0 wL47 wL46 ||| wL39)) from by
  dsimp [fM0,wL47,wL46,wL39,id,save,keep]
  exact save _).val
def wM48 : Nat := (show Entry (keep (fM0 wL48 wL47 ||| wL40)) from by
  dsimp [fM0,wL48,wL47,wL40,id,save,keep]
  exact save _).val
def wM49 : Nat := (show Entry (keep (fM0 wL49 wL48 ||| wL41)) from by
  dsimp [fM0,wL49,wL48,wL41,id,save,keep]
  exact save _).val
def wM50 : Nat := (show Entry (keep (fM0 wL50 wL49 ||| wL42)) from by
  dsimp [fM0,wL50,wL49,wL42,id,save,keep]
  exact save _).val
def wM51 : Nat := (show Entry (keep (fM0 wL51 wL50 ||| wL43)) from by
  dsimp [fM0,wL51,wL50,wL43,id,save,keep]
  exact save _).val
def wM52 : Nat := (show Entry (keep (fM0 wL52 wL51 ||| wL44)) from by
  dsimp [fM0,wL52,wL51,wL44,id,save,keep]
  exact save _).val
def wM53 : Nat := (show Entry (keep (fM0 wL53 wL52 ||| wL45)) from by
  dsimp [fM0,wL53,wL52,wL45,id,save,keep]
  exact save _).val
def wM54 : Nat := (show Entry (keep (fM0 wL54 wL53 ||| wL46)) from by
  dsimp [fM0,wL54,wL53,wL46,id,save,keep]
  exact save _).val
def wM55 : Nat := (show Entry (keep (fM0 wL55 wL54 ||| wL47)) from by
  dsimp [fM0,wL55,wL54,wL47,id,save,keep]
  exact save _).val
def wM56 : Nat := (show Entry (keep (fM0 wL56 wL55 ||| wL48)) from by
  dsimp [fM0,wL56,wL55,wL48,id,save,keep]
  exact save _).val
def wM57 : Nat := (show Entry (keep (fM0 wL57 wL56 ||| wL49)) from by
  dsimp [fM0,wL57,wL56,wL49,id,save,keep]
  exact save _).val
def wM58 : Nat := (show Entry (keep (fM0 wL58 wL57 ||| wL50)) from by
  dsimp [fM0,wL58,wL57,wL50,id,save,keep]
  exact save _).val
def wM59 : Nat := (show Entry (keep (fM0 wL59 wL58 ||| wL51)) from by
  dsimp [fM0,wL59,wL58,wL51,id,save,keep]
  exact save _).val
def wM60 : Nat := (show Entry (keep (fM0 wL60 wL59 ||| wL52)) from by
  dsimp [fM0,wL60,wL59,wL52,id,save,keep]
  exact save _).val
def wM61 : Nat := (show Entry (keep (fM0 wL61 wL60 ||| wL53)) from by
  dsimp [fM0,wL61,wL60,wL53,id,save,keep]
  exact save _).val
def wM62 : Nat := (show Entry (keep (fM0 wL62 wL61 ||| wL54)) from by
  dsimp [fM0,wL62,wL61,wL54,id,save,keep]
  exact save _).val
def wM63 : Nat := (show Entry (keep (fM0 wL63 wL62 ||| wL55)) from by
  dsimp [fM0,wL63,wL62,wL55,id,save,keep]
  exact save _).val
def wM64 : Nat := (show Entry (keep (fM0 wL64 wL63 ||| wL56)) from by
  dsimp [fM0,wL64,wL63,wL56,id,save,keep]
  exact save _).val
def wM65 : Nat := (show Entry (keep (fM0 wL65 wL64 ||| wL57)) from by
  dsimp [fM0,wL65,wL64,wL57,id,save,keep]
  exact save _).val
def wM66 : Nat := (show Entry (keep (fM0 wL66 wL65 ||| wL58)) from by
  dsimp [fM0,wL66,wL65,wL58,id,save,keep]
  exact save _).val
def wM67 : Nat := (show Entry (keep (fM0 wL67 wL66 ||| wL59)) from by
  dsimp [fM0,wL67,wL66,wL59,id,save,keep]
  exact save _).val
def wM68 : Nat := (show Entry (keep (fM0 wL68 wL67 ||| wL60)) from by
  dsimp [fM0,wL68,wL67,wL60,id,save,keep]
  exact save _).val
def wM69 : Nat := (show Entry (keep (fM0 wL69 wL68 ||| wL61)) from by
  dsimp [fM0,wL69,wL68,wL61,id,save,keep]
  exact save _).val
def wM70 : Nat := (show Entry (keep (fM0 wL70 wL69 ||| wL62)) from by
  dsimp [fM0,wL70,wL69,wL62,id,save,keep]
  exact save _).val
def wM71 : Nat := (show Entry (keep (fM0 wL71 wL70 ||| wL63)) from by
  dsimp [fM0,wL71,wL70,wL63,id,save,keep]
  exact save _).val
def wM72 : Nat := (show Entry (keep (fM0 wL72 wL71 ||| wL64)) from by
  dsimp [fM0,wL72,wL71,wL64,id,save,keep]
  exact save _).val
def wM73 : Nat := (show Entry (keep (fM0 wL73 wL72 ||| wL65)) from by
  dsimp [fM0,wL73,wL72,wL65,id,save,keep]
  exact save _).val
def wM74 : Nat := (show Entry (keep (fM0 wL74 wL73 ||| wL66)) from by
  dsimp [fM0,wL74,wL73,wL66,id,save,keep]
  exact save _).val
def wM75 : Nat := (show Entry (keep (fM0 wL75 wL74 ||| wL67)) from by
  dsimp [fM0,wL75,wL74,wL67,id,save,keep]
  exact save _).val
def wM76 : Nat := (show Entry (keep (fM0 wL76 wL75 ||| wL68)) from by
  dsimp [fM0,wL76,wL75,wL68,id,save,keep]
  exact save _).val
def wM77 : Nat := (show Entry (keep (fM0 wL77 wL76 ||| wL69)) from by
  dsimp [fM0,wL77,wL76,wL69,id,save,keep]
  exact save _).val
def wM78 : Nat := (show Entry (keep (fM0 wL78 wL77 ||| wL70)) from by
  dsimp [fM0,wL78,wL77,wL70,id,save,keep]
  exact save _).val
def wM79 : Nat := (show Entry (keep (fM0 wL79 wL78 ||| wL71)) from by
  dsimp [fM0,wL79,wL78,wL71,id,save,keep]
  exact save _).val
def wM80 : Nat := (show Entry (keep (fM0 wL80 wL79 ||| wL72)) from by
  dsimp [fM0,wL80,wL79,wL72,id,save,keep]
  exact save _).val
def wM81 : Nat := (show Entry (keep (fM0 wL81 wL80 ||| wL73)) from by
  dsimp [fM0,wL81,wL80,wL73,id,save,keep]
  exact save _).val
def wM82 : Nat := (show Entry (keep (fM0 wL82 wL81 ||| wL74)) from by
  dsimp [fM0,wL82,wL81,wL74,id,save,keep]
  exact save _).val
def wM83 : Nat := (show Entry (keep (fM0 wL83 wL82 ||| wL75)) from by
  dsimp [fM0,wL83,wL82,wL75,id,save,keep]
  exact save _).val
def wM84 : Nat := (show Entry (keep (fM0 wL84 wL83 ||| wL76)) from by
  dsimp [fM0,wL84,wL83,wL76,id,save,keep]
  exact save _).val
def wM85 : Nat := (show Entry (keep (fM0 wL85 wL84 ||| wL77)) from by
  dsimp [fM0,wL85,wL84,wL77,id,save,keep]
  exact save _).val
def wM86 : Nat := (show Entry (keep (fM0 wL86 wL85 ||| wL78)) from by
  dsimp [fM0,wL86,wL85,wL78,id,save,keep]
  exact save _).val
def wM87 : Nat := (show Entry (keep (fM0 wL87 wL86 ||| wL79)) from by
  dsimp [fM0,wL87,wL86,wL79,id,save,keep]
  exact save _).val
def wM88 : Nat := (show Entry (keep (fM0 wL88 wL87 ||| wL80)) from by
  dsimp [fM0,wL88,wL87,wL80,id,save,keep]
  exact save _).val
def wM89 : Nat := (show Entry (keep (fM0 wL89 wL88 ||| wL81)) from by
  dsimp [fM0,wL89,wL88,wL81,id,save,keep]
  exact save _).val
def wM90 : Nat := (show Entry (keep (fM0 wL90 wL89 ||| wL82)) from by
  dsimp [fM0,wL90,wL89,wL82,id,save,keep]
  exact save _).val
def wM91 : Nat := (show Entry (keep (fM0 wL91 wL90 ||| wL83)) from by
  dsimp [fM0,wL91,wL90,wL83,id,save,keep]
  exact save _).val
def wM92 : Nat := (show Entry (keep (fM0 wL92 wL91 ||| wL84)) from by
  dsimp [fM0,wL92,wL91,wL84,id,save,keep]
  exact save _).val
def wM93 : Nat := (show Entry (keep (fM0 wL93 wL92 ||| wL85)) from by
  dsimp [fM0,wL93,wL92,wL85,id,save,keep]
  exact save _).val
def wM94 : Nat := (show Entry (keep (fM0 wL94 wL93 ||| wL86)) from by
  dsimp [fM0,wL94,wL93,wL86,id,save,keep]
  exact save _).val
def wM95 : Nat := (show Entry (keep (fM0 wL95 wL94 ||| wL87)) from by
  dsimp [fM0,wL95,wL94,wL87,id,save,keep]
  exact save _).val
def wM96 : Nat := (show Entry (keep (fM0 wL96 wL95 ||| wL88)) from by
  dsimp [fM0,wL96,wL95,wL88,id,save,keep]
  exact save _).val
def wM97 : Nat := (show Entry (keep (fM0 wL97 wL96 ||| wL89)) from by
  dsimp [fM0,wL97,wL96,wL89,id,save,keep]
  exact save _).val
def wM98 : Nat := (show Entry (keep (fM0 wL98 wL97 ||| wL90)) from by
  dsimp [fM0,wL98,wL97,wL90,id,save,keep]
  exact save _).val
def wM99 : Nat := (show Entry (keep (fM0 wL99 wL98 ||| wL91)) from by
  dsimp [fM0,wL99,wL98,wL91,id,save,keep]
  exact save _).val
def wM100 : Nat := (show Entry (keep (fM0 wL100 wL99 ||| wL92)) from by
  dsimp [fM0,wL100,wL99,wL92,id,save,keep]
  exact save _).val
def wM101 : Nat := (show Entry (keep (fM0 wL101 wL100 ||| wL93)) from by
  dsimp [fM0,wL101,wL100,wL93,id,save,keep]
  exact save _).val
def wM102 : Nat := (show Entry (keep (fM0 wL102 wL101 ||| wL94)) from by
  dsimp [fM0,wL102,wL101,wL94,id,save,keep]
  exact save _).val
def wM103 : Nat := (show Entry (keep (fM0 wL103 wL102 ||| wL95)) from by
  dsimp [fM0,wL103,wL102,wL95,id,save,keep]
  exact save _).val
def wM104 : Nat := (show Entry (keep (fM0 wL104 wL103 ||| wL96)) from by
  dsimp [fM0,wL104,wL103,wL96,id,save,keep]
  exact save _).val
def wM105 : Nat := (show Entry (keep (fM0 wL105 wL104 ||| wL97)) from by
  dsimp [fM0,wL105,wL104,wL97,id,save,keep]
  exact save _).val
def wM106 : Nat := (show Entry (keep (fM0 wL106 wL105 ||| wL98)) from by
  dsimp [fM0,wL106,wL105,wL98,id,save,keep]
  exact save _).val
def wM107 : Nat := (show Entry (keep (fM0 wL107 wL106 ||| wL99)) from by
  dsimp [fM0,wL107,wL106,wL99,id,save,keep]
  exact save _).val
def wM108 : Nat := (show Entry (keep (fM0 wL108 wL107 ||| wL100)) from by
  dsimp [fM0,wL108,wL107,wL100,id,save,keep]
  exact save _).val
def wM109 : Nat := (show Entry (keep (fM0 wL109 wL108 ||| wL101)) from by
  dsimp [fM0,wL109,wL108,wL101,id,save,keep]
  exact save _).val
def wM110 : Nat := (show Entry (keep (fM0 wL110 wL109 ||| wL102)) from by
  dsimp [fM0,wL110,wL109,wL102,id,save,keep]
  exact save _).val
def wM111 : Nat := (show Entry (keep (fM0 wL111 wL110 ||| wL103)) from by
  dsimp [fM0,wL111,wL110,wL103,id,save,keep]
  exact save _).val
def wM112 : Nat := (show Entry (keep (fM0 wL112 wL111 ||| wL104)) from by
  dsimp [fM0,wL112,wL111,wL104,id,save,keep]
  exact save _).val
def wM113 : Nat := (show Entry (keep (fM0 wL113 wL112 ||| wL105)) from by
  dsimp [fM0,wL113,wL112,wL105,id,save,keep]
  exact save _).val
def wM114 : Nat := (show Entry (keep (fM0 wL114 wL113 ||| wL106)) from by
  dsimp [fM0,wL114,wL113,wL106,id,save,keep]
  exact save _).val
def wM115 : Nat := (show Entry (keep (fM0 wL115 wL114 ||| wL107)) from by
  dsimp [fM0,wL115,wL114,wL107,id,save,keep]
  exact save _).val
def wM116 : Nat := (show Entry (keep (fM0 wL116 wL115 ||| wL108)) from by
  dsimp [fM0,wL116,wL115,wL108,id,save,keep]
  exact save _).val
def wM117 : Nat := (show Entry (keep (fM0 wL117 wL116 ||| wL109)) from by
  dsimp [fM0,wL117,wL116,wL109,id,save,keep]
  exact save _).val
def wM118 : Nat := (show Entry (keep (fM0 wL118 wL117 ||| wL110)) from by
  dsimp [fM0,wL118,wL117,wL110,id,save,keep]
  exact save _).val
def wM119 : Nat := (show Entry (keep (fM0 wL119 wL118 ||| wL111)) from by
  dsimp [fM0,wL119,wL118,wL111,id,save,keep]
  exact save _).val
def wM120 : Nat := (show Entry (keep (fM0 wL120 wL119 ||| wL112)) from by
  dsimp [fM0,wL120,wL119,wL112,id,save,keep]
  exact save _).val
def wM121 : Nat := (show Entry (keep (fM0 wL121 wL120 ||| wL113)) from by
  dsimp [fM0,wL121,wL120,wL113,id,save,keep]
  exact save _).val
def wM122 : Nat := (show Entry (keep (fM0 wL122 wL121 ||| wL114)) from by
  dsimp [fM0,wL122,wL121,wL114,id,save,keep]
  exact save _).val
def wM123 : Nat := (show Entry (keep (fM0 wL123 wL122 ||| wL115)) from by
  dsimp [fM0,wL123,wL122,wL115,id,save,keep]
  exact save _).val
def wM124 : Nat := (show Entry (keep (fM0 wL124 wL123 ||| wL116)) from by
  dsimp [fM0,wL124,wL123,wL116,id,save,keep]
  exact save _).val
def wM125 : Nat := (show Entry (keep (fM0 wL125 wL124 ||| wL117)) from by
  dsimp [fM0,wL125,wL124,wL117,id,save,keep]
  exact save _).val
def wM126 : Nat := (show Entry (keep (fM0 wL126 wL125 ||| wL118)) from by
  dsimp [fM0,wL126,wL125,wL118,id,save,keep]
  exact save _).val
def wM127 : Nat := (show Entry (keep (fM0 wL127 wL126 ||| wL119)) from by
  dsimp [fM0,wL127,wL126,wL119,id,save,keep]
  exact save _).val
def rM : List Nat := [wM0,wM1,wM2,wM3,wM4,wM5,wM6,wM7,wM8,wM9,wM10,wM11,wM12,wM13,wM14,wM15,wM16,wM17,wM18,wM19,wM20,wM21,wM22,wM23,wM24,wM25,wM26,wM27,wM28,wM29,wM30,wM31,wM32,wM33,wM34,wM35,wM36,wM37,wM38,wM39,wM40,wM41,wM42,wM43,wM44,wM45,wM46,wM47,wM48,wM49,wM50,wM51,wM52,wM53,wM54,wM55,wM56,wM57,wM58,wM59,wM60,wM61,wM62,wM63,wM64,wM65,wM66,wM67,wM68,wM69,wM70,wM71,wM72,wM73,wM74,wM75,wM76,wM77,wM78,wM79,wM80,wM81,wM82,wM83,wM84,wM85,wM86,wM87,wM88,wM89,wM90,wM91,wM92,wM93,wM94,wM95,wM96,wM97,wM98,wM99,wM100,wM101,wM102,wM103,wM104,wM105,wM106,wM107,wM108,wM109,wM110,wM111,wM112,wM113,wM114,wM115,wM116,wM117,wM118,wM119,wM120,wM121,wM122,wM123,wM124,wM125,wM126,wM127]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
theorem tM : Segment 33554432 rL m4 rM 0 128 := by
  iterate 128
    refine advance ?_ ?_
    decide +kernel
  exact empty _ _ _ _ _
theorem hM : Holds 33554432 128 [m4,m0,m13,m11,m5,m7,m6,m10,m16,m9,m12,m8] rM := stage _ _ (by decide) _ _ _ _ hL tM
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
theorem hN : Holds 33554432 128 [m3,m4,m0,m13,m11,m5,m7,m6,m10,m16,m9,m12,m8] rN := stage _ _ (by decide) _ _ _ _ hM tN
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
theorem hO : Holds 33554432 128 [m2,m3,m4,m0,m13,m11,m5,m7,m6,m10,m16,m9,m12,m8] rO := stage _ _ (by decide) _ _ _ _ hN tO
#print axioms hO
def fP0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 4) ||| (a <<< 8) ||| (a <<< 16) ||| (a <<< 32) ||| (a <<< 64) ||| (a <<< 128) ||| (a <<< 256) ||| (a <<< 512) ||| (a <<< 1024) ||| (a <<< 2048) ||| (a <<< 4096) ||| (a <<< 8192) ||| (a <<< 16384) ||| (a <<< 32768) ||| (a <<< 65536) ||| (a <<< 131072) ||| (a <<< 262144) ||| (a <<< 524288) ||| (a <<< 1048576) ||| (a <<< 2097152) ||| (a <<< 4194304) ||| (a <<< 8388608) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554430) ||| (b >>> 33554428) ||| (b >>> 33554424) ||| (b >>> 33554416) ||| (b >>> 33554400) ||| (b >>> 33554368) ||| (b >>> 33554304) ||| (b >>> 33554176) ||| (b >>> 33553920) ||| (b >>> 33553408) ||| (b >>> 33552384) ||| (b >>> 33550336) ||| (b >>> 33546240) ||| (b >>> 33538048) ||| (b >>> 33521664) ||| (b >>> 33488896) ||| (b >>> 33423360) ||| (b >>> 33292288) ||| (b >>> 33030144) ||| (b >>> 32505856) ||| (b >>> 31457280) ||| (b >>> 29360128) ||| (b >>> 25165824) ||| (b >>> 16777216)
def g0 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO0 0) ||| ((1 <<< 4194304)-1))) from by
  dsimp [fP0,wO0,id,save,keep]
  exact save _).val
def g1 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO1 wO0 ||| wO0))) from by
  dsimp [fP0,wO1,wO0,id,save,keep]
  exact save _).val
def g2 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO2 wO1 ||| wO1 ||| wO0))) from by
  dsimp [fP0,wO2,wO1,wO0,id,save,keep]
  exact save _).val
def g3 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO3 wO2 ||| wO2 ||| wO1))) from by
  dsimp [fP0,wO3,wO2,wO1,id,save,keep]
  exact save _).val
def g4 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO4 wO3 ||| wO3 ||| wO2 ||| wO0))) from by
  dsimp [fP0,wO4,wO3,wO2,wO0,id,save,keep]
  exact save _).val
def g5 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO5 wO4 ||| wO4 ||| wO3 ||| wO1))) from by
  dsimp [fP0,wO5,wO4,wO3,wO1,id,save,keep]
  exact save _).val
def g6 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO6 wO5 ||| wO5 ||| wO4 ||| wO2))) from by
  dsimp [fP0,wO6,wO5,wO4,wO2,id,save,keep]
  exact save _).val
def g7 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO7 wO6 ||| wO6 ||| wO5 ||| wO3))) from by
  dsimp [fP0,wO7,wO6,wO5,wO3,id,save,keep]
  exact save _).val
def g8 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO8 wO7 ||| wO7 ||| wO6 ||| wO4 ||| wO0))) from by
  dsimp [fP0,wO8,wO7,wO6,wO4,wO0,id,save,keep]
  exact save _).val
def g9 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO9 wO8 ||| wO8 ||| wO7 ||| wO5 ||| wO1))) from by
  dsimp [fP0,wO9,wO8,wO7,wO5,wO1,id,save,keep]
  exact save _).val
def g10 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO10 wO9 ||| wO9 ||| wO8 ||| wO6 ||| wO2))) from by
  dsimp [fP0,wO10,wO9,wO8,wO6,wO2,id,save,keep]
  exact save _).val
def g11 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO11 wO10 ||| wO10 ||| wO9 ||| wO7 ||| wO3))) from by
  dsimp [fP0,wO11,wO10,wO9,wO7,wO3,id,save,keep]
  exact save _).val
def g12 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO12 wO11 ||| wO11 ||| wO10 ||| wO8 ||| wO4))) from by
  dsimp [fP0,wO12,wO11,wO10,wO8,wO4,id,save,keep]
  exact save _).val
def g13 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO13 wO12 ||| wO12 ||| wO11 ||| wO9 ||| wO5))) from by
  dsimp [fP0,wO13,wO12,wO11,wO9,wO5,id,save,keep]
  exact save _).val
def g14 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO14 wO13 ||| wO13 ||| wO12 ||| wO10 ||| wO6))) from by
  dsimp [fP0,wO14,wO13,wO12,wO10,wO6,id,save,keep]
  exact save _).val
def g15 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO15 wO14 ||| wO14 ||| wO13 ||| wO11 ||| wO7))) from by
  dsimp [fP0,wO15,wO14,wO13,wO11,wO7,id,save,keep]
  exact save _).val
def g16 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO16 wO15 ||| wO15 ||| wO14 ||| wO12 ||| wO8 ||| wO0))) from by
  dsimp [fP0,wO16,wO15,wO14,wO12,wO8,wO0,id,save,keep]
  exact save _).val
def g17 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO17 wO16 ||| wO16 ||| wO15 ||| wO13 ||| wO9 ||| wO1))) from by
  dsimp [fP0,wO17,wO16,wO15,wO13,wO9,wO1,id,save,keep]
  exact save _).val
def g18 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO18 wO17 ||| wO17 ||| wO16 ||| wO14 ||| wO10 ||| wO2))) from by
  dsimp [fP0,wO18,wO17,wO16,wO14,wO10,wO2,id,save,keep]
  exact save _).val
def g19 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO19 wO18 ||| wO18 ||| wO17 ||| wO15 ||| wO11 ||| wO3))) from by
  dsimp [fP0,wO19,wO18,wO17,wO15,wO11,wO3,id,save,keep]
  exact save _).val
def g20 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO20 wO19 ||| wO19 ||| wO18 ||| wO16 ||| wO12 ||| wO4))) from by
  dsimp [fP0,wO20,wO19,wO18,wO16,wO12,wO4,id,save,keep]
  exact save _).val
def g21 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO21 wO20 ||| wO20 ||| wO19 ||| wO17 ||| wO13 ||| wO5))) from by
  dsimp [fP0,wO21,wO20,wO19,wO17,wO13,wO5,id,save,keep]
  exact save _).val
def g22 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO22 wO21 ||| wO21 ||| wO20 ||| wO18 ||| wO14 ||| wO6))) from by
  dsimp [fP0,wO22,wO21,wO20,wO18,wO14,wO6,id,save,keep]
  exact save _).val
def g23 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO23 wO22 ||| wO22 ||| wO21 ||| wO19 ||| wO15 ||| wO7))) from by
  dsimp [fP0,wO23,wO22,wO21,wO19,wO15,wO7,id,save,keep]
  exact save _).val
def g24 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO24 wO23 ||| wO23 ||| wO22 ||| wO20 ||| wO16 ||| wO8))) from by
  dsimp [fP0,wO24,wO23,wO22,wO20,wO16,wO8,id,save,keep]
  exact save _).val
def g25 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO25 wO24 ||| wO24 ||| wO23 ||| wO21 ||| wO17 ||| wO9))) from by
  dsimp [fP0,wO25,wO24,wO23,wO21,wO17,wO9,id,save,keep]
  exact save _).val
def g26 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO26 wO25 ||| wO25 ||| wO24 ||| wO22 ||| wO18 ||| wO10))) from by
  dsimp [fP0,wO26,wO25,wO24,wO22,wO18,wO10,id,save,keep]
  exact save _).val
def g27 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO27 wO26 ||| wO26 ||| wO25 ||| wO23 ||| wO19 ||| wO11))) from by
  dsimp [fP0,wO27,wO26,wO25,wO23,wO19,wO11,id,save,keep]
  exact save _).val
def g28 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO28 wO27 ||| wO27 ||| wO26 ||| wO24 ||| wO20 ||| wO12))) from by
  dsimp [fP0,wO28,wO27,wO26,wO24,wO20,wO12,id,save,keep]
  exact save _).val
def g29 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO29 wO28 ||| wO28 ||| wO27 ||| wO25 ||| wO21 ||| wO13))) from by
  dsimp [fP0,wO29,wO28,wO27,wO25,wO21,wO13,id,save,keep]
  exact save _).val
def g30 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO30 wO29 ||| wO29 ||| wO28 ||| wO26 ||| wO22 ||| wO14))) from by
  dsimp [fP0,wO30,wO29,wO28,wO26,wO22,wO14,id,save,keep]
  exact save _).val
def g31 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO31 wO30 ||| wO30 ||| wO29 ||| wO27 ||| wO23 ||| wO15))) from by
  dsimp [fP0,wO31,wO30,wO29,wO27,wO23,wO15,id,save,keep]
  exact save _).val
def g32 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO32 wO31 ||| wO31 ||| wO30 ||| wO28 ||| wO24 ||| wO16 ||| wO0))) from by
  dsimp [fP0,wO32,wO31,wO30,wO28,wO24,wO16,wO0,id,save,keep]
  exact save _).val
def g33 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO33 wO32 ||| wO32 ||| wO31 ||| wO29 ||| wO25 ||| wO17 ||| wO1))) from by
  dsimp [fP0,wO33,wO32,wO31,wO29,wO25,wO17,wO1,id,save,keep]
  exact save _).val
def g34 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO34 wO33 ||| wO33 ||| wO32 ||| wO30 ||| wO26 ||| wO18 ||| wO2))) from by
  dsimp [fP0,wO34,wO33,wO32,wO30,wO26,wO18,wO2,id,save,keep]
  exact save _).val
def g35 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO35 wO34 ||| wO34 ||| wO33 ||| wO31 ||| wO27 ||| wO19 ||| wO3))) from by
  dsimp [fP0,wO35,wO34,wO33,wO31,wO27,wO19,wO3,id,save,keep]
  exact save _).val
def g36 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO36 wO35 ||| wO35 ||| wO34 ||| wO32 ||| wO28 ||| wO20 ||| wO4))) from by
  dsimp [fP0,wO36,wO35,wO34,wO32,wO28,wO20,wO4,id,save,keep]
  exact save _).val
def g37 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO37 wO36 ||| wO36 ||| wO35 ||| wO33 ||| wO29 ||| wO21 ||| wO5))) from by
  dsimp [fP0,wO37,wO36,wO35,wO33,wO29,wO21,wO5,id,save,keep]
  exact save _).val
def g38 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO38 wO37 ||| wO37 ||| wO36 ||| wO34 ||| wO30 ||| wO22 ||| wO6))) from by
  dsimp [fP0,wO38,wO37,wO36,wO34,wO30,wO22,wO6,id,save,keep]
  exact save _).val
def g39 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO39 wO38 ||| wO38 ||| wO37 ||| wO35 ||| wO31 ||| wO23 ||| wO7))) from by
  dsimp [fP0,wO39,wO38,wO37,wO35,wO31,wO23,wO7,id,save,keep]
  exact save _).val
def g40 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO40 wO39 ||| wO39 ||| wO38 ||| wO36 ||| wO32 ||| wO24 ||| wO8))) from by
  dsimp [fP0,wO40,wO39,wO38,wO36,wO32,wO24,wO8,id,save,keep]
  exact save _).val
def g41 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO41 wO40 ||| wO40 ||| wO39 ||| wO37 ||| wO33 ||| wO25 ||| wO9))) from by
  dsimp [fP0,wO41,wO40,wO39,wO37,wO33,wO25,wO9,id,save,keep]
  exact save _).val
def g42 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO42 wO41 ||| wO41 ||| wO40 ||| wO38 ||| wO34 ||| wO26 ||| wO10))) from by
  dsimp [fP0,wO42,wO41,wO40,wO38,wO34,wO26,wO10,id,save,keep]
  exact save _).val
def g43 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO43 wO42 ||| wO42 ||| wO41 ||| wO39 ||| wO35 ||| wO27 ||| wO11))) from by
  dsimp [fP0,wO43,wO42,wO41,wO39,wO35,wO27,wO11,id,save,keep]
  exact save _).val
def g44 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO44 wO43 ||| wO43 ||| wO42 ||| wO40 ||| wO36 ||| wO28 ||| wO12))) from by
  dsimp [fP0,wO44,wO43,wO42,wO40,wO36,wO28,wO12,id,save,keep]
  exact save _).val
def g45 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO45 wO44 ||| wO44 ||| wO43 ||| wO41 ||| wO37 ||| wO29 ||| wO13))) from by
  dsimp [fP0,wO45,wO44,wO43,wO41,wO37,wO29,wO13,id,save,keep]
  exact save _).val
def g46 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO46 wO45 ||| wO45 ||| wO44 ||| wO42 ||| wO38 ||| wO30 ||| wO14))) from by
  dsimp [fP0,wO46,wO45,wO44,wO42,wO38,wO30,wO14,id,save,keep]
  exact save _).val
def g47 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO47 wO46 ||| wO46 ||| wO45 ||| wO43 ||| wO39 ||| wO31 ||| wO15))) from by
  dsimp [fP0,wO47,wO46,wO45,wO43,wO39,wO31,wO15,id,save,keep]
  exact save _).val
def g48 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO48 wO47 ||| wO47 ||| wO46 ||| wO44 ||| wO40 ||| wO32 ||| wO16))) from by
  dsimp [fP0,wO48,wO47,wO46,wO44,wO40,wO32,wO16,id,save,keep]
  exact save _).val
def g49 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO49 wO48 ||| wO48 ||| wO47 ||| wO45 ||| wO41 ||| wO33 ||| wO17))) from by
  dsimp [fP0,wO49,wO48,wO47,wO45,wO41,wO33,wO17,id,save,keep]
  exact save _).val
def g50 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO50 wO49 ||| wO49 ||| wO48 ||| wO46 ||| wO42 ||| wO34 ||| wO18))) from by
  dsimp [fP0,wO50,wO49,wO48,wO46,wO42,wO34,wO18,id,save,keep]
  exact save _).val
def g51 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO51 wO50 ||| wO50 ||| wO49 ||| wO47 ||| wO43 ||| wO35 ||| wO19))) from by
  dsimp [fP0,wO51,wO50,wO49,wO47,wO43,wO35,wO19,id,save,keep]
  exact save _).val
def g52 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO52 wO51 ||| wO51 ||| wO50 ||| wO48 ||| wO44 ||| wO36 ||| wO20))) from by
  dsimp [fP0,wO52,wO51,wO50,wO48,wO44,wO36,wO20,id,save,keep]
  exact save _).val
def g53 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO53 wO52 ||| wO52 ||| wO51 ||| wO49 ||| wO45 ||| wO37 ||| wO21))) from by
  dsimp [fP0,wO53,wO52,wO51,wO49,wO45,wO37,wO21,id,save,keep]
  exact save _).val
def g54 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO54 wO53 ||| wO53 ||| wO52 ||| wO50 ||| wO46 ||| wO38 ||| wO22))) from by
  dsimp [fP0,wO54,wO53,wO52,wO50,wO46,wO38,wO22,id,save,keep]
  exact save _).val
def g55 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO55 wO54 ||| wO54 ||| wO53 ||| wO51 ||| wO47 ||| wO39 ||| wO23))) from by
  dsimp [fP0,wO55,wO54,wO53,wO51,wO47,wO39,wO23,id,save,keep]
  exact save _).val
def g56 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO56 wO55 ||| wO55 ||| wO54 ||| wO52 ||| wO48 ||| wO40 ||| wO24))) from by
  dsimp [fP0,wO56,wO55,wO54,wO52,wO48,wO40,wO24,id,save,keep]
  exact save _).val
def g57 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO57 wO56 ||| wO56 ||| wO55 ||| wO53 ||| wO49 ||| wO41 ||| wO25))) from by
  dsimp [fP0,wO57,wO56,wO55,wO53,wO49,wO41,wO25,id,save,keep]
  exact save _).val
def g58 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO58 wO57 ||| wO57 ||| wO56 ||| wO54 ||| wO50 ||| wO42 ||| wO26))) from by
  dsimp [fP0,wO58,wO57,wO56,wO54,wO50,wO42,wO26,id,save,keep]
  exact save _).val
def g59 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO59 wO58 ||| wO58 ||| wO57 ||| wO55 ||| wO51 ||| wO43 ||| wO27))) from by
  dsimp [fP0,wO59,wO58,wO57,wO55,wO51,wO43,wO27,id,save,keep]
  exact save _).val
def g60 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO60 wO59 ||| wO59 ||| wO58 ||| wO56 ||| wO52 ||| wO44 ||| wO28))) from by
  dsimp [fP0,wO60,wO59,wO58,wO56,wO52,wO44,wO28,id,save,keep]
  exact save _).val
def g61 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO61 wO60 ||| wO60 ||| wO59 ||| wO57 ||| wO53 ||| wO45 ||| wO29))) from by
  dsimp [fP0,wO61,wO60,wO59,wO57,wO53,wO45,wO29,id,save,keep]
  exact save _).val
def g62 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO62 wO61 ||| wO61 ||| wO60 ||| wO58 ||| wO54 ||| wO46 ||| wO30))) from by
  dsimp [fP0,wO62,wO61,wO60,wO58,wO54,wO46,wO30,id,save,keep]
  exact save _).val
def g63 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO63 wO62 ||| wO62 ||| wO61 ||| wO59 ||| wO55 ||| wO47 ||| wO31))) from by
  dsimp [fP0,wO63,wO62,wO61,wO59,wO55,wO47,wO31,id,save,keep]
  exact save _).val
def g64 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO64 wO63 ||| wO63 ||| wO62 ||| wO60 ||| wO56 ||| wO48 ||| wO32 ||| wO0))) from by
  dsimp [fP0,wO64,wO63,wO62,wO60,wO56,wO48,wO32,wO0,id,save,keep]
  exact save _).val
def g65 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO65 wO64 ||| wO64 ||| wO63 ||| wO61 ||| wO57 ||| wO49 ||| wO33 ||| wO1))) from by
  dsimp [fP0,wO65,wO64,wO63,wO61,wO57,wO49,wO33,wO1,id,save,keep]
  exact save _).val
def g66 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO66 wO65 ||| wO65 ||| wO64 ||| wO62 ||| wO58 ||| wO50 ||| wO34 ||| wO2))) from by
  dsimp [fP0,wO66,wO65,wO64,wO62,wO58,wO50,wO34,wO2,id,save,keep]
  exact save _).val
def g67 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO67 wO66 ||| wO66 ||| wO65 ||| wO63 ||| wO59 ||| wO51 ||| wO35 ||| wO3))) from by
  dsimp [fP0,wO67,wO66,wO65,wO63,wO59,wO51,wO35,wO3,id,save,keep]
  exact save _).val
def g68 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO68 wO67 ||| wO67 ||| wO66 ||| wO64 ||| wO60 ||| wO52 ||| wO36 ||| wO4))) from by
  dsimp [fP0,wO68,wO67,wO66,wO64,wO60,wO52,wO36,wO4,id,save,keep]
  exact save _).val
def g69 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO69 wO68 ||| wO68 ||| wO67 ||| wO65 ||| wO61 ||| wO53 ||| wO37 ||| wO5))) from by
  dsimp [fP0,wO69,wO68,wO67,wO65,wO61,wO53,wO37,wO5,id,save,keep]
  exact save _).val
def g70 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO70 wO69 ||| wO69 ||| wO68 ||| wO66 ||| wO62 ||| wO54 ||| wO38 ||| wO6))) from by
  dsimp [fP0,wO70,wO69,wO68,wO66,wO62,wO54,wO38,wO6,id,save,keep]
  exact save _).val
def g71 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO71 wO70 ||| wO70 ||| wO69 ||| wO67 ||| wO63 ||| wO55 ||| wO39 ||| wO7))) from by
  dsimp [fP0,wO71,wO70,wO69,wO67,wO63,wO55,wO39,wO7,id,save,keep]
  exact save _).val
def g72 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO72 wO71 ||| wO71 ||| wO70 ||| wO68 ||| wO64 ||| wO56 ||| wO40 ||| wO8))) from by
  dsimp [fP0,wO72,wO71,wO70,wO68,wO64,wO56,wO40,wO8,id,save,keep]
  exact save _).val
def g73 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO73 wO72 ||| wO72 ||| wO71 ||| wO69 ||| wO65 ||| wO57 ||| wO41 ||| wO9))) from by
  dsimp [fP0,wO73,wO72,wO71,wO69,wO65,wO57,wO41,wO9,id,save,keep]
  exact save _).val
def g74 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO74 wO73 ||| wO73 ||| wO72 ||| wO70 ||| wO66 ||| wO58 ||| wO42 ||| wO10))) from by
  dsimp [fP0,wO74,wO73,wO72,wO70,wO66,wO58,wO42,wO10,id,save,keep]
  exact save _).val
def g75 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO75 wO74 ||| wO74 ||| wO73 ||| wO71 ||| wO67 ||| wO59 ||| wO43 ||| wO11))) from by
  dsimp [fP0,wO75,wO74,wO73,wO71,wO67,wO59,wO43,wO11,id,save,keep]
  exact save _).val
def g76 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO76 wO75 ||| wO75 ||| wO74 ||| wO72 ||| wO68 ||| wO60 ||| wO44 ||| wO12))) from by
  dsimp [fP0,wO76,wO75,wO74,wO72,wO68,wO60,wO44,wO12,id,save,keep]
  exact save _).val
def g77 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO77 wO76 ||| wO76 ||| wO75 ||| wO73 ||| wO69 ||| wO61 ||| wO45 ||| wO13))) from by
  dsimp [fP0,wO77,wO76,wO75,wO73,wO69,wO61,wO45,wO13,id,save,keep]
  exact save _).val
def g78 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO78 wO77 ||| wO77 ||| wO76 ||| wO74 ||| wO70 ||| wO62 ||| wO46 ||| wO14))) from by
  dsimp [fP0,wO78,wO77,wO76,wO74,wO70,wO62,wO46,wO14,id,save,keep]
  exact save _).val
def g79 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO79 wO78 ||| wO78 ||| wO77 ||| wO75 ||| wO71 ||| wO63 ||| wO47 ||| wO15))) from by
  dsimp [fP0,wO79,wO78,wO77,wO75,wO71,wO63,wO47,wO15,id,save,keep]
  exact save _).val
def g80 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO80 wO79 ||| wO79 ||| wO78 ||| wO76 ||| wO72 ||| wO64 ||| wO48 ||| wO16))) from by
  dsimp [fP0,wO80,wO79,wO78,wO76,wO72,wO64,wO48,wO16,id,save,keep]
  exact save _).val
def g81 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO81 wO80 ||| wO80 ||| wO79 ||| wO77 ||| wO73 ||| wO65 ||| wO49 ||| wO17))) from by
  dsimp [fP0,wO81,wO80,wO79,wO77,wO73,wO65,wO49,wO17,id,save,keep]
  exact save _).val
def g82 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO82 wO81 ||| wO81 ||| wO80 ||| wO78 ||| wO74 ||| wO66 ||| wO50 ||| wO18))) from by
  dsimp [fP0,wO82,wO81,wO80,wO78,wO74,wO66,wO50,wO18,id,save,keep]
  exact save _).val
def g83 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO83 wO82 ||| wO82 ||| wO81 ||| wO79 ||| wO75 ||| wO67 ||| wO51 ||| wO19))) from by
  dsimp [fP0,wO83,wO82,wO81,wO79,wO75,wO67,wO51,wO19,id,save,keep]
  exact save _).val
def g84 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO84 wO83 ||| wO83 ||| wO82 ||| wO80 ||| wO76 ||| wO68 ||| wO52 ||| wO20))) from by
  dsimp [fP0,wO84,wO83,wO82,wO80,wO76,wO68,wO52,wO20,id,save,keep]
  exact save _).val
def g85 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO85 wO84 ||| wO84 ||| wO83 ||| wO81 ||| wO77 ||| wO69 ||| wO53 ||| wO21))) from by
  dsimp [fP0,wO85,wO84,wO83,wO81,wO77,wO69,wO53,wO21,id,save,keep]
  exact save _).val
def g86 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO86 wO85 ||| wO85 ||| wO84 ||| wO82 ||| wO78 ||| wO70 ||| wO54 ||| wO22))) from by
  dsimp [fP0,wO86,wO85,wO84,wO82,wO78,wO70,wO54,wO22,id,save,keep]
  exact save _).val
def g87 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO87 wO86 ||| wO86 ||| wO85 ||| wO83 ||| wO79 ||| wO71 ||| wO55 ||| wO23))) from by
  dsimp [fP0,wO87,wO86,wO85,wO83,wO79,wO71,wO55,wO23,id,save,keep]
  exact save _).val
def g88 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO88 wO87 ||| wO87 ||| wO86 ||| wO84 ||| wO80 ||| wO72 ||| wO56 ||| wO24))) from by
  dsimp [fP0,wO88,wO87,wO86,wO84,wO80,wO72,wO56,wO24,id,save,keep]
  exact save _).val
def g89 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO89 wO88 ||| wO88 ||| wO87 ||| wO85 ||| wO81 ||| wO73 ||| wO57 ||| wO25))) from by
  dsimp [fP0,wO89,wO88,wO87,wO85,wO81,wO73,wO57,wO25,id,save,keep]
  exact save _).val
def g90 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO90 wO89 ||| wO89 ||| wO88 ||| wO86 ||| wO82 ||| wO74 ||| wO58 ||| wO26))) from by
  dsimp [fP0,wO90,wO89,wO88,wO86,wO82,wO74,wO58,wO26,id,save,keep]
  exact save _).val
def g91 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO91 wO90 ||| wO90 ||| wO89 ||| wO87 ||| wO83 ||| wO75 ||| wO59 ||| wO27))) from by
  dsimp [fP0,wO91,wO90,wO89,wO87,wO83,wO75,wO59,wO27,id,save,keep]
  exact save _).val
def g92 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO92 wO91 ||| wO91 ||| wO90 ||| wO88 ||| wO84 ||| wO76 ||| wO60 ||| wO28))) from by
  dsimp [fP0,wO92,wO91,wO90,wO88,wO84,wO76,wO60,wO28,id,save,keep]
  exact save _).val
def g93 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO93 wO92 ||| wO92 ||| wO91 ||| wO89 ||| wO85 ||| wO77 ||| wO61 ||| wO29))) from by
  dsimp [fP0,wO93,wO92,wO91,wO89,wO85,wO77,wO61,wO29,id,save,keep]
  exact save _).val
def g94 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO94 wO93 ||| wO93 ||| wO92 ||| wO90 ||| wO86 ||| wO78 ||| wO62 ||| wO30))) from by
  dsimp [fP0,wO94,wO93,wO92,wO90,wO86,wO78,wO62,wO30,id,save,keep]
  exact save _).val
def g95 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO95 wO94 ||| wO94 ||| wO93 ||| wO91 ||| wO87 ||| wO79 ||| wO63 ||| wO31))) from by
  dsimp [fP0,wO95,wO94,wO93,wO91,wO87,wO79,wO63,wO31,id,save,keep]
  exact save _).val
def g96 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO96 wO95 ||| wO95 ||| wO94 ||| wO92 ||| wO88 ||| wO80 ||| wO64 ||| wO32))) from by
  dsimp [fP0,wO96,wO95,wO94,wO92,wO88,wO80,wO64,wO32,id,save,keep]
  exact save _).val
def g97 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO97 wO96 ||| wO96 ||| wO95 ||| wO93 ||| wO89 ||| wO81 ||| wO65 ||| wO33))) from by
  dsimp [fP0,wO97,wO96,wO95,wO93,wO89,wO81,wO65,wO33,id,save,keep]
  exact save _).val
def g98 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO98 wO97 ||| wO97 ||| wO96 ||| wO94 ||| wO90 ||| wO82 ||| wO66 ||| wO34))) from by
  dsimp [fP0,wO98,wO97,wO96,wO94,wO90,wO82,wO66,wO34,id,save,keep]
  exact save _).val
def g99 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO99 wO98 ||| wO98 ||| wO97 ||| wO95 ||| wO91 ||| wO83 ||| wO67 ||| wO35))) from by
  dsimp [fP0,wO99,wO98,wO97,wO95,wO91,wO83,wO67,wO35,id,save,keep]
  exact save _).val
def g100 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO100 wO99 ||| wO99 ||| wO98 ||| wO96 ||| wO92 ||| wO84 ||| wO68 ||| wO36))) from by
  dsimp [fP0,wO100,wO99,wO98,wO96,wO92,wO84,wO68,wO36,id,save,keep]
  exact save _).val
def g101 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO101 wO100 ||| wO100 ||| wO99 ||| wO97 ||| wO93 ||| wO85 ||| wO69 ||| wO37))) from by
  dsimp [fP0,wO101,wO100,wO99,wO97,wO93,wO85,wO69,wO37,id,save,keep]
  exact save _).val
def g102 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO102 wO101 ||| wO101 ||| wO100 ||| wO98 ||| wO94 ||| wO86 ||| wO70 ||| wO38))) from by
  dsimp [fP0,wO102,wO101,wO100,wO98,wO94,wO86,wO70,wO38,id,save,keep]
  exact save _).val
def g103 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO103 wO102 ||| wO102 ||| wO101 ||| wO99 ||| wO95 ||| wO87 ||| wO71 ||| wO39))) from by
  dsimp [fP0,wO103,wO102,wO101,wO99,wO95,wO87,wO71,wO39,id,save,keep]
  exact save _).val
def g104 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO104 wO103 ||| wO103 ||| wO102 ||| wO100 ||| wO96 ||| wO88 ||| wO72 ||| wO40))) from by
  dsimp [fP0,wO104,wO103,wO102,wO100,wO96,wO88,wO72,wO40,id,save,keep]
  exact save _).val
def g105 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO105 wO104 ||| wO104 ||| wO103 ||| wO101 ||| wO97 ||| wO89 ||| wO73 ||| wO41))) from by
  dsimp [fP0,wO105,wO104,wO103,wO101,wO97,wO89,wO73,wO41,id,save,keep]
  exact save _).val
def g106 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO106 wO105 ||| wO105 ||| wO104 ||| wO102 ||| wO98 ||| wO90 ||| wO74 ||| wO42))) from by
  dsimp [fP0,wO106,wO105,wO104,wO102,wO98,wO90,wO74,wO42,id,save,keep]
  exact save _).val
def g107 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO107 wO106 ||| wO106 ||| wO105 ||| wO103 ||| wO99 ||| wO91 ||| wO75 ||| wO43))) from by
  dsimp [fP0,wO107,wO106,wO105,wO103,wO99,wO91,wO75,wO43,id,save,keep]
  exact save _).val
def g108 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO108 wO107 ||| wO107 ||| wO106 ||| wO104 ||| wO100 ||| wO92 ||| wO76 ||| wO44))) from by
  dsimp [fP0,wO108,wO107,wO106,wO104,wO100,wO92,wO76,wO44,id,save,keep]
  exact save _).val
def g109 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO109 wO108 ||| wO108 ||| wO107 ||| wO105 ||| wO101 ||| wO93 ||| wO77 ||| wO45))) from by
  dsimp [fP0,wO109,wO108,wO107,wO105,wO101,wO93,wO77,wO45,id,save,keep]
  exact save _).val
def g110 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO110 wO109 ||| wO109 ||| wO108 ||| wO106 ||| wO102 ||| wO94 ||| wO78 ||| wO46))) from by
  dsimp [fP0,wO110,wO109,wO108,wO106,wO102,wO94,wO78,wO46,id,save,keep]
  exact save _).val
def g111 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO111 wO110 ||| wO110 ||| wO109 ||| wO107 ||| wO103 ||| wO95 ||| wO79 ||| wO47))) from by
  dsimp [fP0,wO111,wO110,wO109,wO107,wO103,wO95,wO79,wO47,id,save,keep]
  exact save _).val
def g112 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO112 wO111 ||| wO111 ||| wO110 ||| wO108 ||| wO104 ||| wO96 ||| wO80 ||| wO48))) from by
  dsimp [fP0,wO112,wO111,wO110,wO108,wO104,wO96,wO80,wO48,id,save,keep]
  exact save _).val
def g113 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO113 wO112 ||| wO112 ||| wO111 ||| wO109 ||| wO105 ||| wO97 ||| wO81 ||| wO49))) from by
  dsimp [fP0,wO113,wO112,wO111,wO109,wO105,wO97,wO81,wO49,id,save,keep]
  exact save _).val
def g114 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO114 wO113 ||| wO113 ||| wO112 ||| wO110 ||| wO106 ||| wO98 ||| wO82 ||| wO50))) from by
  dsimp [fP0,wO114,wO113,wO112,wO110,wO106,wO98,wO82,wO50,id,save,keep]
  exact save _).val
def g115 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO115 wO114 ||| wO114 ||| wO113 ||| wO111 ||| wO107 ||| wO99 ||| wO83 ||| wO51))) from by
  dsimp [fP0,wO115,wO114,wO113,wO111,wO107,wO99,wO83,wO51,id,save,keep]
  exact save _).val
def g116 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO116 wO115 ||| wO115 ||| wO114 ||| wO112 ||| wO108 ||| wO100 ||| wO84 ||| wO52))) from by
  dsimp [fP0,wO116,wO115,wO114,wO112,wO108,wO100,wO84,wO52,id,save,keep]
  exact save _).val
def g117 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO117 wO116 ||| wO116 ||| wO115 ||| wO113 ||| wO109 ||| wO101 ||| wO85 ||| wO53))) from by
  dsimp [fP0,wO117,wO116,wO115,wO113,wO109,wO101,wO85,wO53,id,save,keep]
  exact save _).val
def g118 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO118 wO117 ||| wO117 ||| wO116 ||| wO114 ||| wO110 ||| wO102 ||| wO86 ||| wO54))) from by
  dsimp [fP0,wO118,wO117,wO116,wO114,wO110,wO102,wO86,wO54,id,save,keep]
  exact save _).val
def g119 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO119 wO118 ||| wO118 ||| wO117 ||| wO115 ||| wO111 ||| wO103 ||| wO87 ||| wO55))) from by
  dsimp [fP0,wO119,wO118,wO117,wO115,wO111,wO103,wO87,wO55,id,save,keep]
  exact save _).val
def g120 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO120 wO119 ||| wO119 ||| wO118 ||| wO116 ||| wO112 ||| wO104 ||| wO88 ||| wO56))) from by
  dsimp [fP0,wO120,wO119,wO118,wO116,wO112,wO104,wO88,wO56,id,save,keep]
  exact save _).val
def g121 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO121 wO120 ||| wO120 ||| wO119 ||| wO117 ||| wO113 ||| wO105 ||| wO89 ||| wO57))) from by
  dsimp [fP0,wO121,wO120,wO119,wO117,wO113,wO105,wO89,wO57,id,save,keep]
  exact save _).val
def g122 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO122 wO121 ||| wO121 ||| wO120 ||| wO118 ||| wO114 ||| wO106 ||| wO90 ||| wO58))) from by
  dsimp [fP0,wO122,wO121,wO120,wO118,wO114,wO106,wO90,wO58,id,save,keep]
  exact save _).val
def g123 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO123 wO122 ||| wO122 ||| wO121 ||| wO119 ||| wO115 ||| wO107 ||| wO91 ||| wO59))) from by
  dsimp [fP0,wO123,wO122,wO121,wO119,wO115,wO107,wO91,wO59,id,save,keep]
  exact save _).val
def g124 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO124 wO123 ||| wO123 ||| wO122 ||| wO120 ||| wO116 ||| wO108 ||| wO92 ||| wO60))) from by
  dsimp [fP0,wO124,wO123,wO122,wO120,wO116,wO108,wO92,wO60,id,save,keep]
  exact save _).val
def g125 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO125 wO124 ||| wO124 ||| wO123 ||| wO121 ||| wO117 ||| wO109 ||| wO93 ||| wO61))) from by
  dsimp [fP0,wO125,wO124,wO123,wO121,wO117,wO109,wO93,wO61,id,save,keep]
  exact save _).val
def g126 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO126 wO125 ||| wO125 ||| wO124 ||| wO122 ||| wO118 ||| wO110 ||| wO94 ||| wO62))) from by
  dsimp [fP0,wO126,wO125,wO124,wO122,wO118,wO110,wO94,wO62,id,save,keep]
  exact save _).val
def g127 : Nat := (show Entry (((1 <<< 33554432)-1) ^^^ (keep (fP0 wO127 wO126 ||| wO126 ||| wO125 ||| wO123 ||| wO119 ||| wO111 ||| wO95 ||| wO63))) from by
  dsimp [fP0,wO127,wO126,wO125,wO123,wO119,wO111,wO95,wO63,id,save,keep]
  exact save _).val
def first := [m16,m13,m11,m9,m12,m10,m8,m7,m6,m5,m4,m3,m2,m1,m0]
def finalWord (b : Nat) := block 33554432 rO m1 b

theorem useful (j : Nat) (b : j<128) (i : Nat) (h : (finalWord j).testBit i = true) :
    Reach first (33554432*j+i) := by
  have a : Reach [m1,m2,m3,m4,m0,m13,m11,m5,m7,m6,m10,m16,m9,m12,m8] (33554432*j+i) :=
    takeSource (by decide : 0<33554432) hO b m1 (seen h).2
  exact viaOrder (by decide +kernel) a

def rotate (p s v : Nat) :=
  ((v <<< s) ||| (v >>> (p-s)) ||| (v >>> (2*p-s))) &&& ((1 <<< p)-1)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z0_0 : Nat := (show Entry (rotate 16777216 0 g0 ||| rotate 16777216 0 g1 ||| rotate 16777216 0 g2 ||| rotate 16777216 0 g3 ||| rotate 16777216 0 g4 ||| rotate 16777216 0 g5 ||| rotate 16777216 0 g6 ||| rotate 16777216 0 g7 ||| rotate 16777216 0 g8 ||| rotate 16777216 0 g9 ||| rotate 16777216 0 g10 ||| rotate 16777216 0 g11 ||| rotate 16777216 0 g12 ||| rotate 16777216 0 g13 ||| rotate 16777216 0 g14 ||| rotate 16777216 0 g15 ||| rotate 16777216 0 g16 ||| rotate 16777216 0 g17 ||| rotate 16777216 0 g18 ||| rotate 16777216 0 g19 ||| rotate 16777216 0 g20 ||| rotate 16777216 0 g21 ||| rotate 16777216 0 g22 ||| rotate 16777216 0 g23) from by
  dsimp [id,save,rotate,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z0_24 : Nat := (show Entry (rotate 16777216 0 g24 ||| rotate 16777216 0 g25 ||| rotate 16777216 0 g26 ||| rotate 16777216 0 g27 ||| rotate 16777216 0 g28 ||| rotate 16777216 0 g29 ||| rotate 16777216 0 g30 ||| rotate 16777216 0 g31 ||| rotate 16777216 0 g32 ||| rotate 16777216 0 g33 ||| rotate 16777216 0 g34 ||| rotate 16777216 0 g35 ||| rotate 16777216 0 g36 ||| rotate 16777216 0 g37 ||| rotate 16777216 0 g38 ||| rotate 16777216 0 g39 ||| rotate 16777216 0 g40 ||| rotate 16777216 0 g41 ||| rotate 16777216 0 g42 ||| rotate 16777216 0 g43 ||| rotate 16777216 0 g44 ||| rotate 16777216 0 g45 ||| rotate 16777216 0 g46 ||| rotate 16777216 0 g47) from by
  dsimp [id,save,rotate,g24,g25,g26,g27,g28,g29,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g44,g45,g46,g47]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z0_48 : Nat := (show Entry (rotate 16777216 0 g48 ||| rotate 16777216 0 g49 ||| rotate 16777216 0 g50 ||| rotate 16777216 0 g51 ||| rotate 16777216 0 g52 ||| rotate 16777216 0 g53 ||| rotate 16777216 0 g54 ||| rotate 16777216 0 g55 ||| rotate 16777216 0 g56 ||| rotate 16777216 0 g57 ||| rotate 16777216 0 g58 ||| rotate 16777216 0 g59 ||| rotate 16777216 0 g60 ||| rotate 16777216 0 g61 ||| rotate 16777216 0 g62 ||| rotate 16777216 0 g63 ||| rotate 16777216 0 g64 ||| rotate 16777216 0 g65 ||| rotate 16777216 0 g66 ||| rotate 16777216 0 g67 ||| rotate 16777216 0 g68 ||| rotate 16777216 0 g69 ||| rotate 16777216 0 g70 ||| rotate 16777216 0 g71) from by
  dsimp [id,save,rotate,g48,g49,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69,g70,g71]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z0_72 : Nat := (show Entry (rotate 16777216 0 g72 ||| rotate 16777216 0 g73 ||| rotate 16777216 0 g74 ||| rotate 16777216 0 g75 ||| rotate 16777216 0 g76 ||| rotate 16777216 0 g77 ||| rotate 16777216 0 g78 ||| rotate 16777216 0 g79 ||| rotate 16777216 0 g80 ||| rotate 16777216 0 g81 ||| rotate 16777216 0 g82 ||| rotate 16777216 0 g83 ||| rotate 16777216 0 g84 ||| rotate 16777216 0 g85 ||| rotate 16777216 0 g86 ||| rotate 16777216 0 g87 ||| rotate 16777216 0 g88 ||| rotate 16777216 0 g89 ||| rotate 16777216 0 g90 ||| rotate 16777216 0 g91 ||| rotate 16777216 0 g92 ||| rotate 16777216 0 g93 ||| rotate 16777216 0 g94 ||| rotate 16777216 0 g95) from by
  dsimp [id,save,rotate,g72,g73,g74,g75,g76,g77,g78,g79,g80,g81,g82,g83,g84,g85,g86,g87,g88,g89,g90,g91,g92,g93,g94,g95]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z0_96 : Nat := (show Entry (rotate 16777216 0 g96 ||| rotate 16777216 0 g97 ||| rotate 16777216 0 g98 ||| rotate 16777216 0 g99 ||| rotate 16777216 0 g100 ||| rotate 16777216 0 g101 ||| rotate 16777216 0 g102 ||| rotate 16777216 0 g103 ||| rotate 16777216 0 g104 ||| rotate 16777216 0 g105 ||| rotate 16777216 0 g106 ||| rotate 16777216 0 g107 ||| rotate 16777216 0 g108 ||| rotate 16777216 0 g109 ||| rotate 16777216 0 g110 ||| rotate 16777216 0 g111 ||| rotate 16777216 0 g112 ||| rotate 16777216 0 g113 ||| rotate 16777216 0 g114 ||| rotate 16777216 0 g115 ||| rotate 16777216 0 g116 ||| rotate 16777216 0 g117 ||| rotate 16777216 0 g118 ||| rotate 16777216 0 g119) from by
  dsimp [id,save,rotate,g96,g97,g98,g99,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z0_120 : Nat := (show Entry (rotate 16777216 0 g120 ||| rotate 16777216 0 g121 ||| rotate 16777216 0 g122 ||| rotate 16777216 0 g123 ||| rotate 16777216 0 g124 ||| rotate 16777216 0 g125 ||| rotate 16777216 0 g126 ||| rotate 16777216 0 g127) from by
  dsimp [id,save,rotate,g120,g121,g122,g123,g124,g125,g126,g127]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def d0 : Nat := (show Entry (z0_0 ||| z0_24 ||| z0_48 ||| z0_72 ||| z0_96 ||| z0_120) from by
  dsimp [id,save,z0_0,z0_24,z0_48,z0_72,z0_96,z0_120]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z1_0 : Nat := (show Entry (rotate 24117248 0 g0 ||| rotate 24117248 9437184 g1 ||| rotate 24117248 18874368 g2 ||| rotate 24117248 4194304 g3 ||| rotate 24117248 13631488 g4 ||| rotate 24117248 23068672 g5 ||| rotate 24117248 8388608 g6 ||| rotate 24117248 17825792 g7 ||| rotate 24117248 3145728 g8 ||| rotate 24117248 12582912 g9 ||| rotate 24117248 22020096 g10 ||| rotate 24117248 7340032 g11 ||| rotate 24117248 16777216 g12 ||| rotate 24117248 2097152 g13 ||| rotate 24117248 11534336 g14 ||| rotate 24117248 20971520 g15 ||| rotate 24117248 6291456 g16 ||| rotate 24117248 15728640 g17 ||| rotate 24117248 1048576 g18 ||| rotate 24117248 10485760 g19) from by
  dsimp [id,save,rotate,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z1_20 : Nat := (show Entry (rotate 24117248 19922944 g20 ||| rotate 24117248 5242880 g21 ||| rotate 24117248 14680064 g22 ||| rotate 24117248 0 g23 ||| rotate 24117248 9437184 g24 ||| rotate 24117248 18874368 g25 ||| rotate 24117248 4194304 g26 ||| rotate 24117248 13631488 g27 ||| rotate 24117248 23068672 g28 ||| rotate 24117248 8388608 g29 ||| rotate 24117248 17825792 g30 ||| rotate 24117248 3145728 g31 ||| rotate 24117248 12582912 g32 ||| rotate 24117248 22020096 g33 ||| rotate 24117248 7340032 g34 ||| rotate 24117248 16777216 g35 ||| rotate 24117248 2097152 g36 ||| rotate 24117248 11534336 g37 ||| rotate 24117248 20971520 g38 ||| rotate 24117248 6291456 g39) from by
  dsimp [id,save,rotate,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z1_40 : Nat := (show Entry (rotate 24117248 15728640 g40 ||| rotate 24117248 1048576 g41 ||| rotate 24117248 10485760 g42 ||| rotate 24117248 19922944 g43 ||| rotate 24117248 5242880 g44 ||| rotate 24117248 14680064 g45 ||| rotate 24117248 0 g46 ||| rotate 24117248 9437184 g47 ||| rotate 24117248 18874368 g48 ||| rotate 24117248 4194304 g49 ||| rotate 24117248 13631488 g50 ||| rotate 24117248 23068672 g51 ||| rotate 24117248 8388608 g52 ||| rotate 24117248 17825792 g53 ||| rotate 24117248 3145728 g54 ||| rotate 24117248 12582912 g55 ||| rotate 24117248 22020096 g56 ||| rotate 24117248 7340032 g57 ||| rotate 24117248 16777216 g58 ||| rotate 24117248 2097152 g59) from by
  dsimp [id,save,rotate,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z1_60 : Nat := (show Entry (rotate 24117248 11534336 g60 ||| rotate 24117248 20971520 g61 ||| rotate 24117248 6291456 g62 ||| rotate 24117248 15728640 g63 ||| rotate 24117248 1048576 g64 ||| rotate 24117248 10485760 g65 ||| rotate 24117248 19922944 g66 ||| rotate 24117248 5242880 g67 ||| rotate 24117248 14680064 g68 ||| rotate 24117248 0 g69 ||| rotate 24117248 9437184 g70 ||| rotate 24117248 18874368 g71 ||| rotate 24117248 4194304 g72 ||| rotate 24117248 13631488 g73 ||| rotate 24117248 23068672 g74 ||| rotate 24117248 8388608 g75 ||| rotate 24117248 17825792 g76 ||| rotate 24117248 3145728 g77 ||| rotate 24117248 12582912 g78 ||| rotate 24117248 22020096 g79) from by
  dsimp [id,save,rotate,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z1_80 : Nat := (show Entry (rotate 24117248 7340032 g80 ||| rotate 24117248 16777216 g81 ||| rotate 24117248 2097152 g82 ||| rotate 24117248 11534336 g83 ||| rotate 24117248 20971520 g84 ||| rotate 24117248 6291456 g85 ||| rotate 24117248 15728640 g86 ||| rotate 24117248 1048576 g87 ||| rotate 24117248 10485760 g88 ||| rotate 24117248 19922944 g89 ||| rotate 24117248 5242880 g90 ||| rotate 24117248 14680064 g91 ||| rotate 24117248 0 g92 ||| rotate 24117248 9437184 g93 ||| rotate 24117248 18874368 g94 ||| rotate 24117248 4194304 g95 ||| rotate 24117248 13631488 g96 ||| rotate 24117248 23068672 g97 ||| rotate 24117248 8388608 g98 ||| rotate 24117248 17825792 g99) from by
  dsimp [id,save,rotate,g80,g81,g82,g83,g84,g85,g86,g87,g88,g89,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z1_100 : Nat := (show Entry (rotate 24117248 3145728 g100 ||| rotate 24117248 12582912 g101 ||| rotate 24117248 22020096 g102 ||| rotate 24117248 7340032 g103 ||| rotate 24117248 16777216 g104 ||| rotate 24117248 2097152 g105 ||| rotate 24117248 11534336 g106 ||| rotate 24117248 20971520 g107 ||| rotate 24117248 6291456 g108 ||| rotate 24117248 15728640 g109 ||| rotate 24117248 1048576 g110 ||| rotate 24117248 10485760 g111 ||| rotate 24117248 19922944 g112 ||| rotate 24117248 5242880 g113 ||| rotate 24117248 14680064 g114 ||| rotate 24117248 0 g115 ||| rotate 24117248 9437184 g116 ||| rotate 24117248 18874368 g117 ||| rotate 24117248 4194304 g118 ||| rotate 24117248 13631488 g119) from by
  dsimp [id,save,rotate,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z1_120 : Nat := (show Entry (rotate 24117248 23068672 g120 ||| rotate 24117248 8388608 g121 ||| rotate 24117248 17825792 g122 ||| rotate 24117248 3145728 g123 ||| rotate 24117248 12582912 g124 ||| rotate 24117248 22020096 g125 ||| rotate 24117248 7340032 g126 ||| rotate 24117248 16777216 g127) from by
  dsimp [id,save,rotate,g120,g121,g122,g123,g124,g125,g126,g127]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def d1 : Nat := (show Entry (z1_0 ||| z1_20 ||| z1_40 ||| z1_60 ||| z1_80 ||| z1_100 ||| z1_120) from by
  dsimp [id,save,z1_0,z1_20,z1_40,z1_60,z1_80,z1_100,z1_120]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z2_0 : Nat := (show Entry (rotate 32505856 0 g0 ||| rotate 32505856 1048576 g1 ||| rotate 32505856 2097152 g2 ||| rotate 32505856 3145728 g3 ||| rotate 32505856 4194304 g4 ||| rotate 32505856 5242880 g5 ||| rotate 32505856 6291456 g6 ||| rotate 32505856 7340032 g7 ||| rotate 32505856 8388608 g8 ||| rotate 32505856 9437184 g9 ||| rotate 32505856 10485760 g10 ||| rotate 32505856 11534336 g11 ||| rotate 32505856 12582912 g12 ||| rotate 32505856 13631488 g13 ||| rotate 32505856 14680064 g14 ||| rotate 32505856 15728640 g15 ||| rotate 32505856 16777216 g16) from by
  dsimp [id,save,rotate,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z2_17 : Nat := (show Entry (rotate 32505856 17825792 g17 ||| rotate 32505856 18874368 g18 ||| rotate 32505856 19922944 g19 ||| rotate 32505856 20971520 g20 ||| rotate 32505856 22020096 g21 ||| rotate 32505856 23068672 g22 ||| rotate 32505856 24117248 g23 ||| rotate 32505856 25165824 g24 ||| rotate 32505856 26214400 g25 ||| rotate 32505856 27262976 g26 ||| rotate 32505856 28311552 g27 ||| rotate 32505856 29360128 g28 ||| rotate 32505856 30408704 g29 ||| rotate 32505856 31457280 g30 ||| rotate 32505856 0 g31 ||| rotate 32505856 1048576 g32 ||| rotate 32505856 2097152 g33) from by
  dsimp [id,save,rotate,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32,g33]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z2_34 : Nat := (show Entry (rotate 32505856 3145728 g34 ||| rotate 32505856 4194304 g35 ||| rotate 32505856 5242880 g36 ||| rotate 32505856 6291456 g37 ||| rotate 32505856 7340032 g38 ||| rotate 32505856 8388608 g39 ||| rotate 32505856 9437184 g40 ||| rotate 32505856 10485760 g41 ||| rotate 32505856 11534336 g42 ||| rotate 32505856 12582912 g43 ||| rotate 32505856 13631488 g44 ||| rotate 32505856 14680064 g45 ||| rotate 32505856 15728640 g46 ||| rotate 32505856 16777216 g47 ||| rotate 32505856 17825792 g48 ||| rotate 32505856 18874368 g49 ||| rotate 32505856 19922944 g50) from by
  dsimp [id,save,rotate,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49,g50]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z2_51 : Nat := (show Entry (rotate 32505856 20971520 g51 ||| rotate 32505856 22020096 g52 ||| rotate 32505856 23068672 g53 ||| rotate 32505856 24117248 g54 ||| rotate 32505856 25165824 g55 ||| rotate 32505856 26214400 g56 ||| rotate 32505856 27262976 g57 ||| rotate 32505856 28311552 g58 ||| rotate 32505856 29360128 g59 ||| rotate 32505856 30408704 g60 ||| rotate 32505856 31457280 g61 ||| rotate 32505856 0 g62 ||| rotate 32505856 1048576 g63 ||| rotate 32505856 2097152 g64 ||| rotate 32505856 3145728 g65 ||| rotate 32505856 4194304 g66 ||| rotate 32505856 5242880 g67) from by
  dsimp [id,save,rotate,g51,g52,g53,g54,g55,g56,g57,g58,g59,g60,g61,g62,g63,g64,g65,g66,g67]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z2_68 : Nat := (show Entry (rotate 32505856 6291456 g68 ||| rotate 32505856 7340032 g69 ||| rotate 32505856 8388608 g70 ||| rotate 32505856 9437184 g71 ||| rotate 32505856 10485760 g72 ||| rotate 32505856 11534336 g73 ||| rotate 32505856 12582912 g74 ||| rotate 32505856 13631488 g75 ||| rotate 32505856 14680064 g76 ||| rotate 32505856 15728640 g77 ||| rotate 32505856 16777216 g78 ||| rotate 32505856 17825792 g79 ||| rotate 32505856 18874368 g80 ||| rotate 32505856 19922944 g81 ||| rotate 32505856 20971520 g82 ||| rotate 32505856 22020096 g83 ||| rotate 32505856 23068672 g84) from by
  dsimp [id,save,rotate,g68,g69,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79,g80,g81,g82,g83,g84]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z2_85 : Nat := (show Entry (rotate 32505856 24117248 g85 ||| rotate 32505856 25165824 g86 ||| rotate 32505856 26214400 g87 ||| rotate 32505856 27262976 g88 ||| rotate 32505856 28311552 g89 ||| rotate 32505856 29360128 g90 ||| rotate 32505856 30408704 g91 ||| rotate 32505856 31457280 g92 ||| rotate 32505856 0 g93 ||| rotate 32505856 1048576 g94 ||| rotate 32505856 2097152 g95 ||| rotate 32505856 3145728 g96 ||| rotate 32505856 4194304 g97 ||| rotate 32505856 5242880 g98 ||| rotate 32505856 6291456 g99 ||| rotate 32505856 7340032 g100 ||| rotate 32505856 8388608 g101) from by
  dsimp [id,save,rotate,g85,g86,g87,g88,g89,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99,g100,g101]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z2_102 : Nat := (show Entry (rotate 32505856 9437184 g102 ||| rotate 32505856 10485760 g103 ||| rotate 32505856 11534336 g104 ||| rotate 32505856 12582912 g105 ||| rotate 32505856 13631488 g106 ||| rotate 32505856 14680064 g107 ||| rotate 32505856 15728640 g108 ||| rotate 32505856 16777216 g109 ||| rotate 32505856 17825792 g110 ||| rotate 32505856 18874368 g111 ||| rotate 32505856 19922944 g112 ||| rotate 32505856 20971520 g113 ||| rotate 32505856 22020096 g114 ||| rotate 32505856 23068672 g115 ||| rotate 32505856 24117248 g116 ||| rotate 32505856 25165824 g117 ||| rotate 32505856 26214400 g118) from by
  dsimp [id,save,rotate,g102,g103,g104,g105,g106,g107,g108,g109,g110,g111,g112,g113,g114,g115,g116,g117,g118]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z2_119 : Nat := (show Entry (rotate 32505856 27262976 g119 ||| rotate 32505856 28311552 g120 ||| rotate 32505856 29360128 g121 ||| rotate 32505856 30408704 g122 ||| rotate 32505856 31457280 g123 ||| rotate 32505856 0 g124 ||| rotate 32505856 1048576 g125 ||| rotate 32505856 2097152 g126 ||| rotate 32505856 3145728 g127) from by
  dsimp [id,save,rotate,g119,g120,g121,g122,g123,g124,g125,g126,g127]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def d2 : Nat := (show Entry (z2_0 ||| z2_17 ||| z2_34 ||| z2_51 ||| z2_68 ||| z2_85 ||| z2_102 ||| z2_119) from by
  dsimp [id,save,z2_0,z2_17,z2_34,z2_51,z2_68,z2_85,z2_102,z2_119]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z3_0 : Nat := (show Entry (rotate 33554432 0 g0 ||| rotate 33554432 0 g1 ||| rotate 33554432 0 g2 ||| rotate 33554432 0 g3 ||| rotate 33554432 0 g4 ||| rotate 33554432 0 g5 ||| rotate 33554432 0 g6 ||| rotate 33554432 0 g7 ||| rotate 33554432 0 g8 ||| rotate 33554432 0 g9 ||| rotate 33554432 0 g10 ||| rotate 33554432 0 g11 ||| rotate 33554432 0 g12 ||| rotate 33554432 0 g13 ||| rotate 33554432 0 g14 ||| rotate 33554432 0 g15 ||| rotate 33554432 0 g16) from by
  dsimp [id,save,rotate,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z3_17 : Nat := (show Entry (rotate 33554432 0 g17 ||| rotate 33554432 0 g18 ||| rotate 33554432 0 g19 ||| rotate 33554432 0 g20 ||| rotate 33554432 0 g21 ||| rotate 33554432 0 g22 ||| rotate 33554432 0 g23 ||| rotate 33554432 0 g24 ||| rotate 33554432 0 g25 ||| rotate 33554432 0 g26 ||| rotate 33554432 0 g27 ||| rotate 33554432 0 g28 ||| rotate 33554432 0 g29 ||| rotate 33554432 0 g30 ||| rotate 33554432 0 g31 ||| rotate 33554432 0 g32 ||| rotate 33554432 0 g33) from by
  dsimp [id,save,rotate,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32,g33]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z3_34 : Nat := (show Entry (rotate 33554432 0 g34 ||| rotate 33554432 0 g35 ||| rotate 33554432 0 g36 ||| rotate 33554432 0 g37 ||| rotate 33554432 0 g38 ||| rotate 33554432 0 g39 ||| rotate 33554432 0 g40 ||| rotate 33554432 0 g41 ||| rotate 33554432 0 g42 ||| rotate 33554432 0 g43 ||| rotate 33554432 0 g44 ||| rotate 33554432 0 g45 ||| rotate 33554432 0 g46 ||| rotate 33554432 0 g47 ||| rotate 33554432 0 g48 ||| rotate 33554432 0 g49 ||| rotate 33554432 0 g50) from by
  dsimp [id,save,rotate,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49,g50]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z3_51 : Nat := (show Entry (rotate 33554432 0 g51 ||| rotate 33554432 0 g52 ||| rotate 33554432 0 g53 ||| rotate 33554432 0 g54 ||| rotate 33554432 0 g55 ||| rotate 33554432 0 g56 ||| rotate 33554432 0 g57 ||| rotate 33554432 0 g58 ||| rotate 33554432 0 g59 ||| rotate 33554432 0 g60 ||| rotate 33554432 0 g61 ||| rotate 33554432 0 g62 ||| rotate 33554432 0 g63 ||| rotate 33554432 0 g64 ||| rotate 33554432 0 g65 ||| rotate 33554432 0 g66 ||| rotate 33554432 0 g67) from by
  dsimp [id,save,rotate,g51,g52,g53,g54,g55,g56,g57,g58,g59,g60,g61,g62,g63,g64,g65,g66,g67]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z3_68 : Nat := (show Entry (rotate 33554432 0 g68 ||| rotate 33554432 0 g69 ||| rotate 33554432 0 g70 ||| rotate 33554432 0 g71 ||| rotate 33554432 0 g72 ||| rotate 33554432 0 g73 ||| rotate 33554432 0 g74 ||| rotate 33554432 0 g75 ||| rotate 33554432 0 g76 ||| rotate 33554432 0 g77 ||| rotate 33554432 0 g78 ||| rotate 33554432 0 g79 ||| rotate 33554432 0 g80 ||| rotate 33554432 0 g81 ||| rotate 33554432 0 g82 ||| rotate 33554432 0 g83 ||| rotate 33554432 0 g84) from by
  dsimp [id,save,rotate,g68,g69,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79,g80,g81,g82,g83,g84]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z3_85 : Nat := (show Entry (rotate 33554432 0 g85 ||| rotate 33554432 0 g86 ||| rotate 33554432 0 g87 ||| rotate 33554432 0 g88 ||| rotate 33554432 0 g89 ||| rotate 33554432 0 g90 ||| rotate 33554432 0 g91 ||| rotate 33554432 0 g92 ||| rotate 33554432 0 g93 ||| rotate 33554432 0 g94 ||| rotate 33554432 0 g95 ||| rotate 33554432 0 g96 ||| rotate 33554432 0 g97 ||| rotate 33554432 0 g98 ||| rotate 33554432 0 g99 ||| rotate 33554432 0 g100 ||| rotate 33554432 0 g101) from by
  dsimp [id,save,rotate,g85,g86,g87,g88,g89,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99,g100,g101]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z3_102 : Nat := (show Entry (rotate 33554432 0 g102 ||| rotate 33554432 0 g103 ||| rotate 33554432 0 g104 ||| rotate 33554432 0 g105 ||| rotate 33554432 0 g106 ||| rotate 33554432 0 g107 ||| rotate 33554432 0 g108 ||| rotate 33554432 0 g109 ||| rotate 33554432 0 g110 ||| rotate 33554432 0 g111 ||| rotate 33554432 0 g112 ||| rotate 33554432 0 g113 ||| rotate 33554432 0 g114 ||| rotate 33554432 0 g115 ||| rotate 33554432 0 g116 ||| rotate 33554432 0 g117 ||| rotate 33554432 0 g118) from by
  dsimp [id,save,rotate,g102,g103,g104,g105,g106,g107,g108,g109,g110,g111,g112,g113,g114,g115,g116,g117,g118]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z3_119 : Nat := (show Entry (rotate 33554432 0 g119 ||| rotate 33554432 0 g120 ||| rotate 33554432 0 g121 ||| rotate 33554432 0 g122 ||| rotate 33554432 0 g123 ||| rotate 33554432 0 g124 ||| rotate 33554432 0 g125 ||| rotate 33554432 0 g126 ||| rotate 33554432 0 g127) from by
  dsimp [id,save,rotate,g119,g120,g121,g122,g123,g124,g125,g126,g127]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def d3 : Nat := (show Entry (z3_0 ||| z3_17 ||| z3_34 ||| z3_51 ||| z3_68 ||| z3_85 ||| z3_102 ||| z3_119) from by
  dsimp [id,save,z3_0,z3_17,z3_34,z3_51,z3_68,z3_85,z3_102,z3_119]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z4_0 : Nat := (show Entry (rotate 45088768 0 g0 ||| rotate 45088768 33554432 g1 ||| rotate 45088768 22020096 g2 ||| rotate 45088768 10485760 g3 ||| rotate 45088768 44040192 g4 ||| rotate 45088768 32505856 g5 ||| rotate 45088768 20971520 g6 ||| rotate 45088768 9437184 g7 ||| rotate 45088768 42991616 g8 ||| rotate 45088768 31457280 g9 ||| rotate 45088768 19922944 g10 ||| rotate 45088768 8388608 g11 ||| rotate 45088768 41943040 g12 ||| rotate 45088768 30408704 g13) from by
  dsimp [id,save,rotate,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z4_14 : Nat := (show Entry (rotate 45088768 18874368 g14 ||| rotate 45088768 7340032 g15 ||| rotate 45088768 40894464 g16 ||| rotate 45088768 29360128 g17 ||| rotate 45088768 17825792 g18 ||| rotate 45088768 6291456 g19 ||| rotate 45088768 39845888 g20 ||| rotate 45088768 28311552 g21 ||| rotate 45088768 16777216 g22 ||| rotate 45088768 5242880 g23 ||| rotate 45088768 38797312 g24 ||| rotate 45088768 27262976 g25 ||| rotate 45088768 15728640 g26 ||| rotate 45088768 4194304 g27) from by
  dsimp [id,save,rotate,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z4_28 : Nat := (show Entry (rotate 45088768 37748736 g28 ||| rotate 45088768 26214400 g29 ||| rotate 45088768 14680064 g30 ||| rotate 45088768 3145728 g31 ||| rotate 45088768 36700160 g32 ||| rotate 45088768 25165824 g33 ||| rotate 45088768 13631488 g34 ||| rotate 45088768 2097152 g35 ||| rotate 45088768 35651584 g36 ||| rotate 45088768 24117248 g37 ||| rotate 45088768 12582912 g38 ||| rotate 45088768 1048576 g39 ||| rotate 45088768 34603008 g40 ||| rotate 45088768 23068672 g41) from by
  dsimp [id,save,rotate,g28,g29,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39,g40,g41]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z4_42 : Nat := (show Entry (rotate 45088768 11534336 g42 ||| rotate 45088768 0 g43 ||| rotate 45088768 33554432 g44 ||| rotate 45088768 22020096 g45 ||| rotate 45088768 10485760 g46 ||| rotate 45088768 44040192 g47 ||| rotate 45088768 32505856 g48 ||| rotate 45088768 20971520 g49 ||| rotate 45088768 9437184 g50 ||| rotate 45088768 42991616 g51 ||| rotate 45088768 31457280 g52 ||| rotate 45088768 19922944 g53 ||| rotate 45088768 8388608 g54 ||| rotate 45088768 41943040 g55) from by
  dsimp [id,save,rotate,g42,g43,g44,g45,g46,g47,g48,g49,g50,g51,g52,g53,g54,g55]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z4_56 : Nat := (show Entry (rotate 45088768 30408704 g56 ||| rotate 45088768 18874368 g57 ||| rotate 45088768 7340032 g58 ||| rotate 45088768 40894464 g59 ||| rotate 45088768 29360128 g60 ||| rotate 45088768 17825792 g61 ||| rotate 45088768 6291456 g62 ||| rotate 45088768 39845888 g63 ||| rotate 45088768 28311552 g64 ||| rotate 45088768 16777216 g65 ||| rotate 45088768 5242880 g66 ||| rotate 45088768 38797312 g67 ||| rotate 45088768 27262976 g68 ||| rotate 45088768 15728640 g69) from by
  dsimp [id,save,rotate,g56,g57,g58,g59,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z4_70 : Nat := (show Entry (rotate 45088768 4194304 g70 ||| rotate 45088768 37748736 g71 ||| rotate 45088768 26214400 g72 ||| rotate 45088768 14680064 g73 ||| rotate 45088768 3145728 g74 ||| rotate 45088768 36700160 g75 ||| rotate 45088768 25165824 g76 ||| rotate 45088768 13631488 g77 ||| rotate 45088768 2097152 g78 ||| rotate 45088768 35651584 g79 ||| rotate 45088768 24117248 g80 ||| rotate 45088768 12582912 g81 ||| rotate 45088768 1048576 g82 ||| rotate 45088768 34603008 g83) from by
  dsimp [id,save,rotate,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79,g80,g81,g82,g83]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z4_84 : Nat := (show Entry (rotate 45088768 23068672 g84 ||| rotate 45088768 11534336 g85 ||| rotate 45088768 0 g86 ||| rotate 45088768 33554432 g87 ||| rotate 45088768 22020096 g88 ||| rotate 45088768 10485760 g89 ||| rotate 45088768 44040192 g90 ||| rotate 45088768 32505856 g91 ||| rotate 45088768 20971520 g92 ||| rotate 45088768 9437184 g93 ||| rotate 45088768 42991616 g94 ||| rotate 45088768 31457280 g95 ||| rotate 45088768 19922944 g96 ||| rotate 45088768 8388608 g97) from by
  dsimp [id,save,rotate,g84,g85,g86,g87,g88,g89,g90,g91,g92,g93,g94,g95,g96,g97]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z4_98 : Nat := (show Entry (rotate 45088768 41943040 g98 ||| rotate 45088768 30408704 g99 ||| rotate 45088768 18874368 g100 ||| rotate 45088768 7340032 g101 ||| rotate 45088768 40894464 g102 ||| rotate 45088768 29360128 g103 ||| rotate 45088768 17825792 g104 ||| rotate 45088768 6291456 g105 ||| rotate 45088768 39845888 g106 ||| rotate 45088768 28311552 g107 ||| rotate 45088768 16777216 g108 ||| rotate 45088768 5242880 g109 ||| rotate 45088768 38797312 g110 ||| rotate 45088768 27262976 g111) from by
  dsimp [id,save,rotate,g98,g99,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109,g110,g111]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z4_112 : Nat := (show Entry (rotate 45088768 15728640 g112 ||| rotate 45088768 4194304 g113 ||| rotate 45088768 37748736 g114 ||| rotate 45088768 26214400 g115 ||| rotate 45088768 14680064 g116 ||| rotate 45088768 3145728 g117 ||| rotate 45088768 36700160 g118 ||| rotate 45088768 25165824 g119 ||| rotate 45088768 13631488 g120 ||| rotate 45088768 2097152 g121 ||| rotate 45088768 35651584 g122 ||| rotate 45088768 24117248 g123 ||| rotate 45088768 12582912 g124 ||| rotate 45088768 1048576 g125) from by
  dsimp [id,save,rotate,g112,g113,g114,g115,g116,g117,g118,g119,g120,g121,g122,g123,g124,g125]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z4_126 : Nat := (show Entry (rotate 45088768 34603008 g126 ||| rotate 45088768 23068672 g127) from by
  dsimp [id,save,rotate,g126,g127]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def d4 : Nat := (show Entry (z4_0 ||| z4_14 ||| z4_28 ||| z4_42 ||| z4_56 ||| z4_70 ||| z4_84 ||| z4_98 ||| z4_112 ||| z4_126) from by
  dsimp [id,save,z4_0,z4_14,z4_28,z4_42,z4_56,z4_70,z4_84,z4_98,z4_112,z4_126]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z5_0 : Nat := (show Entry (rotate 59768832 0 g0 ||| rotate 59768832 33554432 g1 ||| rotate 59768832 7340032 g2 ||| rotate 59768832 40894464 g3 ||| rotate 59768832 14680064 g4 ||| rotate 59768832 48234496 g5 ||| rotate 59768832 22020096 g6 ||| rotate 59768832 55574528 g7 ||| rotate 59768832 29360128 g8 ||| rotate 59768832 3145728 g9 ||| rotate 59768832 36700160 g10) from by
  dsimp [id,save,rotate,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z5_11 : Nat := (show Entry (rotate 59768832 10485760 g11 ||| rotate 59768832 44040192 g12 ||| rotate 59768832 17825792 g13 ||| rotate 59768832 51380224 g14 ||| rotate 59768832 25165824 g15 ||| rotate 59768832 58720256 g16 ||| rotate 59768832 32505856 g17 ||| rotate 59768832 6291456 g18 ||| rotate 59768832 39845888 g19 ||| rotate 59768832 13631488 g20 ||| rotate 59768832 47185920 g21) from by
  dsimp [id,save,rotate,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z5_22 : Nat := (show Entry (rotate 59768832 20971520 g22 ||| rotate 59768832 54525952 g23 ||| rotate 59768832 28311552 g24 ||| rotate 59768832 2097152 g25 ||| rotate 59768832 35651584 g26 ||| rotate 59768832 9437184 g27 ||| rotate 59768832 42991616 g28 ||| rotate 59768832 16777216 g29 ||| rotate 59768832 50331648 g30 ||| rotate 59768832 24117248 g31 ||| rotate 59768832 57671680 g32) from by
  dsimp [id,save,rotate,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z5_33 : Nat := (show Entry (rotate 59768832 31457280 g33 ||| rotate 59768832 5242880 g34 ||| rotate 59768832 38797312 g35 ||| rotate 59768832 12582912 g36 ||| rotate 59768832 46137344 g37 ||| rotate 59768832 19922944 g38 ||| rotate 59768832 53477376 g39 ||| rotate 59768832 27262976 g40 ||| rotate 59768832 1048576 g41 ||| rotate 59768832 34603008 g42 ||| rotate 59768832 8388608 g43) from by
  dsimp [id,save,rotate,g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z5_44 : Nat := (show Entry (rotate 59768832 41943040 g44 ||| rotate 59768832 15728640 g45 ||| rotate 59768832 49283072 g46 ||| rotate 59768832 23068672 g47 ||| rotate 59768832 56623104 g48 ||| rotate 59768832 30408704 g49 ||| rotate 59768832 4194304 g50 ||| rotate 59768832 37748736 g51 ||| rotate 59768832 11534336 g52 ||| rotate 59768832 45088768 g53 ||| rotate 59768832 18874368 g54) from by
  dsimp [id,save,rotate,g44,g45,g46,g47,g48,g49,g50,g51,g52,g53,g54]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z5_55 : Nat := (show Entry (rotate 59768832 52428800 g55 ||| rotate 59768832 26214400 g56 ||| rotate 59768832 0 g57 ||| rotate 59768832 33554432 g58 ||| rotate 59768832 7340032 g59 ||| rotate 59768832 40894464 g60 ||| rotate 59768832 14680064 g61 ||| rotate 59768832 48234496 g62 ||| rotate 59768832 22020096 g63 ||| rotate 59768832 55574528 g64 ||| rotate 59768832 29360128 g65) from by
  dsimp [id,save,rotate,g55,g56,g57,g58,g59,g60,g61,g62,g63,g64,g65]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z5_66 : Nat := (show Entry (rotate 59768832 3145728 g66 ||| rotate 59768832 36700160 g67 ||| rotate 59768832 10485760 g68 ||| rotate 59768832 44040192 g69 ||| rotate 59768832 17825792 g70 ||| rotate 59768832 51380224 g71 ||| rotate 59768832 25165824 g72 ||| rotate 59768832 58720256 g73 ||| rotate 59768832 32505856 g74 ||| rotate 59768832 6291456 g75 ||| rotate 59768832 39845888 g76) from by
  dsimp [id,save,rotate,g66,g67,g68,g69,g70,g71,g72,g73,g74,g75,g76]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z5_77 : Nat := (show Entry (rotate 59768832 13631488 g77 ||| rotate 59768832 47185920 g78 ||| rotate 59768832 20971520 g79 ||| rotate 59768832 54525952 g80 ||| rotate 59768832 28311552 g81 ||| rotate 59768832 2097152 g82 ||| rotate 59768832 35651584 g83 ||| rotate 59768832 9437184 g84 ||| rotate 59768832 42991616 g85 ||| rotate 59768832 16777216 g86 ||| rotate 59768832 50331648 g87) from by
  dsimp [id,save,rotate,g77,g78,g79,g80,g81,g82,g83,g84,g85,g86,g87]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z5_88 : Nat := (show Entry (rotate 59768832 24117248 g88 ||| rotate 59768832 57671680 g89 ||| rotate 59768832 31457280 g90 ||| rotate 59768832 5242880 g91 ||| rotate 59768832 38797312 g92 ||| rotate 59768832 12582912 g93 ||| rotate 59768832 46137344 g94 ||| rotate 59768832 19922944 g95 ||| rotate 59768832 53477376 g96 ||| rotate 59768832 27262976 g97 ||| rotate 59768832 1048576 g98) from by
  dsimp [id,save,rotate,g88,g89,g90,g91,g92,g93,g94,g95,g96,g97,g98]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z5_99 : Nat := (show Entry (rotate 59768832 34603008 g99 ||| rotate 59768832 8388608 g100 ||| rotate 59768832 41943040 g101 ||| rotate 59768832 15728640 g102 ||| rotate 59768832 49283072 g103 ||| rotate 59768832 23068672 g104 ||| rotate 59768832 56623104 g105 ||| rotate 59768832 30408704 g106 ||| rotate 59768832 4194304 g107 ||| rotate 59768832 37748736 g108 ||| rotate 59768832 11534336 g109) from by
  dsimp [id,save,rotate,g99,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z5_110 : Nat := (show Entry (rotate 59768832 45088768 g110 ||| rotate 59768832 18874368 g111 ||| rotate 59768832 52428800 g112 ||| rotate 59768832 26214400 g113 ||| rotate 59768832 0 g114 ||| rotate 59768832 33554432 g115 ||| rotate 59768832 7340032 g116 ||| rotate 59768832 40894464 g117 ||| rotate 59768832 14680064 g118 ||| rotate 59768832 48234496 g119 ||| rotate 59768832 22020096 g120) from by
  dsimp [id,save,rotate,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119,g120]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z5_121 : Nat := (show Entry (rotate 59768832 55574528 g121 ||| rotate 59768832 29360128 g122 ||| rotate 59768832 3145728 g123 ||| rotate 59768832 36700160 g124 ||| rotate 59768832 10485760 g125 ||| rotate 59768832 44040192 g126 ||| rotate 59768832 17825792 g127) from by
  dsimp [id,save,rotate,g121,g122,g123,g124,g125,g126,g127]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def d5 : Nat := (show Entry (z5_0 ||| z5_11 ||| z5_22 ||| z5_33 ||| z5_44 ||| z5_55 ||| z5_66 ||| z5_77 ||| z5_88 ||| z5_99 ||| z5_110 ||| z5_121) from by
  dsimp [id,save,z5_0,z5_11,z5_22,z5_33,z5_44,z5_55,z5_66,z5_77,z5_88,z5_99,z5_110,z5_121]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z6_0 : Nat := (show Entry (rotate 61865984 0 g0 ||| rotate 61865984 33554432 g1 ||| rotate 61865984 5242880 g2 ||| rotate 61865984 38797312 g3 ||| rotate 61865984 10485760 g4 ||| rotate 61865984 44040192 g5 ||| rotate 61865984 15728640 g6 ||| rotate 61865984 49283072 g7 ||| rotate 61865984 20971520 g8 ||| rotate 61865984 54525952 g9 ||| rotate 61865984 26214400 g10) from by
  dsimp [id,save,rotate,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z6_11 : Nat := (show Entry (rotate 61865984 59768832 g11 ||| rotate 61865984 31457280 g12 ||| rotate 61865984 3145728 g13 ||| rotate 61865984 36700160 g14 ||| rotate 61865984 8388608 g15 ||| rotate 61865984 41943040 g16 ||| rotate 61865984 13631488 g17 ||| rotate 61865984 47185920 g18 ||| rotate 61865984 18874368 g19 ||| rotate 61865984 52428800 g20 ||| rotate 61865984 24117248 g21) from by
  dsimp [id,save,rotate,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z6_22 : Nat := (show Entry (rotate 61865984 57671680 g22 ||| rotate 61865984 29360128 g23 ||| rotate 61865984 1048576 g24 ||| rotate 61865984 34603008 g25 ||| rotate 61865984 6291456 g26 ||| rotate 61865984 39845888 g27 ||| rotate 61865984 11534336 g28 ||| rotate 61865984 45088768 g29 ||| rotate 61865984 16777216 g30 ||| rotate 61865984 50331648 g31 ||| rotate 61865984 22020096 g32) from by
  dsimp [id,save,rotate,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z6_33 : Nat := (show Entry (rotate 61865984 55574528 g33 ||| rotate 61865984 27262976 g34 ||| rotate 61865984 60817408 g35 ||| rotate 61865984 32505856 g36 ||| rotate 61865984 4194304 g37 ||| rotate 61865984 37748736 g38 ||| rotate 61865984 9437184 g39 ||| rotate 61865984 42991616 g40 ||| rotate 61865984 14680064 g41 ||| rotate 61865984 48234496 g42 ||| rotate 61865984 19922944 g43) from by
  dsimp [id,save,rotate,g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z6_44 : Nat := (show Entry (rotate 61865984 53477376 g44 ||| rotate 61865984 25165824 g45 ||| rotate 61865984 58720256 g46 ||| rotate 61865984 30408704 g47 ||| rotate 61865984 2097152 g48 ||| rotate 61865984 35651584 g49 ||| rotate 61865984 7340032 g50 ||| rotate 61865984 40894464 g51 ||| rotate 61865984 12582912 g52 ||| rotate 61865984 46137344 g53 ||| rotate 61865984 17825792 g54) from by
  dsimp [id,save,rotate,g44,g45,g46,g47,g48,g49,g50,g51,g52,g53,g54]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z6_55 : Nat := (show Entry (rotate 61865984 51380224 g55 ||| rotate 61865984 23068672 g56 ||| rotate 61865984 56623104 g57 ||| rotate 61865984 28311552 g58 ||| rotate 61865984 0 g59 ||| rotate 61865984 33554432 g60 ||| rotate 61865984 5242880 g61 ||| rotate 61865984 38797312 g62 ||| rotate 61865984 10485760 g63 ||| rotate 61865984 44040192 g64 ||| rotate 61865984 15728640 g65) from by
  dsimp [id,save,rotate,g55,g56,g57,g58,g59,g60,g61,g62,g63,g64,g65]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z6_66 : Nat := (show Entry (rotate 61865984 49283072 g66 ||| rotate 61865984 20971520 g67 ||| rotate 61865984 54525952 g68 ||| rotate 61865984 26214400 g69 ||| rotate 61865984 59768832 g70 ||| rotate 61865984 31457280 g71 ||| rotate 61865984 3145728 g72 ||| rotate 61865984 36700160 g73 ||| rotate 61865984 8388608 g74 ||| rotate 61865984 41943040 g75 ||| rotate 61865984 13631488 g76) from by
  dsimp [id,save,rotate,g66,g67,g68,g69,g70,g71,g72,g73,g74,g75,g76]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z6_77 : Nat := (show Entry (rotate 61865984 47185920 g77 ||| rotate 61865984 18874368 g78 ||| rotate 61865984 52428800 g79 ||| rotate 61865984 24117248 g80 ||| rotate 61865984 57671680 g81 ||| rotate 61865984 29360128 g82 ||| rotate 61865984 1048576 g83 ||| rotate 61865984 34603008 g84 ||| rotate 61865984 6291456 g85 ||| rotate 61865984 39845888 g86 ||| rotate 61865984 11534336 g87) from by
  dsimp [id,save,rotate,g77,g78,g79,g80,g81,g82,g83,g84,g85,g86,g87]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z6_88 : Nat := (show Entry (rotate 61865984 45088768 g88 ||| rotate 61865984 16777216 g89 ||| rotate 61865984 50331648 g90 ||| rotate 61865984 22020096 g91 ||| rotate 61865984 55574528 g92 ||| rotate 61865984 27262976 g93 ||| rotate 61865984 60817408 g94 ||| rotate 61865984 32505856 g95 ||| rotate 61865984 4194304 g96 ||| rotate 61865984 37748736 g97 ||| rotate 61865984 9437184 g98) from by
  dsimp [id,save,rotate,g88,g89,g90,g91,g92,g93,g94,g95,g96,g97,g98]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z6_99 : Nat := (show Entry (rotate 61865984 42991616 g99 ||| rotate 61865984 14680064 g100 ||| rotate 61865984 48234496 g101 ||| rotate 61865984 19922944 g102 ||| rotate 61865984 53477376 g103 ||| rotate 61865984 25165824 g104 ||| rotate 61865984 58720256 g105 ||| rotate 61865984 30408704 g106 ||| rotate 61865984 2097152 g107 ||| rotate 61865984 35651584 g108 ||| rotate 61865984 7340032 g109) from by
  dsimp [id,save,rotate,g99,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z6_110 : Nat := (show Entry (rotate 61865984 40894464 g110 ||| rotate 61865984 12582912 g111 ||| rotate 61865984 46137344 g112 ||| rotate 61865984 17825792 g113 ||| rotate 61865984 51380224 g114 ||| rotate 61865984 23068672 g115 ||| rotate 61865984 56623104 g116 ||| rotate 61865984 28311552 g117 ||| rotate 61865984 0 g118 ||| rotate 61865984 33554432 g119 ||| rotate 61865984 5242880 g120) from by
  dsimp [id,save,rotate,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119,g120]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z6_121 : Nat := (show Entry (rotate 61865984 38797312 g121 ||| rotate 61865984 10485760 g122 ||| rotate 61865984 44040192 g123 ||| rotate 61865984 15728640 g124 ||| rotate 61865984 49283072 g125 ||| rotate 61865984 20971520 g126 ||| rotate 61865984 54525952 g127) from by
  dsimp [id,save,rotate,g121,g122,g123,g124,g125,g126,g127]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def d6 : Nat := (show Entry (z6_0 ||| z6_11 ||| z6_22 ||| z6_33 ||| z6_44 ||| z6_55 ||| z6_66 ||| z6_77 ||| z6_88 ||| z6_99 ||| z6_110 ||| z6_121) from by
  dsimp [id,save,z6_0,z6_11,z6_22,z6_33,z6_44,z6_55,z6_66,z6_77,z6_88,z6_99,z6_110,z6_121]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z7_0 : Nat := (show Entry (rotate 63963136 0 g0 ||| rotate 63963136 33554432 g1 ||| rotate 63963136 3145728 g2 ||| rotate 63963136 36700160 g3 ||| rotate 63963136 6291456 g4 ||| rotate 63963136 39845888 g5 ||| rotate 63963136 9437184 g6 ||| rotate 63963136 42991616 g7 ||| rotate 63963136 12582912 g8 ||| rotate 63963136 46137344 g9 ||| rotate 63963136 15728640 g10) from by
  dsimp [id,save,rotate,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z7_11 : Nat := (show Entry (rotate 63963136 49283072 g11 ||| rotate 63963136 18874368 g12 ||| rotate 63963136 52428800 g13 ||| rotate 63963136 22020096 g14 ||| rotate 63963136 55574528 g15 ||| rotate 63963136 25165824 g16 ||| rotate 63963136 58720256 g17 ||| rotate 63963136 28311552 g18 ||| rotate 63963136 61865984 g19 ||| rotate 63963136 31457280 g20 ||| rotate 63963136 1048576 g21) from by
  dsimp [id,save,rotate,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z7_22 : Nat := (show Entry (rotate 63963136 34603008 g22 ||| rotate 63963136 4194304 g23 ||| rotate 63963136 37748736 g24 ||| rotate 63963136 7340032 g25 ||| rotate 63963136 40894464 g26 ||| rotate 63963136 10485760 g27 ||| rotate 63963136 44040192 g28 ||| rotate 63963136 13631488 g29 ||| rotate 63963136 47185920 g30 ||| rotate 63963136 16777216 g31 ||| rotate 63963136 50331648 g32) from by
  dsimp [id,save,rotate,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z7_33 : Nat := (show Entry (rotate 63963136 19922944 g33 ||| rotate 63963136 53477376 g34 ||| rotate 63963136 23068672 g35 ||| rotate 63963136 56623104 g36 ||| rotate 63963136 26214400 g37 ||| rotate 63963136 59768832 g38 ||| rotate 63963136 29360128 g39 ||| rotate 63963136 62914560 g40 ||| rotate 63963136 32505856 g41 ||| rotate 63963136 2097152 g42 ||| rotate 63963136 35651584 g43) from by
  dsimp [id,save,rotate,g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z7_44 : Nat := (show Entry (rotate 63963136 5242880 g44 ||| rotate 63963136 38797312 g45 ||| rotate 63963136 8388608 g46 ||| rotate 63963136 41943040 g47 ||| rotate 63963136 11534336 g48 ||| rotate 63963136 45088768 g49 ||| rotate 63963136 14680064 g50 ||| rotate 63963136 48234496 g51 ||| rotate 63963136 17825792 g52 ||| rotate 63963136 51380224 g53 ||| rotate 63963136 20971520 g54) from by
  dsimp [id,save,rotate,g44,g45,g46,g47,g48,g49,g50,g51,g52,g53,g54]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z7_55 : Nat := (show Entry (rotate 63963136 54525952 g55 ||| rotate 63963136 24117248 g56 ||| rotate 63963136 57671680 g57 ||| rotate 63963136 27262976 g58 ||| rotate 63963136 60817408 g59 ||| rotate 63963136 30408704 g60 ||| rotate 63963136 0 g61 ||| rotate 63963136 33554432 g62 ||| rotate 63963136 3145728 g63 ||| rotate 63963136 36700160 g64 ||| rotate 63963136 6291456 g65) from by
  dsimp [id,save,rotate,g55,g56,g57,g58,g59,g60,g61,g62,g63,g64,g65]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z7_66 : Nat := (show Entry (rotate 63963136 39845888 g66 ||| rotate 63963136 9437184 g67 ||| rotate 63963136 42991616 g68 ||| rotate 63963136 12582912 g69 ||| rotate 63963136 46137344 g70 ||| rotate 63963136 15728640 g71 ||| rotate 63963136 49283072 g72 ||| rotate 63963136 18874368 g73 ||| rotate 63963136 52428800 g74 ||| rotate 63963136 22020096 g75 ||| rotate 63963136 55574528 g76) from by
  dsimp [id,save,rotate,g66,g67,g68,g69,g70,g71,g72,g73,g74,g75,g76]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z7_77 : Nat := (show Entry (rotate 63963136 25165824 g77 ||| rotate 63963136 58720256 g78 ||| rotate 63963136 28311552 g79 ||| rotate 63963136 61865984 g80 ||| rotate 63963136 31457280 g81 ||| rotate 63963136 1048576 g82 ||| rotate 63963136 34603008 g83 ||| rotate 63963136 4194304 g84 ||| rotate 63963136 37748736 g85 ||| rotate 63963136 7340032 g86 ||| rotate 63963136 40894464 g87) from by
  dsimp [id,save,rotate,g77,g78,g79,g80,g81,g82,g83,g84,g85,g86,g87]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z7_88 : Nat := (show Entry (rotate 63963136 10485760 g88 ||| rotate 63963136 44040192 g89 ||| rotate 63963136 13631488 g90 ||| rotate 63963136 47185920 g91 ||| rotate 63963136 16777216 g92 ||| rotate 63963136 50331648 g93 ||| rotate 63963136 19922944 g94 ||| rotate 63963136 53477376 g95 ||| rotate 63963136 23068672 g96 ||| rotate 63963136 56623104 g97 ||| rotate 63963136 26214400 g98) from by
  dsimp [id,save,rotate,g88,g89,g90,g91,g92,g93,g94,g95,g96,g97,g98]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z7_99 : Nat := (show Entry (rotate 63963136 59768832 g99 ||| rotate 63963136 29360128 g100 ||| rotate 63963136 62914560 g101 ||| rotate 63963136 32505856 g102 ||| rotate 63963136 2097152 g103 ||| rotate 63963136 35651584 g104 ||| rotate 63963136 5242880 g105 ||| rotate 63963136 38797312 g106 ||| rotate 63963136 8388608 g107 ||| rotate 63963136 41943040 g108 ||| rotate 63963136 11534336 g109) from by
  dsimp [id,save,rotate,g99,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z7_110 : Nat := (show Entry (rotate 63963136 45088768 g110 ||| rotate 63963136 14680064 g111 ||| rotate 63963136 48234496 g112 ||| rotate 63963136 17825792 g113 ||| rotate 63963136 51380224 g114 ||| rotate 63963136 20971520 g115 ||| rotate 63963136 54525952 g116 ||| rotate 63963136 24117248 g117 ||| rotate 63963136 57671680 g118 ||| rotate 63963136 27262976 g119 ||| rotate 63963136 60817408 g120) from by
  dsimp [id,save,rotate,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119,g120]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z7_121 : Nat := (show Entry (rotate 63963136 30408704 g121 ||| rotate 63963136 0 g122 ||| rotate 63963136 33554432 g123 ||| rotate 63963136 3145728 g124 ||| rotate 63963136 36700160 g125 ||| rotate 63963136 6291456 g126 ||| rotate 63963136 39845888 g127) from by
  dsimp [id,save,rotate,g121,g122,g123,g124,g125,g126,g127]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def d7 : Nat := (show Entry (z7_0 ||| z7_11 ||| z7_22 ||| z7_33 ||| z7_44 ||| z7_55 ||| z7_66 ||| z7_77 ||| z7_88 ||| z7_99 ||| z7_110 ||| z7_121) from by
  dsimp [id,save,z7_0,z7_11,z7_22,z7_33,z7_44,z7_55,z7_66,z7_77,z7_88,z7_99,z7_110,z7_121]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z8_0 : Nat := (show Entry (rotate 66060288 0 g0 ||| rotate 66060288 33554432 g1 ||| rotate 66060288 1048576 g2 ||| rotate 66060288 34603008 g3 ||| rotate 66060288 2097152 g4 ||| rotate 66060288 35651584 g5 ||| rotate 66060288 3145728 g6 ||| rotate 66060288 36700160 g7 ||| rotate 66060288 4194304 g8 ||| rotate 66060288 37748736 g9) from by
  dsimp [id,save,rotate,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z8_10 : Nat := (show Entry (rotate 66060288 5242880 g10 ||| rotate 66060288 38797312 g11 ||| rotate 66060288 6291456 g12 ||| rotate 66060288 39845888 g13 ||| rotate 66060288 7340032 g14 ||| rotate 66060288 40894464 g15 ||| rotate 66060288 8388608 g16 ||| rotate 66060288 41943040 g17 ||| rotate 66060288 9437184 g18 ||| rotate 66060288 42991616 g19) from by
  dsimp [id,save,rotate,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z8_20 : Nat := (show Entry (rotate 66060288 10485760 g20 ||| rotate 66060288 44040192 g21 ||| rotate 66060288 11534336 g22 ||| rotate 66060288 45088768 g23 ||| rotate 66060288 12582912 g24 ||| rotate 66060288 46137344 g25 ||| rotate 66060288 13631488 g26 ||| rotate 66060288 47185920 g27 ||| rotate 66060288 14680064 g28 ||| rotate 66060288 48234496 g29) from by
  dsimp [id,save,rotate,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z8_30 : Nat := (show Entry (rotate 66060288 15728640 g30 ||| rotate 66060288 49283072 g31 ||| rotate 66060288 16777216 g32 ||| rotate 66060288 50331648 g33 ||| rotate 66060288 17825792 g34 ||| rotate 66060288 51380224 g35 ||| rotate 66060288 18874368 g36 ||| rotate 66060288 52428800 g37 ||| rotate 66060288 19922944 g38 ||| rotate 66060288 53477376 g39) from by
  dsimp [id,save,rotate,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z8_40 : Nat := (show Entry (rotate 66060288 20971520 g40 ||| rotate 66060288 54525952 g41 ||| rotate 66060288 22020096 g42 ||| rotate 66060288 55574528 g43 ||| rotate 66060288 23068672 g44 ||| rotate 66060288 56623104 g45 ||| rotate 66060288 24117248 g46 ||| rotate 66060288 57671680 g47 ||| rotate 66060288 25165824 g48 ||| rotate 66060288 58720256 g49) from by
  dsimp [id,save,rotate,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z8_50 : Nat := (show Entry (rotate 66060288 26214400 g50 ||| rotate 66060288 59768832 g51 ||| rotate 66060288 27262976 g52 ||| rotate 66060288 60817408 g53 ||| rotate 66060288 28311552 g54 ||| rotate 66060288 61865984 g55 ||| rotate 66060288 29360128 g56 ||| rotate 66060288 62914560 g57 ||| rotate 66060288 30408704 g58 ||| rotate 66060288 63963136 g59) from by
  dsimp [id,save,rotate,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z8_60 : Nat := (show Entry (rotate 66060288 31457280 g60 ||| rotate 66060288 65011712 g61 ||| rotate 66060288 32505856 g62 ||| rotate 66060288 0 g63 ||| rotate 66060288 33554432 g64 ||| rotate 66060288 1048576 g65 ||| rotate 66060288 34603008 g66 ||| rotate 66060288 2097152 g67 ||| rotate 66060288 35651584 g68 ||| rotate 66060288 3145728 g69) from by
  dsimp [id,save,rotate,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z8_70 : Nat := (show Entry (rotate 66060288 36700160 g70 ||| rotate 66060288 4194304 g71 ||| rotate 66060288 37748736 g72 ||| rotate 66060288 5242880 g73 ||| rotate 66060288 38797312 g74 ||| rotate 66060288 6291456 g75 ||| rotate 66060288 39845888 g76 ||| rotate 66060288 7340032 g77 ||| rotate 66060288 40894464 g78 ||| rotate 66060288 8388608 g79) from by
  dsimp [id,save,rotate,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z8_80 : Nat := (show Entry (rotate 66060288 41943040 g80 ||| rotate 66060288 9437184 g81 ||| rotate 66060288 42991616 g82 ||| rotate 66060288 10485760 g83 ||| rotate 66060288 44040192 g84 ||| rotate 66060288 11534336 g85 ||| rotate 66060288 45088768 g86 ||| rotate 66060288 12582912 g87 ||| rotate 66060288 46137344 g88 ||| rotate 66060288 13631488 g89) from by
  dsimp [id,save,rotate,g80,g81,g82,g83,g84,g85,g86,g87,g88,g89]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z8_90 : Nat := (show Entry (rotate 66060288 47185920 g90 ||| rotate 66060288 14680064 g91 ||| rotate 66060288 48234496 g92 ||| rotate 66060288 15728640 g93 ||| rotate 66060288 49283072 g94 ||| rotate 66060288 16777216 g95 ||| rotate 66060288 50331648 g96 ||| rotate 66060288 17825792 g97 ||| rotate 66060288 51380224 g98 ||| rotate 66060288 18874368 g99) from by
  dsimp [id,save,rotate,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z8_100 : Nat := (show Entry (rotate 66060288 52428800 g100 ||| rotate 66060288 19922944 g101 ||| rotate 66060288 53477376 g102 ||| rotate 66060288 20971520 g103 ||| rotate 66060288 54525952 g104 ||| rotate 66060288 22020096 g105 ||| rotate 66060288 55574528 g106 ||| rotate 66060288 23068672 g107 ||| rotate 66060288 56623104 g108 ||| rotate 66060288 24117248 g109) from by
  dsimp [id,save,rotate,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z8_110 : Nat := (show Entry (rotate 66060288 57671680 g110 ||| rotate 66060288 25165824 g111 ||| rotate 66060288 58720256 g112 ||| rotate 66060288 26214400 g113 ||| rotate 66060288 59768832 g114 ||| rotate 66060288 27262976 g115 ||| rotate 66060288 60817408 g116 ||| rotate 66060288 28311552 g117 ||| rotate 66060288 61865984 g118 ||| rotate 66060288 29360128 g119) from by
  dsimp [id,save,rotate,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z8_120 : Nat := (show Entry (rotate 66060288 62914560 g120 ||| rotate 66060288 30408704 g121 ||| rotate 66060288 63963136 g122 ||| rotate 66060288 31457280 g123 ||| rotate 66060288 65011712 g124 ||| rotate 66060288 32505856 g125 ||| rotate 66060288 0 g126 ||| rotate 66060288 33554432 g127) from by
  dsimp [id,save,rotate,g120,g121,g122,g123,g124,g125,g126,g127]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def d8 : Nat := (show Entry (z8_0 ||| z8_10 ||| z8_20 ||| z8_30 ||| z8_40 ||| z8_50 ||| z8_60 ||| z8_70 ||| z8_80 ||| z8_90 ||| z8_100 ||| z8_110 ||| z8_120) from by
  dsimp [id,save,z8_0,z8_10,z8_20,z8_30,z8_40,z8_50,z8_60,z8_70,z8_80,z8_90,z8_100,z8_110,z8_120]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z9_0 : Nat := (show Entry (rotate 67108864 0 g0 ||| rotate 67108864 33554432 g1 ||| rotate 67108864 0 g2 ||| rotate 67108864 33554432 g3 ||| rotate 67108864 0 g4 ||| rotate 67108864 33554432 g5 ||| rotate 67108864 0 g6 ||| rotate 67108864 33554432 g7 ||| rotate 67108864 0 g8 ||| rotate 67108864 33554432 g9) from by
  dsimp [id,save,rotate,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z9_10 : Nat := (show Entry (rotate 67108864 0 g10 ||| rotate 67108864 33554432 g11 ||| rotate 67108864 0 g12 ||| rotate 67108864 33554432 g13 ||| rotate 67108864 0 g14 ||| rotate 67108864 33554432 g15 ||| rotate 67108864 0 g16 ||| rotate 67108864 33554432 g17 ||| rotate 67108864 0 g18 ||| rotate 67108864 33554432 g19) from by
  dsimp [id,save,rotate,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z9_20 : Nat := (show Entry (rotate 67108864 0 g20 ||| rotate 67108864 33554432 g21 ||| rotate 67108864 0 g22 ||| rotate 67108864 33554432 g23 ||| rotate 67108864 0 g24 ||| rotate 67108864 33554432 g25 ||| rotate 67108864 0 g26 ||| rotate 67108864 33554432 g27 ||| rotate 67108864 0 g28 ||| rotate 67108864 33554432 g29) from by
  dsimp [id,save,rotate,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z9_30 : Nat := (show Entry (rotate 67108864 0 g30 ||| rotate 67108864 33554432 g31 ||| rotate 67108864 0 g32 ||| rotate 67108864 33554432 g33 ||| rotate 67108864 0 g34 ||| rotate 67108864 33554432 g35 ||| rotate 67108864 0 g36 ||| rotate 67108864 33554432 g37 ||| rotate 67108864 0 g38 ||| rotate 67108864 33554432 g39) from by
  dsimp [id,save,rotate,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z9_40 : Nat := (show Entry (rotate 67108864 0 g40 ||| rotate 67108864 33554432 g41 ||| rotate 67108864 0 g42 ||| rotate 67108864 33554432 g43 ||| rotate 67108864 0 g44 ||| rotate 67108864 33554432 g45 ||| rotate 67108864 0 g46 ||| rotate 67108864 33554432 g47 ||| rotate 67108864 0 g48 ||| rotate 67108864 33554432 g49) from by
  dsimp [id,save,rotate,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z9_50 : Nat := (show Entry (rotate 67108864 0 g50 ||| rotate 67108864 33554432 g51 ||| rotate 67108864 0 g52 ||| rotate 67108864 33554432 g53 ||| rotate 67108864 0 g54 ||| rotate 67108864 33554432 g55 ||| rotate 67108864 0 g56 ||| rotate 67108864 33554432 g57 ||| rotate 67108864 0 g58 ||| rotate 67108864 33554432 g59) from by
  dsimp [id,save,rotate,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z9_60 : Nat := (show Entry (rotate 67108864 0 g60 ||| rotate 67108864 33554432 g61 ||| rotate 67108864 0 g62 ||| rotate 67108864 33554432 g63 ||| rotate 67108864 0 g64 ||| rotate 67108864 33554432 g65 ||| rotate 67108864 0 g66 ||| rotate 67108864 33554432 g67 ||| rotate 67108864 0 g68 ||| rotate 67108864 33554432 g69) from by
  dsimp [id,save,rotate,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z9_70 : Nat := (show Entry (rotate 67108864 0 g70 ||| rotate 67108864 33554432 g71 ||| rotate 67108864 0 g72 ||| rotate 67108864 33554432 g73 ||| rotate 67108864 0 g74 ||| rotate 67108864 33554432 g75 ||| rotate 67108864 0 g76 ||| rotate 67108864 33554432 g77 ||| rotate 67108864 0 g78 ||| rotate 67108864 33554432 g79) from by
  dsimp [id,save,rotate,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z9_80 : Nat := (show Entry (rotate 67108864 0 g80 ||| rotate 67108864 33554432 g81 ||| rotate 67108864 0 g82 ||| rotate 67108864 33554432 g83 ||| rotate 67108864 0 g84 ||| rotate 67108864 33554432 g85 ||| rotate 67108864 0 g86 ||| rotate 67108864 33554432 g87 ||| rotate 67108864 0 g88 ||| rotate 67108864 33554432 g89) from by
  dsimp [id,save,rotate,g80,g81,g82,g83,g84,g85,g86,g87,g88,g89]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z9_90 : Nat := (show Entry (rotate 67108864 0 g90 ||| rotate 67108864 33554432 g91 ||| rotate 67108864 0 g92 ||| rotate 67108864 33554432 g93 ||| rotate 67108864 0 g94 ||| rotate 67108864 33554432 g95 ||| rotate 67108864 0 g96 ||| rotate 67108864 33554432 g97 ||| rotate 67108864 0 g98 ||| rotate 67108864 33554432 g99) from by
  dsimp [id,save,rotate,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z9_100 : Nat := (show Entry (rotate 67108864 0 g100 ||| rotate 67108864 33554432 g101 ||| rotate 67108864 0 g102 ||| rotate 67108864 33554432 g103 ||| rotate 67108864 0 g104 ||| rotate 67108864 33554432 g105 ||| rotate 67108864 0 g106 ||| rotate 67108864 33554432 g107 ||| rotate 67108864 0 g108 ||| rotate 67108864 33554432 g109) from by
  dsimp [id,save,rotate,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z9_110 : Nat := (show Entry (rotate 67108864 0 g110 ||| rotate 67108864 33554432 g111 ||| rotate 67108864 0 g112 ||| rotate 67108864 33554432 g113 ||| rotate 67108864 0 g114 ||| rotate 67108864 33554432 g115 ||| rotate 67108864 0 g116 ||| rotate 67108864 33554432 g117 ||| rotate 67108864 0 g118 ||| rotate 67108864 33554432 g119) from by
  dsimp [id,save,rotate,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z9_120 : Nat := (show Entry (rotate 67108864 0 g120 ||| rotate 67108864 33554432 g121 ||| rotate 67108864 0 g122 ||| rotate 67108864 33554432 g123 ||| rotate 67108864 0 g124 ||| rotate 67108864 33554432 g125 ||| rotate 67108864 0 g126 ||| rotate 67108864 33554432 g127) from by
  dsimp [id,save,rotate,g120,g121,g122,g123,g124,g125,g126,g127]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def d9 : Nat := (show Entry (z9_0 ||| z9_10 ||| z9_20 ||| z9_30 ||| z9_40 ||| z9_50 ||| z9_60 ||| z9_70 ||| z9_80 ||| z9_90 ||| z9_100 ||| z9_110 ||| z9_120) from by
  dsimp [id,save,z9_0,z9_10,z9_20,z9_30,z9_40,z9_50,z9_60,z9_70,z9_80,z9_90,z9_100,z9_110,z9_120]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z10_0 : Nat := (show Entry (rotate 70254592 0 g0 ||| rotate 70254592 33554432 g1 ||| rotate 70254592 67108864 g2 ||| rotate 70254592 30408704 g3 ||| rotate 70254592 63963136 g4 ||| rotate 70254592 27262976 g5 ||| rotate 70254592 60817408 g6 ||| rotate 70254592 24117248 g7 ||| rotate 70254592 57671680 g8 ||| rotate 70254592 20971520 g9) from by
  dsimp [id,save,rotate,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z10_10 : Nat := (show Entry (rotate 70254592 54525952 g10 ||| rotate 70254592 17825792 g11 ||| rotate 70254592 51380224 g12 ||| rotate 70254592 14680064 g13 ||| rotate 70254592 48234496 g14 ||| rotate 70254592 11534336 g15 ||| rotate 70254592 45088768 g16 ||| rotate 70254592 8388608 g17 ||| rotate 70254592 41943040 g18 ||| rotate 70254592 5242880 g19) from by
  dsimp [id,save,rotate,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z10_20 : Nat := (show Entry (rotate 70254592 38797312 g20 ||| rotate 70254592 2097152 g21 ||| rotate 70254592 35651584 g22 ||| rotate 70254592 69206016 g23 ||| rotate 70254592 32505856 g24 ||| rotate 70254592 66060288 g25 ||| rotate 70254592 29360128 g26 ||| rotate 70254592 62914560 g27 ||| rotate 70254592 26214400 g28 ||| rotate 70254592 59768832 g29) from by
  dsimp [id,save,rotate,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z10_30 : Nat := (show Entry (rotate 70254592 23068672 g30 ||| rotate 70254592 56623104 g31 ||| rotate 70254592 19922944 g32 ||| rotate 70254592 53477376 g33 ||| rotate 70254592 16777216 g34 ||| rotate 70254592 50331648 g35 ||| rotate 70254592 13631488 g36 ||| rotate 70254592 47185920 g37 ||| rotate 70254592 10485760 g38 ||| rotate 70254592 44040192 g39) from by
  dsimp [id,save,rotate,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z10_40 : Nat := (show Entry (rotate 70254592 7340032 g40 ||| rotate 70254592 40894464 g41 ||| rotate 70254592 4194304 g42 ||| rotate 70254592 37748736 g43 ||| rotate 70254592 1048576 g44 ||| rotate 70254592 34603008 g45 ||| rotate 70254592 68157440 g46 ||| rotate 70254592 31457280 g47 ||| rotate 70254592 65011712 g48 ||| rotate 70254592 28311552 g49) from by
  dsimp [id,save,rotate,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z10_50 : Nat := (show Entry (rotate 70254592 61865984 g50 ||| rotate 70254592 25165824 g51 ||| rotate 70254592 58720256 g52 ||| rotate 70254592 22020096 g53 ||| rotate 70254592 55574528 g54 ||| rotate 70254592 18874368 g55 ||| rotate 70254592 52428800 g56 ||| rotate 70254592 15728640 g57 ||| rotate 70254592 49283072 g58 ||| rotate 70254592 12582912 g59) from by
  dsimp [id,save,rotate,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z10_60 : Nat := (show Entry (rotate 70254592 46137344 g60 ||| rotate 70254592 9437184 g61 ||| rotate 70254592 42991616 g62 ||| rotate 70254592 6291456 g63 ||| rotate 70254592 39845888 g64 ||| rotate 70254592 3145728 g65 ||| rotate 70254592 36700160 g66 ||| rotate 70254592 0 g67 ||| rotate 70254592 33554432 g68 ||| rotate 70254592 67108864 g69) from by
  dsimp [id,save,rotate,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z10_70 : Nat := (show Entry (rotate 70254592 30408704 g70 ||| rotate 70254592 63963136 g71 ||| rotate 70254592 27262976 g72 ||| rotate 70254592 60817408 g73 ||| rotate 70254592 24117248 g74 ||| rotate 70254592 57671680 g75 ||| rotate 70254592 20971520 g76 ||| rotate 70254592 54525952 g77 ||| rotate 70254592 17825792 g78 ||| rotate 70254592 51380224 g79) from by
  dsimp [id,save,rotate,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z10_80 : Nat := (show Entry (rotate 70254592 14680064 g80 ||| rotate 70254592 48234496 g81 ||| rotate 70254592 11534336 g82 ||| rotate 70254592 45088768 g83 ||| rotate 70254592 8388608 g84 ||| rotate 70254592 41943040 g85 ||| rotate 70254592 5242880 g86 ||| rotate 70254592 38797312 g87 ||| rotate 70254592 2097152 g88 ||| rotate 70254592 35651584 g89) from by
  dsimp [id,save,rotate,g80,g81,g82,g83,g84,g85,g86,g87,g88,g89]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z10_90 : Nat := (show Entry (rotate 70254592 69206016 g90 ||| rotate 70254592 32505856 g91 ||| rotate 70254592 66060288 g92 ||| rotate 70254592 29360128 g93 ||| rotate 70254592 62914560 g94 ||| rotate 70254592 26214400 g95 ||| rotate 70254592 59768832 g96 ||| rotate 70254592 23068672 g97 ||| rotate 70254592 56623104 g98 ||| rotate 70254592 19922944 g99) from by
  dsimp [id,save,rotate,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z10_100 : Nat := (show Entry (rotate 70254592 53477376 g100 ||| rotate 70254592 16777216 g101 ||| rotate 70254592 50331648 g102 ||| rotate 70254592 13631488 g103 ||| rotate 70254592 47185920 g104 ||| rotate 70254592 10485760 g105 ||| rotate 70254592 44040192 g106 ||| rotate 70254592 7340032 g107 ||| rotate 70254592 40894464 g108 ||| rotate 70254592 4194304 g109) from by
  dsimp [id,save,rotate,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z10_110 : Nat := (show Entry (rotate 70254592 37748736 g110 ||| rotate 70254592 1048576 g111 ||| rotate 70254592 34603008 g112 ||| rotate 70254592 68157440 g113 ||| rotate 70254592 31457280 g114 ||| rotate 70254592 65011712 g115 ||| rotate 70254592 28311552 g116 ||| rotate 70254592 61865984 g117 ||| rotate 70254592 25165824 g118 ||| rotate 70254592 58720256 g119) from by
  dsimp [id,save,rotate,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z10_120 : Nat := (show Entry (rotate 70254592 22020096 g120 ||| rotate 70254592 55574528 g121 ||| rotate 70254592 18874368 g122 ||| rotate 70254592 52428800 g123 ||| rotate 70254592 15728640 g124 ||| rotate 70254592 49283072 g125 ||| rotate 70254592 12582912 g126 ||| rotate 70254592 46137344 g127) from by
  dsimp [id,save,rotate,g120,g121,g122,g123,g124,g125,g126,g127]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def d10 : Nat := (show Entry (z10_0 ||| z10_10 ||| z10_20 ||| z10_30 ||| z10_40 ||| z10_50 ||| z10_60 ||| z10_70 ||| z10_80 ||| z10_90 ||| z10_100 ||| z10_110 ||| z10_120) from by
  dsimp [id,save,z10_0,z10_10,z10_20,z10_30,z10_40,z10_50,z10_60,z10_70,z10_80,z10_90,z10_100,z10_110,z10_120]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z11_0 : Nat := (show Entry (rotate 74448896 0 g0 ||| rotate 74448896 33554432 g1 ||| rotate 74448896 67108864 g2 ||| rotate 74448896 26214400 g3 ||| rotate 74448896 59768832 g4 ||| rotate 74448896 18874368 g5 ||| rotate 74448896 52428800 g6 ||| rotate 74448896 11534336 g7 ||| rotate 74448896 45088768 g8 ||| rotate 74448896 4194304 g9) from by
  dsimp [id,save,rotate,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z11_10 : Nat := (show Entry (rotate 74448896 37748736 g10 ||| rotate 74448896 71303168 g11 ||| rotate 74448896 30408704 g12 ||| rotate 74448896 63963136 g13 ||| rotate 74448896 23068672 g14 ||| rotate 74448896 56623104 g15 ||| rotate 74448896 15728640 g16 ||| rotate 74448896 49283072 g17 ||| rotate 74448896 8388608 g18 ||| rotate 74448896 41943040 g19) from by
  dsimp [id,save,rotate,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z11_20 : Nat := (show Entry (rotate 74448896 1048576 g20 ||| rotate 74448896 34603008 g21 ||| rotate 74448896 68157440 g22 ||| rotate 74448896 27262976 g23 ||| rotate 74448896 60817408 g24 ||| rotate 74448896 19922944 g25 ||| rotate 74448896 53477376 g26 ||| rotate 74448896 12582912 g27 ||| rotate 74448896 46137344 g28 ||| rotate 74448896 5242880 g29) from by
  dsimp [id,save,rotate,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z11_30 : Nat := (show Entry (rotate 74448896 38797312 g30 ||| rotate 74448896 72351744 g31 ||| rotate 74448896 31457280 g32 ||| rotate 74448896 65011712 g33 ||| rotate 74448896 24117248 g34 ||| rotate 74448896 57671680 g35 ||| rotate 74448896 16777216 g36 ||| rotate 74448896 50331648 g37 ||| rotate 74448896 9437184 g38 ||| rotate 74448896 42991616 g39) from by
  dsimp [id,save,rotate,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z11_40 : Nat := (show Entry (rotate 74448896 2097152 g40 ||| rotate 74448896 35651584 g41 ||| rotate 74448896 69206016 g42 ||| rotate 74448896 28311552 g43 ||| rotate 74448896 61865984 g44 ||| rotate 74448896 20971520 g45 ||| rotate 74448896 54525952 g46 ||| rotate 74448896 13631488 g47 ||| rotate 74448896 47185920 g48 ||| rotate 74448896 6291456 g49) from by
  dsimp [id,save,rotate,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z11_50 : Nat := (show Entry (rotate 74448896 39845888 g50 ||| rotate 74448896 73400320 g51 ||| rotate 74448896 32505856 g52 ||| rotate 74448896 66060288 g53 ||| rotate 74448896 25165824 g54 ||| rotate 74448896 58720256 g55 ||| rotate 74448896 17825792 g56 ||| rotate 74448896 51380224 g57 ||| rotate 74448896 10485760 g58 ||| rotate 74448896 44040192 g59) from by
  dsimp [id,save,rotate,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z11_60 : Nat := (show Entry (rotate 74448896 3145728 g60 ||| rotate 74448896 36700160 g61 ||| rotate 74448896 70254592 g62 ||| rotate 74448896 29360128 g63 ||| rotate 74448896 62914560 g64 ||| rotate 74448896 22020096 g65 ||| rotate 74448896 55574528 g66 ||| rotate 74448896 14680064 g67 ||| rotate 74448896 48234496 g68 ||| rotate 74448896 7340032 g69) from by
  dsimp [id,save,rotate,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z11_70 : Nat := (show Entry (rotate 74448896 40894464 g70 ||| rotate 74448896 0 g71 ||| rotate 74448896 33554432 g72 ||| rotate 74448896 67108864 g73 ||| rotate 74448896 26214400 g74 ||| rotate 74448896 59768832 g75 ||| rotate 74448896 18874368 g76 ||| rotate 74448896 52428800 g77 ||| rotate 74448896 11534336 g78 ||| rotate 74448896 45088768 g79) from by
  dsimp [id,save,rotate,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z11_80 : Nat := (show Entry (rotate 74448896 4194304 g80 ||| rotate 74448896 37748736 g81 ||| rotate 74448896 71303168 g82 ||| rotate 74448896 30408704 g83 ||| rotate 74448896 63963136 g84 ||| rotate 74448896 23068672 g85 ||| rotate 74448896 56623104 g86 ||| rotate 74448896 15728640 g87 ||| rotate 74448896 49283072 g88 ||| rotate 74448896 8388608 g89) from by
  dsimp [id,save,rotate,g80,g81,g82,g83,g84,g85,g86,g87,g88,g89]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z11_90 : Nat := (show Entry (rotate 74448896 41943040 g90 ||| rotate 74448896 1048576 g91 ||| rotate 74448896 34603008 g92 ||| rotate 74448896 68157440 g93 ||| rotate 74448896 27262976 g94 ||| rotate 74448896 60817408 g95 ||| rotate 74448896 19922944 g96 ||| rotate 74448896 53477376 g97 ||| rotate 74448896 12582912 g98 ||| rotate 74448896 46137344 g99) from by
  dsimp [id,save,rotate,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z11_100 : Nat := (show Entry (rotate 74448896 5242880 g100 ||| rotate 74448896 38797312 g101 ||| rotate 74448896 72351744 g102 ||| rotate 74448896 31457280 g103 ||| rotate 74448896 65011712 g104 ||| rotate 74448896 24117248 g105 ||| rotate 74448896 57671680 g106 ||| rotate 74448896 16777216 g107 ||| rotate 74448896 50331648 g108 ||| rotate 74448896 9437184 g109) from by
  dsimp [id,save,rotate,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z11_110 : Nat := (show Entry (rotate 74448896 42991616 g110 ||| rotate 74448896 2097152 g111 ||| rotate 74448896 35651584 g112 ||| rotate 74448896 69206016 g113 ||| rotate 74448896 28311552 g114 ||| rotate 74448896 61865984 g115 ||| rotate 74448896 20971520 g116 ||| rotate 74448896 54525952 g117 ||| rotate 74448896 13631488 g118 ||| rotate 74448896 47185920 g119) from by
  dsimp [id,save,rotate,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z11_120 : Nat := (show Entry (rotate 74448896 6291456 g120 ||| rotate 74448896 39845888 g121 ||| rotate 74448896 73400320 g122 ||| rotate 74448896 32505856 g123 ||| rotate 74448896 66060288 g124 ||| rotate 74448896 25165824 g125 ||| rotate 74448896 58720256 g126 ||| rotate 74448896 17825792 g127) from by
  dsimp [id,save,rotate,g120,g121,g122,g123,g124,g125,g126,g127]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def d11 : Nat := (show Entry (z11_0 ||| z11_10 ||| z11_20 ||| z11_30 ||| z11_40 ||| z11_50 ||| z11_60 ||| z11_70 ||| z11_80 ||| z11_90 ||| z11_100 ||| z11_110 ||| z11_120) from by
  dsimp [id,save,z11_0,z11_10,z11_20,z11_30,z11_40,z11_50,z11_60,z11_70,z11_80,z11_90,z11_100,z11_110,z11_120]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z12_0 : Nat := (show Entry (rotate 76546048 0 g0 ||| rotate 76546048 33554432 g1 ||| rotate 76546048 67108864 g2 ||| rotate 76546048 24117248 g3 ||| rotate 76546048 57671680 g4 ||| rotate 76546048 14680064 g5 ||| rotate 76546048 48234496 g6 ||| rotate 76546048 5242880 g7 ||| rotate 76546048 38797312 g8 ||| rotate 76546048 72351744 g9) from by
  dsimp [id,save,rotate,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z12_10 : Nat := (show Entry (rotate 76546048 29360128 g10 ||| rotate 76546048 62914560 g11 ||| rotate 76546048 19922944 g12 ||| rotate 76546048 53477376 g13 ||| rotate 76546048 10485760 g14 ||| rotate 76546048 44040192 g15 ||| rotate 76546048 1048576 g16 ||| rotate 76546048 34603008 g17 ||| rotate 76546048 68157440 g18 ||| rotate 76546048 25165824 g19) from by
  dsimp [id,save,rotate,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z12_20 : Nat := (show Entry (rotate 76546048 58720256 g20 ||| rotate 76546048 15728640 g21 ||| rotate 76546048 49283072 g22 ||| rotate 76546048 6291456 g23 ||| rotate 76546048 39845888 g24 ||| rotate 76546048 73400320 g25 ||| rotate 76546048 30408704 g26 ||| rotate 76546048 63963136 g27 ||| rotate 76546048 20971520 g28 ||| rotate 76546048 54525952 g29) from by
  dsimp [id,save,rotate,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z12_30 : Nat := (show Entry (rotate 76546048 11534336 g30 ||| rotate 76546048 45088768 g31 ||| rotate 76546048 2097152 g32 ||| rotate 76546048 35651584 g33 ||| rotate 76546048 69206016 g34 ||| rotate 76546048 26214400 g35 ||| rotate 76546048 59768832 g36 ||| rotate 76546048 16777216 g37 ||| rotate 76546048 50331648 g38 ||| rotate 76546048 7340032 g39) from by
  dsimp [id,save,rotate,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z12_40 : Nat := (show Entry (rotate 76546048 40894464 g40 ||| rotate 76546048 74448896 g41 ||| rotate 76546048 31457280 g42 ||| rotate 76546048 65011712 g43 ||| rotate 76546048 22020096 g44 ||| rotate 76546048 55574528 g45 ||| rotate 76546048 12582912 g46 ||| rotate 76546048 46137344 g47 ||| rotate 76546048 3145728 g48 ||| rotate 76546048 36700160 g49) from by
  dsimp [id,save,rotate,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z12_50 : Nat := (show Entry (rotate 76546048 70254592 g50 ||| rotate 76546048 27262976 g51 ||| rotate 76546048 60817408 g52 ||| rotate 76546048 17825792 g53 ||| rotate 76546048 51380224 g54 ||| rotate 76546048 8388608 g55 ||| rotate 76546048 41943040 g56 ||| rotate 76546048 75497472 g57 ||| rotate 76546048 32505856 g58 ||| rotate 76546048 66060288 g59) from by
  dsimp [id,save,rotate,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z12_60 : Nat := (show Entry (rotate 76546048 23068672 g60 ||| rotate 76546048 56623104 g61 ||| rotate 76546048 13631488 g62 ||| rotate 76546048 47185920 g63 ||| rotate 76546048 4194304 g64 ||| rotate 76546048 37748736 g65 ||| rotate 76546048 71303168 g66 ||| rotate 76546048 28311552 g67 ||| rotate 76546048 61865984 g68 ||| rotate 76546048 18874368 g69) from by
  dsimp [id,save,rotate,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z12_70 : Nat := (show Entry (rotate 76546048 52428800 g70 ||| rotate 76546048 9437184 g71 ||| rotate 76546048 42991616 g72 ||| rotate 76546048 0 g73 ||| rotate 76546048 33554432 g74 ||| rotate 76546048 67108864 g75 ||| rotate 76546048 24117248 g76 ||| rotate 76546048 57671680 g77 ||| rotate 76546048 14680064 g78 ||| rotate 76546048 48234496 g79) from by
  dsimp [id,save,rotate,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z12_80 : Nat := (show Entry (rotate 76546048 5242880 g80 ||| rotate 76546048 38797312 g81 ||| rotate 76546048 72351744 g82 ||| rotate 76546048 29360128 g83 ||| rotate 76546048 62914560 g84 ||| rotate 76546048 19922944 g85 ||| rotate 76546048 53477376 g86 ||| rotate 76546048 10485760 g87 ||| rotate 76546048 44040192 g88 ||| rotate 76546048 1048576 g89) from by
  dsimp [id,save,rotate,g80,g81,g82,g83,g84,g85,g86,g87,g88,g89]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z12_90 : Nat := (show Entry (rotate 76546048 34603008 g90 ||| rotate 76546048 68157440 g91 ||| rotate 76546048 25165824 g92 ||| rotate 76546048 58720256 g93 ||| rotate 76546048 15728640 g94 ||| rotate 76546048 49283072 g95 ||| rotate 76546048 6291456 g96 ||| rotate 76546048 39845888 g97 ||| rotate 76546048 73400320 g98 ||| rotate 76546048 30408704 g99) from by
  dsimp [id,save,rotate,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z12_100 : Nat := (show Entry (rotate 76546048 63963136 g100 ||| rotate 76546048 20971520 g101 ||| rotate 76546048 54525952 g102 ||| rotate 76546048 11534336 g103 ||| rotate 76546048 45088768 g104 ||| rotate 76546048 2097152 g105 ||| rotate 76546048 35651584 g106 ||| rotate 76546048 69206016 g107 ||| rotate 76546048 26214400 g108 ||| rotate 76546048 59768832 g109) from by
  dsimp [id,save,rotate,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z12_110 : Nat := (show Entry (rotate 76546048 16777216 g110 ||| rotate 76546048 50331648 g111 ||| rotate 76546048 7340032 g112 ||| rotate 76546048 40894464 g113 ||| rotate 76546048 74448896 g114 ||| rotate 76546048 31457280 g115 ||| rotate 76546048 65011712 g116 ||| rotate 76546048 22020096 g117 ||| rotate 76546048 55574528 g118 ||| rotate 76546048 12582912 g119) from by
  dsimp [id,save,rotate,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z12_120 : Nat := (show Entry (rotate 76546048 46137344 g120 ||| rotate 76546048 3145728 g121 ||| rotate 76546048 36700160 g122 ||| rotate 76546048 70254592 g123 ||| rotate 76546048 27262976 g124 ||| rotate 76546048 60817408 g125 ||| rotate 76546048 17825792 g126 ||| rotate 76546048 51380224 g127) from by
  dsimp [id,save,rotate,g120,g121,g122,g123,g124,g125,g126,g127]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def d12 : Nat := (show Entry (z12_0 ||| z12_10 ||| z12_20 ||| z12_30 ||| z12_40 ||| z12_50 ||| z12_60 ||| z12_70 ||| z12_80 ||| z12_90 ||| z12_100 ||| z12_110 ||| z12_120) from by
  dsimp [id,save,z12_0,z12_10,z12_20,z12_30,z12_40,z12_50,z12_60,z12_70,z12_80,z12_90,z12_100,z12_110,z12_120]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z13_0 : Nat := (show Entry (rotate 80740352 0 g0 ||| rotate 80740352 33554432 g1 ||| rotate 80740352 67108864 g2 ||| rotate 80740352 19922944 g3 ||| rotate 80740352 53477376 g4 ||| rotate 80740352 6291456 g5 ||| rotate 80740352 39845888 g6 ||| rotate 80740352 73400320 g7 ||| rotate 80740352 26214400 g8 ||| rotate 80740352 59768832 g9) from by
  dsimp [id,save,rotate,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z13_10 : Nat := (show Entry (rotate 80740352 12582912 g10 ||| rotate 80740352 46137344 g11 ||| rotate 80740352 79691776 g12 ||| rotate 80740352 32505856 g13 ||| rotate 80740352 66060288 g14 ||| rotate 80740352 18874368 g15 ||| rotate 80740352 52428800 g16 ||| rotate 80740352 5242880 g17 ||| rotate 80740352 38797312 g18 ||| rotate 80740352 72351744 g19) from by
  dsimp [id,save,rotate,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z13_20 : Nat := (show Entry (rotate 80740352 25165824 g20 ||| rotate 80740352 58720256 g21 ||| rotate 80740352 11534336 g22 ||| rotate 80740352 45088768 g23 ||| rotate 80740352 78643200 g24 ||| rotate 80740352 31457280 g25 ||| rotate 80740352 65011712 g26 ||| rotate 80740352 17825792 g27 ||| rotate 80740352 51380224 g28 ||| rotate 80740352 4194304 g29) from by
  dsimp [id,save,rotate,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z13_30 : Nat := (show Entry (rotate 80740352 37748736 g30 ||| rotate 80740352 71303168 g31 ||| rotate 80740352 24117248 g32 ||| rotate 80740352 57671680 g33 ||| rotate 80740352 10485760 g34 ||| rotate 80740352 44040192 g35 ||| rotate 80740352 77594624 g36 ||| rotate 80740352 30408704 g37 ||| rotate 80740352 63963136 g38 ||| rotate 80740352 16777216 g39) from by
  dsimp [id,save,rotate,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z13_40 : Nat := (show Entry (rotate 80740352 50331648 g40 ||| rotate 80740352 3145728 g41 ||| rotate 80740352 36700160 g42 ||| rotate 80740352 70254592 g43 ||| rotate 80740352 23068672 g44 ||| rotate 80740352 56623104 g45 ||| rotate 80740352 9437184 g46 ||| rotate 80740352 42991616 g47 ||| rotate 80740352 76546048 g48 ||| rotate 80740352 29360128 g49) from by
  dsimp [id,save,rotate,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z13_50 : Nat := (show Entry (rotate 80740352 62914560 g50 ||| rotate 80740352 15728640 g51 ||| rotate 80740352 49283072 g52 ||| rotate 80740352 2097152 g53 ||| rotate 80740352 35651584 g54 ||| rotate 80740352 69206016 g55 ||| rotate 80740352 22020096 g56 ||| rotate 80740352 55574528 g57 ||| rotate 80740352 8388608 g58 ||| rotate 80740352 41943040 g59) from by
  dsimp [id,save,rotate,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z13_60 : Nat := (show Entry (rotate 80740352 75497472 g60 ||| rotate 80740352 28311552 g61 ||| rotate 80740352 61865984 g62 ||| rotate 80740352 14680064 g63 ||| rotate 80740352 48234496 g64 ||| rotate 80740352 1048576 g65 ||| rotate 80740352 34603008 g66 ||| rotate 80740352 68157440 g67 ||| rotate 80740352 20971520 g68 ||| rotate 80740352 54525952 g69) from by
  dsimp [id,save,rotate,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z13_70 : Nat := (show Entry (rotate 80740352 7340032 g70 ||| rotate 80740352 40894464 g71 ||| rotate 80740352 74448896 g72 ||| rotate 80740352 27262976 g73 ||| rotate 80740352 60817408 g74 ||| rotate 80740352 13631488 g75 ||| rotate 80740352 47185920 g76 ||| rotate 80740352 0 g77 ||| rotate 80740352 33554432 g78 ||| rotate 80740352 67108864 g79) from by
  dsimp [id,save,rotate,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z13_80 : Nat := (show Entry (rotate 80740352 19922944 g80 ||| rotate 80740352 53477376 g81 ||| rotate 80740352 6291456 g82 ||| rotate 80740352 39845888 g83 ||| rotate 80740352 73400320 g84 ||| rotate 80740352 26214400 g85 ||| rotate 80740352 59768832 g86 ||| rotate 80740352 12582912 g87 ||| rotate 80740352 46137344 g88 ||| rotate 80740352 79691776 g89) from by
  dsimp [id,save,rotate,g80,g81,g82,g83,g84,g85,g86,g87,g88,g89]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z13_90 : Nat := (show Entry (rotate 80740352 32505856 g90 ||| rotate 80740352 66060288 g91 ||| rotate 80740352 18874368 g92 ||| rotate 80740352 52428800 g93 ||| rotate 80740352 5242880 g94 ||| rotate 80740352 38797312 g95 ||| rotate 80740352 72351744 g96 ||| rotate 80740352 25165824 g97 ||| rotate 80740352 58720256 g98 ||| rotate 80740352 11534336 g99) from by
  dsimp [id,save,rotate,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z13_100 : Nat := (show Entry (rotate 80740352 45088768 g100 ||| rotate 80740352 78643200 g101 ||| rotate 80740352 31457280 g102 ||| rotate 80740352 65011712 g103 ||| rotate 80740352 17825792 g104 ||| rotate 80740352 51380224 g105 ||| rotate 80740352 4194304 g106 ||| rotate 80740352 37748736 g107 ||| rotate 80740352 71303168 g108 ||| rotate 80740352 24117248 g109) from by
  dsimp [id,save,rotate,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z13_110 : Nat := (show Entry (rotate 80740352 57671680 g110 ||| rotate 80740352 10485760 g111 ||| rotate 80740352 44040192 g112 ||| rotate 80740352 77594624 g113 ||| rotate 80740352 30408704 g114 ||| rotate 80740352 63963136 g115 ||| rotate 80740352 16777216 g116 ||| rotate 80740352 50331648 g117 ||| rotate 80740352 3145728 g118 ||| rotate 80740352 36700160 g119) from by
  dsimp [id,save,rotate,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z13_120 : Nat := (show Entry (rotate 80740352 70254592 g120 ||| rotate 80740352 23068672 g121 ||| rotate 80740352 56623104 g122 ||| rotate 80740352 9437184 g123 ||| rotate 80740352 42991616 g124 ||| rotate 80740352 76546048 g125 ||| rotate 80740352 29360128 g126 ||| rotate 80740352 62914560 g127) from by
  dsimp [id,save,rotate,g120,g121,g122,g123,g124,g125,g126,g127]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def d13 : Nat := (show Entry (z13_0 ||| z13_10 ||| z13_20 ||| z13_30 ||| z13_40 ||| z13_50 ||| z13_60 ||| z13_70 ||| z13_80 ||| z13_90 ||| z13_100 ||| z13_110 ||| z13_120) from by
  dsimp [id,save,z13_0,z13_10,z13_20,z13_30,z13_40,z13_50,z13_60,z13_70,z13_80,z13_90,z13_100,z13_110,z13_120]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z14_0 : Nat := (show Entry (rotate 84934656 0 g0 ||| rotate 84934656 33554432 g1 ||| rotate 84934656 67108864 g2 ||| rotate 84934656 15728640 g3 ||| rotate 84934656 49283072 g4 ||| rotate 84934656 82837504 g5 ||| rotate 84934656 31457280 g6 ||| rotate 84934656 65011712 g7 ||| rotate 84934656 13631488 g8 ||| rotate 84934656 47185920 g9) from by
  dsimp [id,save,rotate,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z14_10 : Nat := (show Entry (rotate 84934656 80740352 g10 ||| rotate 84934656 29360128 g11 ||| rotate 84934656 62914560 g12 ||| rotate 84934656 11534336 g13 ||| rotate 84934656 45088768 g14 ||| rotate 84934656 78643200 g15 ||| rotate 84934656 27262976 g16 ||| rotate 84934656 60817408 g17 ||| rotate 84934656 9437184 g18 ||| rotate 84934656 42991616 g19) from by
  dsimp [id,save,rotate,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z14_20 : Nat := (show Entry (rotate 84934656 76546048 g20 ||| rotate 84934656 25165824 g21 ||| rotate 84934656 58720256 g22 ||| rotate 84934656 7340032 g23 ||| rotate 84934656 40894464 g24 ||| rotate 84934656 74448896 g25 ||| rotate 84934656 23068672 g26 ||| rotate 84934656 56623104 g27 ||| rotate 84934656 5242880 g28 ||| rotate 84934656 38797312 g29) from by
  dsimp [id,save,rotate,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z14_30 : Nat := (show Entry (rotate 84934656 72351744 g30 ||| rotate 84934656 20971520 g31 ||| rotate 84934656 54525952 g32 ||| rotate 84934656 3145728 g33 ||| rotate 84934656 36700160 g34 ||| rotate 84934656 70254592 g35 ||| rotate 84934656 18874368 g36 ||| rotate 84934656 52428800 g37 ||| rotate 84934656 1048576 g38 ||| rotate 84934656 34603008 g39) from by
  dsimp [id,save,rotate,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z14_40 : Nat := (show Entry (rotate 84934656 68157440 g40 ||| rotate 84934656 16777216 g41 ||| rotate 84934656 50331648 g42 ||| rotate 84934656 83886080 g43 ||| rotate 84934656 32505856 g44 ||| rotate 84934656 66060288 g45 ||| rotate 84934656 14680064 g46 ||| rotate 84934656 48234496 g47 ||| rotate 84934656 81788928 g48 ||| rotate 84934656 30408704 g49) from by
  dsimp [id,save,rotate,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z14_50 : Nat := (show Entry (rotate 84934656 63963136 g50 ||| rotate 84934656 12582912 g51 ||| rotate 84934656 46137344 g52 ||| rotate 84934656 79691776 g53 ||| rotate 84934656 28311552 g54 ||| rotate 84934656 61865984 g55 ||| rotate 84934656 10485760 g56 ||| rotate 84934656 44040192 g57 ||| rotate 84934656 77594624 g58 ||| rotate 84934656 26214400 g59) from by
  dsimp [id,save,rotate,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z14_60 : Nat := (show Entry (rotate 84934656 59768832 g60 ||| rotate 84934656 8388608 g61 ||| rotate 84934656 41943040 g62 ||| rotate 84934656 75497472 g63 ||| rotate 84934656 24117248 g64 ||| rotate 84934656 57671680 g65 ||| rotate 84934656 6291456 g66 ||| rotate 84934656 39845888 g67 ||| rotate 84934656 73400320 g68 ||| rotate 84934656 22020096 g69) from by
  dsimp [id,save,rotate,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z14_70 : Nat := (show Entry (rotate 84934656 55574528 g70 ||| rotate 84934656 4194304 g71 ||| rotate 84934656 37748736 g72 ||| rotate 84934656 71303168 g73 ||| rotate 84934656 19922944 g74 ||| rotate 84934656 53477376 g75 ||| rotate 84934656 2097152 g76 ||| rotate 84934656 35651584 g77 ||| rotate 84934656 69206016 g78 ||| rotate 84934656 17825792 g79) from by
  dsimp [id,save,rotate,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z14_80 : Nat := (show Entry (rotate 84934656 51380224 g80 ||| rotate 84934656 0 g81 ||| rotate 84934656 33554432 g82 ||| rotate 84934656 67108864 g83 ||| rotate 84934656 15728640 g84 ||| rotate 84934656 49283072 g85 ||| rotate 84934656 82837504 g86 ||| rotate 84934656 31457280 g87 ||| rotate 84934656 65011712 g88 ||| rotate 84934656 13631488 g89) from by
  dsimp [id,save,rotate,g80,g81,g82,g83,g84,g85,g86,g87,g88,g89]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z14_90 : Nat := (show Entry (rotate 84934656 47185920 g90 ||| rotate 84934656 80740352 g91 ||| rotate 84934656 29360128 g92 ||| rotate 84934656 62914560 g93 ||| rotate 84934656 11534336 g94 ||| rotate 84934656 45088768 g95 ||| rotate 84934656 78643200 g96 ||| rotate 84934656 27262976 g97 ||| rotate 84934656 60817408 g98 ||| rotate 84934656 9437184 g99) from by
  dsimp [id,save,rotate,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z14_100 : Nat := (show Entry (rotate 84934656 42991616 g100 ||| rotate 84934656 76546048 g101 ||| rotate 84934656 25165824 g102 ||| rotate 84934656 58720256 g103 ||| rotate 84934656 7340032 g104 ||| rotate 84934656 40894464 g105 ||| rotate 84934656 74448896 g106 ||| rotate 84934656 23068672 g107 ||| rotate 84934656 56623104 g108 ||| rotate 84934656 5242880 g109) from by
  dsimp [id,save,rotate,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z14_110 : Nat := (show Entry (rotate 84934656 38797312 g110 ||| rotate 84934656 72351744 g111 ||| rotate 84934656 20971520 g112 ||| rotate 84934656 54525952 g113 ||| rotate 84934656 3145728 g114 ||| rotate 84934656 36700160 g115 ||| rotate 84934656 70254592 g116 ||| rotate 84934656 18874368 g117 ||| rotate 84934656 52428800 g118 ||| rotate 84934656 1048576 g119) from by
  dsimp [id,save,rotate,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z14_120 : Nat := (show Entry (rotate 84934656 34603008 g120 ||| rotate 84934656 68157440 g121 ||| rotate 84934656 16777216 g122 ||| rotate 84934656 50331648 g123 ||| rotate 84934656 83886080 g124 ||| rotate 84934656 32505856 g125 ||| rotate 84934656 66060288 g126 ||| rotate 84934656 14680064 g127) from by
  dsimp [id,save,rotate,g120,g121,g122,g123,g124,g125,g126,g127]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def d14 : Nat := (show Entry (z14_0 ||| z14_10 ||| z14_20 ||| z14_30 ||| z14_40 ||| z14_50 ||| z14_60 ||| z14_70 ||| z14_80 ||| z14_90 ||| z14_100 ||| z14_110 ||| z14_120) from by
  dsimp [id,save,z14_0,z14_10,z14_20,z14_30,z14_40,z14_50,z14_60,z14_70,z14_80,z14_90,z14_100,z14_110,z14_120]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z15_0 : Nat := (show Entry (rotate 87031808 0 g0 ||| rotate 87031808 33554432 g1 ||| rotate 87031808 67108864 g2 ||| rotate 87031808 13631488 g3 ||| rotate 87031808 47185920 g4 ||| rotate 87031808 80740352 g5 ||| rotate 87031808 27262976 g6 ||| rotate 87031808 60817408 g7 ||| rotate 87031808 7340032 g8 ||| rotate 87031808 40894464 g9) from by
  dsimp [id,save,rotate,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z15_10 : Nat := (show Entry (rotate 87031808 74448896 g10 ||| rotate 87031808 20971520 g11 ||| rotate 87031808 54525952 g12 ||| rotate 87031808 1048576 g13 ||| rotate 87031808 34603008 g14 ||| rotate 87031808 68157440 g15 ||| rotate 87031808 14680064 g16 ||| rotate 87031808 48234496 g17 ||| rotate 87031808 81788928 g18 ||| rotate 87031808 28311552 g19) from by
  dsimp [id,save,rotate,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z15_20 : Nat := (show Entry (rotate 87031808 61865984 g20 ||| rotate 87031808 8388608 g21 ||| rotate 87031808 41943040 g22 ||| rotate 87031808 75497472 g23 ||| rotate 87031808 22020096 g24 ||| rotate 87031808 55574528 g25 ||| rotate 87031808 2097152 g26 ||| rotate 87031808 35651584 g27 ||| rotate 87031808 69206016 g28 ||| rotate 87031808 15728640 g29) from by
  dsimp [id,save,rotate,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z15_30 : Nat := (show Entry (rotate 87031808 49283072 g30 ||| rotate 87031808 82837504 g31 ||| rotate 87031808 29360128 g32 ||| rotate 87031808 62914560 g33 ||| rotate 87031808 9437184 g34 ||| rotate 87031808 42991616 g35 ||| rotate 87031808 76546048 g36 ||| rotate 87031808 23068672 g37 ||| rotate 87031808 56623104 g38 ||| rotate 87031808 3145728 g39) from by
  dsimp [id,save,rotate,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z15_40 : Nat := (show Entry (rotate 87031808 36700160 g40 ||| rotate 87031808 70254592 g41 ||| rotate 87031808 16777216 g42 ||| rotate 87031808 50331648 g43 ||| rotate 87031808 83886080 g44 ||| rotate 87031808 30408704 g45 ||| rotate 87031808 63963136 g46 ||| rotate 87031808 10485760 g47 ||| rotate 87031808 44040192 g48 ||| rotate 87031808 77594624 g49) from by
  dsimp [id,save,rotate,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z15_50 : Nat := (show Entry (rotate 87031808 24117248 g50 ||| rotate 87031808 57671680 g51 ||| rotate 87031808 4194304 g52 ||| rotate 87031808 37748736 g53 ||| rotate 87031808 71303168 g54 ||| rotate 87031808 17825792 g55 ||| rotate 87031808 51380224 g56 ||| rotate 87031808 84934656 g57 ||| rotate 87031808 31457280 g58 ||| rotate 87031808 65011712 g59) from by
  dsimp [id,save,rotate,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z15_60 : Nat := (show Entry (rotate 87031808 11534336 g60 ||| rotate 87031808 45088768 g61 ||| rotate 87031808 78643200 g62 ||| rotate 87031808 25165824 g63 ||| rotate 87031808 58720256 g64 ||| rotate 87031808 5242880 g65 ||| rotate 87031808 38797312 g66 ||| rotate 87031808 72351744 g67 ||| rotate 87031808 18874368 g68 ||| rotate 87031808 52428800 g69) from by
  dsimp [id,save,rotate,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z15_70 : Nat := (show Entry (rotate 87031808 85983232 g70 ||| rotate 87031808 32505856 g71 ||| rotate 87031808 66060288 g72 ||| rotate 87031808 12582912 g73 ||| rotate 87031808 46137344 g74 ||| rotate 87031808 79691776 g75 ||| rotate 87031808 26214400 g76 ||| rotate 87031808 59768832 g77 ||| rotate 87031808 6291456 g78 ||| rotate 87031808 39845888 g79) from by
  dsimp [id,save,rotate,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z15_80 : Nat := (show Entry (rotate 87031808 73400320 g80 ||| rotate 87031808 19922944 g81 ||| rotate 87031808 53477376 g82 ||| rotate 87031808 0 g83 ||| rotate 87031808 33554432 g84 ||| rotate 87031808 67108864 g85 ||| rotate 87031808 13631488 g86 ||| rotate 87031808 47185920 g87 ||| rotate 87031808 80740352 g88 ||| rotate 87031808 27262976 g89) from by
  dsimp [id,save,rotate,g80,g81,g82,g83,g84,g85,g86,g87,g88,g89]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z15_90 : Nat := (show Entry (rotate 87031808 60817408 g90 ||| rotate 87031808 7340032 g91 ||| rotate 87031808 40894464 g92 ||| rotate 87031808 74448896 g93 ||| rotate 87031808 20971520 g94 ||| rotate 87031808 54525952 g95 ||| rotate 87031808 1048576 g96 ||| rotate 87031808 34603008 g97 ||| rotate 87031808 68157440 g98 ||| rotate 87031808 14680064 g99) from by
  dsimp [id,save,rotate,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z15_100 : Nat := (show Entry (rotate 87031808 48234496 g100 ||| rotate 87031808 81788928 g101 ||| rotate 87031808 28311552 g102 ||| rotate 87031808 61865984 g103 ||| rotate 87031808 8388608 g104 ||| rotate 87031808 41943040 g105 ||| rotate 87031808 75497472 g106 ||| rotate 87031808 22020096 g107 ||| rotate 87031808 55574528 g108 ||| rotate 87031808 2097152 g109) from by
  dsimp [id,save,rotate,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z15_110 : Nat := (show Entry (rotate 87031808 35651584 g110 ||| rotate 87031808 69206016 g111 ||| rotate 87031808 15728640 g112 ||| rotate 87031808 49283072 g113 ||| rotate 87031808 82837504 g114 ||| rotate 87031808 29360128 g115 ||| rotate 87031808 62914560 g116 ||| rotate 87031808 9437184 g117 ||| rotate 87031808 42991616 g118 ||| rotate 87031808 76546048 g119) from by
  dsimp [id,save,rotate,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z15_120 : Nat := (show Entry (rotate 87031808 23068672 g120 ||| rotate 87031808 56623104 g121 ||| rotate 87031808 3145728 g122 ||| rotate 87031808 36700160 g123 ||| rotate 87031808 70254592 g124 ||| rotate 87031808 16777216 g125 ||| rotate 87031808 50331648 g126 ||| rotate 87031808 83886080 g127) from by
  dsimp [id,save,rotate,g120,g121,g122,g123,g124,g125,g126,g127]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def d15 : Nat := (show Entry (z15_0 ||| z15_10 ||| z15_20 ||| z15_30 ||| z15_40 ||| z15_50 ||| z15_60 ||| z15_70 ||| z15_80 ||| z15_90 ||| z15_100 ||| z15_110 ||| z15_120) from by
  dsimp [id,save,z15_0,z15_10,z15_20,z15_30,z15_40,z15_50,z15_60,z15_70,z15_80,z15_90,z15_100,z15_110,z15_120]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z16_0 : Nat := (show Entry (rotate 89128960 0 g0 ||| rotate 89128960 33554432 g1 ||| rotate 89128960 67108864 g2 ||| rotate 89128960 11534336 g3 ||| rotate 89128960 45088768 g4 ||| rotate 89128960 78643200 g5 ||| rotate 89128960 23068672 g6 ||| rotate 89128960 56623104 g7 ||| rotate 89128960 1048576 g8 ||| rotate 89128960 34603008 g9) from by
  dsimp [id,save,rotate,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z16_10 : Nat := (show Entry (rotate 89128960 68157440 g10 ||| rotate 89128960 12582912 g11 ||| rotate 89128960 46137344 g12 ||| rotate 89128960 79691776 g13 ||| rotate 89128960 24117248 g14 ||| rotate 89128960 57671680 g15 ||| rotate 89128960 2097152 g16 ||| rotate 89128960 35651584 g17 ||| rotate 89128960 69206016 g18 ||| rotate 89128960 13631488 g19) from by
  dsimp [id,save,rotate,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z16_20 : Nat := (show Entry (rotate 89128960 47185920 g20 ||| rotate 89128960 80740352 g21 ||| rotate 89128960 25165824 g22 ||| rotate 89128960 58720256 g23 ||| rotate 89128960 3145728 g24 ||| rotate 89128960 36700160 g25 ||| rotate 89128960 70254592 g26 ||| rotate 89128960 14680064 g27 ||| rotate 89128960 48234496 g28 ||| rotate 89128960 81788928 g29) from by
  dsimp [id,save,rotate,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z16_30 : Nat := (show Entry (rotate 89128960 26214400 g30 ||| rotate 89128960 59768832 g31 ||| rotate 89128960 4194304 g32 ||| rotate 89128960 37748736 g33 ||| rotate 89128960 71303168 g34 ||| rotate 89128960 15728640 g35 ||| rotate 89128960 49283072 g36 ||| rotate 89128960 82837504 g37 ||| rotate 89128960 27262976 g38 ||| rotate 89128960 60817408 g39) from by
  dsimp [id,save,rotate,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z16_40 : Nat := (show Entry (rotate 89128960 5242880 g40 ||| rotate 89128960 38797312 g41 ||| rotate 89128960 72351744 g42 ||| rotate 89128960 16777216 g43 ||| rotate 89128960 50331648 g44 ||| rotate 89128960 83886080 g45 ||| rotate 89128960 28311552 g46 ||| rotate 89128960 61865984 g47 ||| rotate 89128960 6291456 g48 ||| rotate 89128960 39845888 g49) from by
  dsimp [id,save,rotate,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z16_50 : Nat := (show Entry (rotate 89128960 73400320 g50 ||| rotate 89128960 17825792 g51 ||| rotate 89128960 51380224 g52 ||| rotate 89128960 84934656 g53 ||| rotate 89128960 29360128 g54 ||| rotate 89128960 62914560 g55 ||| rotate 89128960 7340032 g56 ||| rotate 89128960 40894464 g57 ||| rotate 89128960 74448896 g58 ||| rotate 89128960 18874368 g59) from by
  dsimp [id,save,rotate,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z16_60 : Nat := (show Entry (rotate 89128960 52428800 g60 ||| rotate 89128960 85983232 g61 ||| rotate 89128960 30408704 g62 ||| rotate 89128960 63963136 g63 ||| rotate 89128960 8388608 g64 ||| rotate 89128960 41943040 g65 ||| rotate 89128960 75497472 g66 ||| rotate 89128960 19922944 g67 ||| rotate 89128960 53477376 g68 ||| rotate 89128960 87031808 g69) from by
  dsimp [id,save,rotate,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z16_70 : Nat := (show Entry (rotate 89128960 31457280 g70 ||| rotate 89128960 65011712 g71 ||| rotate 89128960 9437184 g72 ||| rotate 89128960 42991616 g73 ||| rotate 89128960 76546048 g74 ||| rotate 89128960 20971520 g75 ||| rotate 89128960 54525952 g76 ||| rotate 89128960 88080384 g77 ||| rotate 89128960 32505856 g78 ||| rotate 89128960 66060288 g79) from by
  dsimp [id,save,rotate,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z16_80 : Nat := (show Entry (rotate 89128960 10485760 g80 ||| rotate 89128960 44040192 g81 ||| rotate 89128960 77594624 g82 ||| rotate 89128960 22020096 g83 ||| rotate 89128960 55574528 g84 ||| rotate 89128960 0 g85 ||| rotate 89128960 33554432 g86 ||| rotate 89128960 67108864 g87 ||| rotate 89128960 11534336 g88 ||| rotate 89128960 45088768 g89) from by
  dsimp [id,save,rotate,g80,g81,g82,g83,g84,g85,g86,g87,g88,g89]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z16_90 : Nat := (show Entry (rotate 89128960 78643200 g90 ||| rotate 89128960 23068672 g91 ||| rotate 89128960 56623104 g92 ||| rotate 89128960 1048576 g93 ||| rotate 89128960 34603008 g94 ||| rotate 89128960 68157440 g95 ||| rotate 89128960 12582912 g96 ||| rotate 89128960 46137344 g97 ||| rotate 89128960 79691776 g98 ||| rotate 89128960 24117248 g99) from by
  dsimp [id,save,rotate,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z16_100 : Nat := (show Entry (rotate 89128960 57671680 g100 ||| rotate 89128960 2097152 g101 ||| rotate 89128960 35651584 g102 ||| rotate 89128960 69206016 g103 ||| rotate 89128960 13631488 g104 ||| rotate 89128960 47185920 g105 ||| rotate 89128960 80740352 g106 ||| rotate 89128960 25165824 g107 ||| rotate 89128960 58720256 g108 ||| rotate 89128960 3145728 g109) from by
  dsimp [id,save,rotate,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z16_110 : Nat := (show Entry (rotate 89128960 36700160 g110 ||| rotate 89128960 70254592 g111 ||| rotate 89128960 14680064 g112 ||| rotate 89128960 48234496 g113 ||| rotate 89128960 81788928 g114 ||| rotate 89128960 26214400 g115 ||| rotate 89128960 59768832 g116 ||| rotate 89128960 4194304 g117 ||| rotate 89128960 37748736 g118 ||| rotate 89128960 71303168 g119) from by
  dsimp [id,save,rotate,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def z16_120 : Nat := (show Entry (rotate 89128960 15728640 g120 ||| rotate 89128960 49283072 g121 ||| rotate 89128960 82837504 g122 ||| rotate 89128960 27262976 g123 ||| rotate 89128960 60817408 g124 ||| rotate 89128960 5242880 g125 ||| rotate 89128960 38797312 g126 ||| rotate 89128960 72351744 g127) from by
  dsimp [id,save,rotate,g120,g121,g122,g123,g124,g125,g126,g127]
  exact save _).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
def d16 : Nat := (show Entry (z16_0 ||| z16_10 ||| z16_20 ||| z16_30 ||| z16_40 ||| z16_50 ||| z16_60 ||| z16_70 ||| z16_80 ||| z16_90 ||| z16_100 ||| z16_110 ||| z16_120) from by
  dsimp [id,save,z16_0,z16_10,z16_20,z16_30,z16_40,z16_50,z16_60,z16_70,z16_80,z16_90,z16_100,z16_110,z16_120]
  exact save _).val
def values : List Nat := [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16]
def periods : List Nat := [16777216, 24117248, 32505856, 33554432, 45088768, 59768832, 61865984, 63963136, 66060288, 67108864, 70254592, 74448896, 76546048, 80740352, 84934656, 87031808, 89128960]
def marked : List Nat := [g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18,g19,g20,g21,g22,g23,g24,g25,g26,g27,g28,g29,g30,g31,g32,g33,g34,g35,g36,g37,g38,g39,g40,g41,g42,g43,g44,g45,g46,g47,g48,g49,g50,g51,g52,g53,g54,g55,g56,g57,g58,g59,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79,g80,g81,g82,g83,g84,g85,g86,g87,g88,g89,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119,g120,g121,g122,g123,g124,g125,g126,g127]
def holes (j : Nat) := marked.getD j 0
def Missing (m : Nat) : Prop := (holes (m/33554432)).testBit (m%33554432) = true


def addBlock (p j : Nat) : Nat :=
  let v := holes j
  let s := (33554432*j)%p
  ((v <<< s) ||| (v >>> (p-s)) ||| (v >>> (2*p-s))) &&& ((1 <<< p)-1)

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


def accepts (ps ms : List Nat) (j : Nat) : Bool :=
  (List.range ps.length).all fun i =>
    let p := ps.getD i 0
    let z := addBlock p j
    decide (16777216 ≤ p) && (z &&& ms.getD i 0 == z)

def Rows (ps ms : List Nat) (j n : Nat) :=
  ∀ b : Nat, j ≤ b → b < j+n → accepts ps ms b = true

theorem nextRow {ps ms : List Nat} {j n : Nat}
    (first : accepts ps ms j = true) (next : Rows ps ms (j+1) n) :
    Rows ps ms j (n+1) := by
  intro b lo hi
  by_cases e : j=b
  · exact e ▸ first
  exact next b (by omega) (by omega)

theorem transport {ps ms : List Nat} (h : Rows ps ms 0 128)
    (m : Nat) (hm : m<4294967296) (missing : Missing m)
    (i : Nat) (hi : i<ps.length) : (ms.getD i 0).testBit (m%(ps.getD i 0)) = true := by
  have pass := h (m/33554432) (Nat.zero_le _) (by omega)
  unfold accepts at pass
  have ok := List.all_eq_true.mp pass i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  have hit := atResidue _ (m/33554432) (m%33554432) ok.1 (by omega) missing
  rw [Nat.div_add_mod] at hit
  have h' := congrArg (fun x : Nat => x.testBit (m%(ps.getD i 0))) ok.2
  rw [Nat.testBit_and,hit,Bool.true_and] at h'
  exact h'

#print axioms transport

set_option maxRecDepth 4096 in
set_option maxHeartbeats 25000000 in
theorem validated : Rows periods values 0 128 := by
  iterate 128
    refine nextRow ?_ ?_
    decide +kernel
  intro b lo hi
  omega

theorem result (m : Nat) (hm : m<4294967296) (h : Missing m)
    (i : Nat) (hi : i<periods.length) :
    (values.getD i 0).testBit (m%(periods.getD i 0)) = true :=
  transport validated m hm h i hi
#print axioms result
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
    Reach first m ∨ Missing m := by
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
    exact Or.inl reach
  · exact Or.inr extra


theorem secondColumn (i : Nat) (hi : i < periods.length)
    (m : Nat) (low : 4194304 ≤ m) (high : m < 4294967296) :
    Reach first m ∨ (values.getD i 0).testBit (m % periods.getD i 0) = true := by
  rcases column480 m low high with a|miss
  · exact Or.inl a
  · exact Or.inr (result m high miss i hi)

#print axioms secondColumn
end
end OMA.Dense480
