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
def rA : List Nat := [1]
theorem hA : Holds 33554432 128 [] rA := start _ _ (by decide)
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
def fB0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 256) ||| (a <<< 65536) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554176) ||| (b >>> 33488896) ||| (b >>> 16777216)
def wB0 : Nat := (show Entry (keep (fB0 1 0)) from by
  dsimp only [fB0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def rB : List Nat := [wB0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
abbrev GB := Segment 33554432 rA m8 rB
theorem tB128 : GB 128 0 := empty _ _ _ _ _
theorem tB127 : GB 127 1 := grow _ _ _ _ 127 0 (by decide +kernel) tB128
theorem tB126 : GB 126 2 := grow _ _ _ _ 126 1 (by decide +kernel) tB127
theorem tB125 : GB 125 3 := grow _ _ _ _ 125 2 (by decide +kernel) tB126
theorem tB124 : GB 124 4 := grow _ _ _ _ 124 3 (by decide +kernel) tB125
theorem tB123 : GB 123 5 := grow _ _ _ _ 123 4 (by decide +kernel) tB124
theorem tB122 : GB 122 6 := grow _ _ _ _ 122 5 (by decide +kernel) tB123
theorem tB121 : GB 121 7 := grow _ _ _ _ 121 6 (by decide +kernel) tB122
theorem tB120 : GB 120 8 := grow _ _ _ _ 120 7 (by decide +kernel) tB121
theorem tB119 : GB 119 9 := grow _ _ _ _ 119 8 (by decide +kernel) tB120
theorem tB118 : GB 118 10 := grow _ _ _ _ 118 9 (by decide +kernel) tB119
theorem tB117 : GB 117 11 := grow _ _ _ _ 117 10 (by decide +kernel) tB118
theorem tB116 : GB 116 12 := grow _ _ _ _ 116 11 (by decide +kernel) tB117
theorem tB115 : GB 115 13 := grow _ _ _ _ 115 12 (by decide +kernel) tB116
theorem tB114 : GB 114 14 := grow _ _ _ _ 114 13 (by decide +kernel) tB115
theorem tB113 : GB 113 15 := grow _ _ _ _ 113 14 (by decide +kernel) tB114
theorem tB112 : GB 112 16 := grow _ _ _ _ 112 15 (by decide +kernel) tB113
theorem tB111 : GB 111 17 := grow _ _ _ _ 111 16 (by decide +kernel) tB112
theorem tB110 : GB 110 18 := grow _ _ _ _ 110 17 (by decide +kernel) tB111
theorem tB109 : GB 109 19 := grow _ _ _ _ 109 18 (by decide +kernel) tB110
theorem tB108 : GB 108 20 := grow _ _ _ _ 108 19 (by decide +kernel) tB109
theorem tB107 : GB 107 21 := grow _ _ _ _ 107 20 (by decide +kernel) tB108
theorem tB106 : GB 106 22 := grow _ _ _ _ 106 21 (by decide +kernel) tB107
theorem tB105 : GB 105 23 := grow _ _ _ _ 105 22 (by decide +kernel) tB106
theorem tB104 : GB 104 24 := grow _ _ _ _ 104 23 (by decide +kernel) tB105
theorem tB103 : GB 103 25 := grow _ _ _ _ 103 24 (by decide +kernel) tB104
theorem tB102 : GB 102 26 := grow _ _ _ _ 102 25 (by decide +kernel) tB103
theorem tB101 : GB 101 27 := grow _ _ _ _ 101 26 (by decide +kernel) tB102
theorem tB100 : GB 100 28 := grow _ _ _ _ 100 27 (by decide +kernel) tB101
theorem tB99 : GB 99 29 := grow _ _ _ _ 99 28 (by decide +kernel) tB100
theorem tB98 : GB 98 30 := grow _ _ _ _ 98 29 (by decide +kernel) tB99
theorem tB97 : GB 97 31 := grow _ _ _ _ 97 30 (by decide +kernel) tB98
theorem tB96 : GB 96 32 := grow _ _ _ _ 96 31 (by decide +kernel) tB97
theorem tB95 : GB 95 33 := grow _ _ _ _ 95 32 (by decide +kernel) tB96
theorem tB94 : GB 94 34 := grow _ _ _ _ 94 33 (by decide +kernel) tB95
theorem tB93 : GB 93 35 := grow _ _ _ _ 93 34 (by decide +kernel) tB94
theorem tB92 : GB 92 36 := grow _ _ _ _ 92 35 (by decide +kernel) tB93
theorem tB91 : GB 91 37 := grow _ _ _ _ 91 36 (by decide +kernel) tB92
theorem tB90 : GB 90 38 := grow _ _ _ _ 90 37 (by decide +kernel) tB91
theorem tB89 : GB 89 39 := grow _ _ _ _ 89 38 (by decide +kernel) tB90
theorem tB88 : GB 88 40 := grow _ _ _ _ 88 39 (by decide +kernel) tB89
theorem tB87 : GB 87 41 := grow _ _ _ _ 87 40 (by decide +kernel) tB88
theorem tB86 : GB 86 42 := grow _ _ _ _ 86 41 (by decide +kernel) tB87
theorem tB85 : GB 85 43 := grow _ _ _ _ 85 42 (by decide +kernel) tB86
theorem tB84 : GB 84 44 := grow _ _ _ _ 84 43 (by decide +kernel) tB85
theorem tB83 : GB 83 45 := grow _ _ _ _ 83 44 (by decide +kernel) tB84
theorem tB82 : GB 82 46 := grow _ _ _ _ 82 45 (by decide +kernel) tB83
theorem tB81 : GB 81 47 := grow _ _ _ _ 81 46 (by decide +kernel) tB82
theorem tB80 : GB 80 48 := grow _ _ _ _ 80 47 (by decide +kernel) tB81
theorem tB79 : GB 79 49 := grow _ _ _ _ 79 48 (by decide +kernel) tB80
theorem tB78 : GB 78 50 := grow _ _ _ _ 78 49 (by decide +kernel) tB79
theorem tB77 : GB 77 51 := grow _ _ _ _ 77 50 (by decide +kernel) tB78
theorem tB76 : GB 76 52 := grow _ _ _ _ 76 51 (by decide +kernel) tB77
theorem tB75 : GB 75 53 := grow _ _ _ _ 75 52 (by decide +kernel) tB76
theorem tB74 : GB 74 54 := grow _ _ _ _ 74 53 (by decide +kernel) tB75
theorem tB73 : GB 73 55 := grow _ _ _ _ 73 54 (by decide +kernel) tB74
theorem tB72 : GB 72 56 := grow _ _ _ _ 72 55 (by decide +kernel) tB73
theorem tB71 : GB 71 57 := grow _ _ _ _ 71 56 (by decide +kernel) tB72
theorem tB70 : GB 70 58 := grow _ _ _ _ 70 57 (by decide +kernel) tB71
theorem tB69 : GB 69 59 := grow _ _ _ _ 69 58 (by decide +kernel) tB70
theorem tB68 : GB 68 60 := grow _ _ _ _ 68 59 (by decide +kernel) tB69
theorem tB67 : GB 67 61 := grow _ _ _ _ 67 60 (by decide +kernel) tB68
theorem tB66 : GB 66 62 := grow _ _ _ _ 66 61 (by decide +kernel) tB67
theorem tB65 : GB 65 63 := grow _ _ _ _ 65 62 (by decide +kernel) tB66
theorem tB64 : GB 64 64 := grow _ _ _ _ 64 63 (by decide +kernel) tB65
theorem tB63 : GB 63 65 := grow _ _ _ _ 63 64 (by decide +kernel) tB64
theorem tB62 : GB 62 66 := grow _ _ _ _ 62 65 (by decide +kernel) tB63
theorem tB61 : GB 61 67 := grow _ _ _ _ 61 66 (by decide +kernel) tB62
theorem tB60 : GB 60 68 := grow _ _ _ _ 60 67 (by decide +kernel) tB61
theorem tB59 : GB 59 69 := grow _ _ _ _ 59 68 (by decide +kernel) tB60
theorem tB58 : GB 58 70 := grow _ _ _ _ 58 69 (by decide +kernel) tB59
theorem tB57 : GB 57 71 := grow _ _ _ _ 57 70 (by decide +kernel) tB58
theorem tB56 : GB 56 72 := grow _ _ _ _ 56 71 (by decide +kernel) tB57
theorem tB55 : GB 55 73 := grow _ _ _ _ 55 72 (by decide +kernel) tB56
theorem tB54 : GB 54 74 := grow _ _ _ _ 54 73 (by decide +kernel) tB55
theorem tB53 : GB 53 75 := grow _ _ _ _ 53 74 (by decide +kernel) tB54
theorem tB52 : GB 52 76 := grow _ _ _ _ 52 75 (by decide +kernel) tB53
theorem tB51 : GB 51 77 := grow _ _ _ _ 51 76 (by decide +kernel) tB52
theorem tB50 : GB 50 78 := grow _ _ _ _ 50 77 (by decide +kernel) tB51
theorem tB49 : GB 49 79 := grow _ _ _ _ 49 78 (by decide +kernel) tB50
theorem tB48 : GB 48 80 := grow _ _ _ _ 48 79 (by decide +kernel) tB49
theorem tB47 : GB 47 81 := grow _ _ _ _ 47 80 (by decide +kernel) tB48
theorem tB46 : GB 46 82 := grow _ _ _ _ 46 81 (by decide +kernel) tB47
theorem tB45 : GB 45 83 := grow _ _ _ _ 45 82 (by decide +kernel) tB46
theorem tB44 : GB 44 84 := grow _ _ _ _ 44 83 (by decide +kernel) tB45
theorem tB43 : GB 43 85 := grow _ _ _ _ 43 84 (by decide +kernel) tB44
theorem tB42 : GB 42 86 := grow _ _ _ _ 42 85 (by decide +kernel) tB43
theorem tB41 : GB 41 87 := grow _ _ _ _ 41 86 (by decide +kernel) tB42
theorem tB40 : GB 40 88 := grow _ _ _ _ 40 87 (by decide +kernel) tB41
theorem tB39 : GB 39 89 := grow _ _ _ _ 39 88 (by decide +kernel) tB40
theorem tB38 : GB 38 90 := grow _ _ _ _ 38 89 (by decide +kernel) tB39
theorem tB37 : GB 37 91 := grow _ _ _ _ 37 90 (by decide +kernel) tB38
theorem tB36 : GB 36 92 := grow _ _ _ _ 36 91 (by decide +kernel) tB37
theorem tB35 : GB 35 93 := grow _ _ _ _ 35 92 (by decide +kernel) tB36
theorem tB34 : GB 34 94 := grow _ _ _ _ 34 93 (by decide +kernel) tB35
theorem tB33 : GB 33 95 := grow _ _ _ _ 33 94 (by decide +kernel) tB34
theorem tB32 : GB 32 96 := grow _ _ _ _ 32 95 (by decide +kernel) tB33
theorem tB31 : GB 31 97 := grow _ _ _ _ 31 96 (by decide +kernel) tB32
theorem tB30 : GB 30 98 := grow _ _ _ _ 30 97 (by decide +kernel) tB31
theorem tB29 : GB 29 99 := grow _ _ _ _ 29 98 (by decide +kernel) tB30
theorem tB28 : GB 28 100 := grow _ _ _ _ 28 99 (by decide +kernel) tB29
theorem tB27 : GB 27 101 := grow _ _ _ _ 27 100 (by decide +kernel) tB28
theorem tB26 : GB 26 102 := grow _ _ _ _ 26 101 (by decide +kernel) tB27
theorem tB25 : GB 25 103 := grow _ _ _ _ 25 102 (by decide +kernel) tB26
theorem tB24 : GB 24 104 := grow _ _ _ _ 24 103 (by decide +kernel) tB25
theorem tB23 : GB 23 105 := grow _ _ _ _ 23 104 (by decide +kernel) tB24
theorem tB22 : GB 22 106 := grow _ _ _ _ 22 105 (by decide +kernel) tB23
theorem tB21 : GB 21 107 := grow _ _ _ _ 21 106 (by decide +kernel) tB22
theorem tB20 : GB 20 108 := grow _ _ _ _ 20 107 (by decide +kernel) tB21
theorem tB19 : GB 19 109 := grow _ _ _ _ 19 108 (by decide +kernel) tB20
theorem tB18 : GB 18 110 := grow _ _ _ _ 18 109 (by decide +kernel) tB19
theorem tB17 : GB 17 111 := grow _ _ _ _ 17 110 (by decide +kernel) tB18
theorem tB16 : GB 16 112 := grow _ _ _ _ 16 111 (by decide +kernel) tB17
theorem tB15 : GB 15 113 := grow _ _ _ _ 15 112 (by decide +kernel) tB16
theorem tB14 : GB 14 114 := grow _ _ _ _ 14 113 (by decide +kernel) tB15
theorem tB13 : GB 13 115 := grow _ _ _ _ 13 114 (by decide +kernel) tB14
theorem tB12 : GB 12 116 := grow _ _ _ _ 12 115 (by decide +kernel) tB13
theorem tB11 : GB 11 117 := grow _ _ _ _ 11 116 (by decide +kernel) tB12
theorem tB10 : GB 10 118 := grow _ _ _ _ 10 117 (by decide +kernel) tB11
theorem tB9 : GB 9 119 := grow _ _ _ _ 9 118 (by decide +kernel) tB10
theorem tB8 : GB 8 120 := grow _ _ _ _ 8 119 (by decide +kernel) tB9
theorem tB7 : GB 7 121 := grow _ _ _ _ 7 120 (by decide +kernel) tB8
theorem tB6 : GB 6 122 := grow _ _ _ _ 6 121 (by decide +kernel) tB7
theorem tB5 : GB 5 123 := grow _ _ _ _ 5 122 (by decide +kernel) tB6
theorem tB4 : GB 4 124 := grow _ _ _ _ 4 123 (by decide +kernel) tB5
theorem tB3 : GB 3 125 := grow _ _ _ _ 3 124 (by decide +kernel) tB4
theorem tB2 : GB 2 126 := grow _ _ _ _ 2 125 (by decide +kernel) tB3
theorem tB1 : GB 1 127 := grow _ _ _ _ 1 126 (by decide +kernel) tB2
theorem tB0 : GB 0 128 := grow _ _ _ _ 0 127 (by decide +kernel) tB1
theorem hB : Holds 33554432 128 [m8] rB := stage _ _ (by decide) _ _ _ _ hA tB0
#print axioms hB
def fC0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 4096) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33550336) ||| (b >>> 16777216)
def wC0 : Nat := (show Entry (keep (fC0 wB0 0)) from by
  dsimp only [fC0,wB0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wC1 : Nat := (show Entry (keep (fC0 0 wB0)) from by
  dsimp only [fC0,wB0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def rC : List Nat := [wC0,wC1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
abbrev GC := Segment 33554432 rB m12 rC
theorem tC128 : GC 128 0 := empty _ _ _ _ _
theorem tC127 : GC 127 1 := grow _ _ _ _ 127 0 (by decide +kernel) tC128
theorem tC126 : GC 126 2 := grow _ _ _ _ 126 1 (by decide +kernel) tC127
theorem tC125 : GC 125 3 := grow _ _ _ _ 125 2 (by decide +kernel) tC126
theorem tC124 : GC 124 4 := grow _ _ _ _ 124 3 (by decide +kernel) tC125
theorem tC123 : GC 123 5 := grow _ _ _ _ 123 4 (by decide +kernel) tC124
theorem tC122 : GC 122 6 := grow _ _ _ _ 122 5 (by decide +kernel) tC123
theorem tC121 : GC 121 7 := grow _ _ _ _ 121 6 (by decide +kernel) tC122
theorem tC120 : GC 120 8 := grow _ _ _ _ 120 7 (by decide +kernel) tC121
theorem tC119 : GC 119 9 := grow _ _ _ _ 119 8 (by decide +kernel) tC120
theorem tC118 : GC 118 10 := grow _ _ _ _ 118 9 (by decide +kernel) tC119
theorem tC117 : GC 117 11 := grow _ _ _ _ 117 10 (by decide +kernel) tC118
theorem tC116 : GC 116 12 := grow _ _ _ _ 116 11 (by decide +kernel) tC117
theorem tC115 : GC 115 13 := grow _ _ _ _ 115 12 (by decide +kernel) tC116
theorem tC114 : GC 114 14 := grow _ _ _ _ 114 13 (by decide +kernel) tC115
theorem tC113 : GC 113 15 := grow _ _ _ _ 113 14 (by decide +kernel) tC114
theorem tC112 : GC 112 16 := grow _ _ _ _ 112 15 (by decide +kernel) tC113
theorem tC111 : GC 111 17 := grow _ _ _ _ 111 16 (by decide +kernel) tC112
theorem tC110 : GC 110 18 := grow _ _ _ _ 110 17 (by decide +kernel) tC111
theorem tC109 : GC 109 19 := grow _ _ _ _ 109 18 (by decide +kernel) tC110
theorem tC108 : GC 108 20 := grow _ _ _ _ 108 19 (by decide +kernel) tC109
theorem tC107 : GC 107 21 := grow _ _ _ _ 107 20 (by decide +kernel) tC108
theorem tC106 : GC 106 22 := grow _ _ _ _ 106 21 (by decide +kernel) tC107
theorem tC105 : GC 105 23 := grow _ _ _ _ 105 22 (by decide +kernel) tC106
theorem tC104 : GC 104 24 := grow _ _ _ _ 104 23 (by decide +kernel) tC105
theorem tC103 : GC 103 25 := grow _ _ _ _ 103 24 (by decide +kernel) tC104
theorem tC102 : GC 102 26 := grow _ _ _ _ 102 25 (by decide +kernel) tC103
theorem tC101 : GC 101 27 := grow _ _ _ _ 101 26 (by decide +kernel) tC102
theorem tC100 : GC 100 28 := grow _ _ _ _ 100 27 (by decide +kernel) tC101
theorem tC99 : GC 99 29 := grow _ _ _ _ 99 28 (by decide +kernel) tC100
theorem tC98 : GC 98 30 := grow _ _ _ _ 98 29 (by decide +kernel) tC99
theorem tC97 : GC 97 31 := grow _ _ _ _ 97 30 (by decide +kernel) tC98
theorem tC96 : GC 96 32 := grow _ _ _ _ 96 31 (by decide +kernel) tC97
theorem tC95 : GC 95 33 := grow _ _ _ _ 95 32 (by decide +kernel) tC96
theorem tC94 : GC 94 34 := grow _ _ _ _ 94 33 (by decide +kernel) tC95
theorem tC93 : GC 93 35 := grow _ _ _ _ 93 34 (by decide +kernel) tC94
theorem tC92 : GC 92 36 := grow _ _ _ _ 92 35 (by decide +kernel) tC93
theorem tC91 : GC 91 37 := grow _ _ _ _ 91 36 (by decide +kernel) tC92
theorem tC90 : GC 90 38 := grow _ _ _ _ 90 37 (by decide +kernel) tC91
theorem tC89 : GC 89 39 := grow _ _ _ _ 89 38 (by decide +kernel) tC90
theorem tC88 : GC 88 40 := grow _ _ _ _ 88 39 (by decide +kernel) tC89
theorem tC87 : GC 87 41 := grow _ _ _ _ 87 40 (by decide +kernel) tC88
theorem tC86 : GC 86 42 := grow _ _ _ _ 86 41 (by decide +kernel) tC87
theorem tC85 : GC 85 43 := grow _ _ _ _ 85 42 (by decide +kernel) tC86
theorem tC84 : GC 84 44 := grow _ _ _ _ 84 43 (by decide +kernel) tC85
theorem tC83 : GC 83 45 := grow _ _ _ _ 83 44 (by decide +kernel) tC84
theorem tC82 : GC 82 46 := grow _ _ _ _ 82 45 (by decide +kernel) tC83
theorem tC81 : GC 81 47 := grow _ _ _ _ 81 46 (by decide +kernel) tC82
theorem tC80 : GC 80 48 := grow _ _ _ _ 80 47 (by decide +kernel) tC81
theorem tC79 : GC 79 49 := grow _ _ _ _ 79 48 (by decide +kernel) tC80
theorem tC78 : GC 78 50 := grow _ _ _ _ 78 49 (by decide +kernel) tC79
theorem tC77 : GC 77 51 := grow _ _ _ _ 77 50 (by decide +kernel) tC78
theorem tC76 : GC 76 52 := grow _ _ _ _ 76 51 (by decide +kernel) tC77
theorem tC75 : GC 75 53 := grow _ _ _ _ 75 52 (by decide +kernel) tC76
theorem tC74 : GC 74 54 := grow _ _ _ _ 74 53 (by decide +kernel) tC75
theorem tC73 : GC 73 55 := grow _ _ _ _ 73 54 (by decide +kernel) tC74
theorem tC72 : GC 72 56 := grow _ _ _ _ 72 55 (by decide +kernel) tC73
theorem tC71 : GC 71 57 := grow _ _ _ _ 71 56 (by decide +kernel) tC72
theorem tC70 : GC 70 58 := grow _ _ _ _ 70 57 (by decide +kernel) tC71
theorem tC69 : GC 69 59 := grow _ _ _ _ 69 58 (by decide +kernel) tC70
theorem tC68 : GC 68 60 := grow _ _ _ _ 68 59 (by decide +kernel) tC69
theorem tC67 : GC 67 61 := grow _ _ _ _ 67 60 (by decide +kernel) tC68
theorem tC66 : GC 66 62 := grow _ _ _ _ 66 61 (by decide +kernel) tC67
theorem tC65 : GC 65 63 := grow _ _ _ _ 65 62 (by decide +kernel) tC66
theorem tC64 : GC 64 64 := grow _ _ _ _ 64 63 (by decide +kernel) tC65
theorem tC63 : GC 63 65 := grow _ _ _ _ 63 64 (by decide +kernel) tC64
theorem tC62 : GC 62 66 := grow _ _ _ _ 62 65 (by decide +kernel) tC63
theorem tC61 : GC 61 67 := grow _ _ _ _ 61 66 (by decide +kernel) tC62
theorem tC60 : GC 60 68 := grow _ _ _ _ 60 67 (by decide +kernel) tC61
theorem tC59 : GC 59 69 := grow _ _ _ _ 59 68 (by decide +kernel) tC60
theorem tC58 : GC 58 70 := grow _ _ _ _ 58 69 (by decide +kernel) tC59
theorem tC57 : GC 57 71 := grow _ _ _ _ 57 70 (by decide +kernel) tC58
theorem tC56 : GC 56 72 := grow _ _ _ _ 56 71 (by decide +kernel) tC57
theorem tC55 : GC 55 73 := grow _ _ _ _ 55 72 (by decide +kernel) tC56
theorem tC54 : GC 54 74 := grow _ _ _ _ 54 73 (by decide +kernel) tC55
theorem tC53 : GC 53 75 := grow _ _ _ _ 53 74 (by decide +kernel) tC54
theorem tC52 : GC 52 76 := grow _ _ _ _ 52 75 (by decide +kernel) tC53
theorem tC51 : GC 51 77 := grow _ _ _ _ 51 76 (by decide +kernel) tC52
theorem tC50 : GC 50 78 := grow _ _ _ _ 50 77 (by decide +kernel) tC51
theorem tC49 : GC 49 79 := grow _ _ _ _ 49 78 (by decide +kernel) tC50
theorem tC48 : GC 48 80 := grow _ _ _ _ 48 79 (by decide +kernel) tC49
theorem tC47 : GC 47 81 := grow _ _ _ _ 47 80 (by decide +kernel) tC48
theorem tC46 : GC 46 82 := grow _ _ _ _ 46 81 (by decide +kernel) tC47
theorem tC45 : GC 45 83 := grow _ _ _ _ 45 82 (by decide +kernel) tC46
theorem tC44 : GC 44 84 := grow _ _ _ _ 44 83 (by decide +kernel) tC45
theorem tC43 : GC 43 85 := grow _ _ _ _ 43 84 (by decide +kernel) tC44
theorem tC42 : GC 42 86 := grow _ _ _ _ 42 85 (by decide +kernel) tC43
theorem tC41 : GC 41 87 := grow _ _ _ _ 41 86 (by decide +kernel) tC42
theorem tC40 : GC 40 88 := grow _ _ _ _ 40 87 (by decide +kernel) tC41
theorem tC39 : GC 39 89 := grow _ _ _ _ 39 88 (by decide +kernel) tC40
theorem tC38 : GC 38 90 := grow _ _ _ _ 38 89 (by decide +kernel) tC39
theorem tC37 : GC 37 91 := grow _ _ _ _ 37 90 (by decide +kernel) tC38
theorem tC36 : GC 36 92 := grow _ _ _ _ 36 91 (by decide +kernel) tC37
theorem tC35 : GC 35 93 := grow _ _ _ _ 35 92 (by decide +kernel) tC36
theorem tC34 : GC 34 94 := grow _ _ _ _ 34 93 (by decide +kernel) tC35
theorem tC33 : GC 33 95 := grow _ _ _ _ 33 94 (by decide +kernel) tC34
theorem tC32 : GC 32 96 := grow _ _ _ _ 32 95 (by decide +kernel) tC33
theorem tC31 : GC 31 97 := grow _ _ _ _ 31 96 (by decide +kernel) tC32
theorem tC30 : GC 30 98 := grow _ _ _ _ 30 97 (by decide +kernel) tC31
theorem tC29 : GC 29 99 := grow _ _ _ _ 29 98 (by decide +kernel) tC30
theorem tC28 : GC 28 100 := grow _ _ _ _ 28 99 (by decide +kernel) tC29
theorem tC27 : GC 27 101 := grow _ _ _ _ 27 100 (by decide +kernel) tC28
theorem tC26 : GC 26 102 := grow _ _ _ _ 26 101 (by decide +kernel) tC27
theorem tC25 : GC 25 103 := grow _ _ _ _ 25 102 (by decide +kernel) tC26
theorem tC24 : GC 24 104 := grow _ _ _ _ 24 103 (by decide +kernel) tC25
theorem tC23 : GC 23 105 := grow _ _ _ _ 23 104 (by decide +kernel) tC24
theorem tC22 : GC 22 106 := grow _ _ _ _ 22 105 (by decide +kernel) tC23
theorem tC21 : GC 21 107 := grow _ _ _ _ 21 106 (by decide +kernel) tC22
theorem tC20 : GC 20 108 := grow _ _ _ _ 20 107 (by decide +kernel) tC21
theorem tC19 : GC 19 109 := grow _ _ _ _ 19 108 (by decide +kernel) tC20
theorem tC18 : GC 18 110 := grow _ _ _ _ 18 109 (by decide +kernel) tC19
theorem tC17 : GC 17 111 := grow _ _ _ _ 17 110 (by decide +kernel) tC18
theorem tC16 : GC 16 112 := grow _ _ _ _ 16 111 (by decide +kernel) tC17
theorem tC15 : GC 15 113 := grow _ _ _ _ 15 112 (by decide +kernel) tC16
theorem tC14 : GC 14 114 := grow _ _ _ _ 14 113 (by decide +kernel) tC15
theorem tC13 : GC 13 115 := grow _ _ _ _ 13 114 (by decide +kernel) tC14
theorem tC12 : GC 12 116 := grow _ _ _ _ 12 115 (by decide +kernel) tC13
theorem tC11 : GC 11 117 := grow _ _ _ _ 11 116 (by decide +kernel) tC12
theorem tC10 : GC 10 118 := grow _ _ _ _ 10 117 (by decide +kernel) tC11
theorem tC9 : GC 9 119 := grow _ _ _ _ 9 118 (by decide +kernel) tC10
theorem tC8 : GC 8 120 := grow _ _ _ _ 8 119 (by decide +kernel) tC9
theorem tC7 : GC 7 121 := grow _ _ _ _ 7 120 (by decide +kernel) tC8
theorem tC6 : GC 6 122 := grow _ _ _ _ 6 121 (by decide +kernel) tC7
theorem tC5 : GC 5 123 := grow _ _ _ _ 5 122 (by decide +kernel) tC6
theorem tC4 : GC 4 124 := grow _ _ _ _ 4 123 (by decide +kernel) tC5
theorem tC3 : GC 3 125 := grow _ _ _ _ 3 124 (by decide +kernel) tC4
theorem tC2 : GC 2 126 := grow _ _ _ _ 2 125 (by decide +kernel) tC3
theorem tC1 : GC 1 127 := grow _ _ _ _ 1 126 (by decide +kernel) tC2
theorem tC0 : GC 0 128 := grow _ _ _ _ 0 127 (by decide +kernel) tC1
theorem hC : Holds 33554432 128 [m12,m8] rC := stage _ _ (by decide) _ _ _ _ hB tC0
#print axioms hC
def fD0 (a b : Nat) := a ||| (a <<< 64) ||| (a <<< 32768) ||| (a <<< 16777216) ||| (b >>> 33554368) ||| (b >>> 33521664) ||| (b >>> 16777216)
def wD0 : Nat := (show Entry (keep (fD0 wC0 0)) from by
  dsimp only [fD0,wC0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wD1 : Nat := (show Entry (keep (fD0 wC1 wC0)) from by
  dsimp only [fD0,wC1,wC0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def rD : List Nat := [wD0,wD1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
abbrev GD := Segment 33554432 rC m9 rD
theorem tD128 : GD 128 0 := empty _ _ _ _ _
theorem tD127 : GD 127 1 := grow _ _ _ _ 127 0 (by decide +kernel) tD128
theorem tD126 : GD 126 2 := grow _ _ _ _ 126 1 (by decide +kernel) tD127
theorem tD125 : GD 125 3 := grow _ _ _ _ 125 2 (by decide +kernel) tD126
theorem tD124 : GD 124 4 := grow _ _ _ _ 124 3 (by decide +kernel) tD125
theorem tD123 : GD 123 5 := grow _ _ _ _ 123 4 (by decide +kernel) tD124
theorem tD122 : GD 122 6 := grow _ _ _ _ 122 5 (by decide +kernel) tD123
theorem tD121 : GD 121 7 := grow _ _ _ _ 121 6 (by decide +kernel) tD122
theorem tD120 : GD 120 8 := grow _ _ _ _ 120 7 (by decide +kernel) tD121
theorem tD119 : GD 119 9 := grow _ _ _ _ 119 8 (by decide +kernel) tD120
theorem tD118 : GD 118 10 := grow _ _ _ _ 118 9 (by decide +kernel) tD119
theorem tD117 : GD 117 11 := grow _ _ _ _ 117 10 (by decide +kernel) tD118
theorem tD116 : GD 116 12 := grow _ _ _ _ 116 11 (by decide +kernel) tD117
theorem tD115 : GD 115 13 := grow _ _ _ _ 115 12 (by decide +kernel) tD116
theorem tD114 : GD 114 14 := grow _ _ _ _ 114 13 (by decide +kernel) tD115
theorem tD113 : GD 113 15 := grow _ _ _ _ 113 14 (by decide +kernel) tD114
theorem tD112 : GD 112 16 := grow _ _ _ _ 112 15 (by decide +kernel) tD113
theorem tD111 : GD 111 17 := grow _ _ _ _ 111 16 (by decide +kernel) tD112
theorem tD110 : GD 110 18 := grow _ _ _ _ 110 17 (by decide +kernel) tD111
theorem tD109 : GD 109 19 := grow _ _ _ _ 109 18 (by decide +kernel) tD110
theorem tD108 : GD 108 20 := grow _ _ _ _ 108 19 (by decide +kernel) tD109
theorem tD107 : GD 107 21 := grow _ _ _ _ 107 20 (by decide +kernel) tD108
theorem tD106 : GD 106 22 := grow _ _ _ _ 106 21 (by decide +kernel) tD107
theorem tD105 : GD 105 23 := grow _ _ _ _ 105 22 (by decide +kernel) tD106
theorem tD104 : GD 104 24 := grow _ _ _ _ 104 23 (by decide +kernel) tD105
theorem tD103 : GD 103 25 := grow _ _ _ _ 103 24 (by decide +kernel) tD104
theorem tD102 : GD 102 26 := grow _ _ _ _ 102 25 (by decide +kernel) tD103
theorem tD101 : GD 101 27 := grow _ _ _ _ 101 26 (by decide +kernel) tD102
theorem tD100 : GD 100 28 := grow _ _ _ _ 100 27 (by decide +kernel) tD101
theorem tD99 : GD 99 29 := grow _ _ _ _ 99 28 (by decide +kernel) tD100
theorem tD98 : GD 98 30 := grow _ _ _ _ 98 29 (by decide +kernel) tD99
theorem tD97 : GD 97 31 := grow _ _ _ _ 97 30 (by decide +kernel) tD98
theorem tD96 : GD 96 32 := grow _ _ _ _ 96 31 (by decide +kernel) tD97
theorem tD95 : GD 95 33 := grow _ _ _ _ 95 32 (by decide +kernel) tD96
theorem tD94 : GD 94 34 := grow _ _ _ _ 94 33 (by decide +kernel) tD95
theorem tD93 : GD 93 35 := grow _ _ _ _ 93 34 (by decide +kernel) tD94
theorem tD92 : GD 92 36 := grow _ _ _ _ 92 35 (by decide +kernel) tD93
theorem tD91 : GD 91 37 := grow _ _ _ _ 91 36 (by decide +kernel) tD92
theorem tD90 : GD 90 38 := grow _ _ _ _ 90 37 (by decide +kernel) tD91
theorem tD89 : GD 89 39 := grow _ _ _ _ 89 38 (by decide +kernel) tD90
theorem tD88 : GD 88 40 := grow _ _ _ _ 88 39 (by decide +kernel) tD89
theorem tD87 : GD 87 41 := grow _ _ _ _ 87 40 (by decide +kernel) tD88
theorem tD86 : GD 86 42 := grow _ _ _ _ 86 41 (by decide +kernel) tD87
theorem tD85 : GD 85 43 := grow _ _ _ _ 85 42 (by decide +kernel) tD86
theorem tD84 : GD 84 44 := grow _ _ _ _ 84 43 (by decide +kernel) tD85
theorem tD83 : GD 83 45 := grow _ _ _ _ 83 44 (by decide +kernel) tD84
theorem tD82 : GD 82 46 := grow _ _ _ _ 82 45 (by decide +kernel) tD83
theorem tD81 : GD 81 47 := grow _ _ _ _ 81 46 (by decide +kernel) tD82
theorem tD80 : GD 80 48 := grow _ _ _ _ 80 47 (by decide +kernel) tD81
theorem tD79 : GD 79 49 := grow _ _ _ _ 79 48 (by decide +kernel) tD80
theorem tD78 : GD 78 50 := grow _ _ _ _ 78 49 (by decide +kernel) tD79
theorem tD77 : GD 77 51 := grow _ _ _ _ 77 50 (by decide +kernel) tD78
theorem tD76 : GD 76 52 := grow _ _ _ _ 76 51 (by decide +kernel) tD77
theorem tD75 : GD 75 53 := grow _ _ _ _ 75 52 (by decide +kernel) tD76
theorem tD74 : GD 74 54 := grow _ _ _ _ 74 53 (by decide +kernel) tD75
theorem tD73 : GD 73 55 := grow _ _ _ _ 73 54 (by decide +kernel) tD74
theorem tD72 : GD 72 56 := grow _ _ _ _ 72 55 (by decide +kernel) tD73
theorem tD71 : GD 71 57 := grow _ _ _ _ 71 56 (by decide +kernel) tD72
theorem tD70 : GD 70 58 := grow _ _ _ _ 70 57 (by decide +kernel) tD71
theorem tD69 : GD 69 59 := grow _ _ _ _ 69 58 (by decide +kernel) tD70
theorem tD68 : GD 68 60 := grow _ _ _ _ 68 59 (by decide +kernel) tD69
theorem tD67 : GD 67 61 := grow _ _ _ _ 67 60 (by decide +kernel) tD68
theorem tD66 : GD 66 62 := grow _ _ _ _ 66 61 (by decide +kernel) tD67
theorem tD65 : GD 65 63 := grow _ _ _ _ 65 62 (by decide +kernel) tD66
theorem tD64 : GD 64 64 := grow _ _ _ _ 64 63 (by decide +kernel) tD65
theorem tD63 : GD 63 65 := grow _ _ _ _ 63 64 (by decide +kernel) tD64
theorem tD62 : GD 62 66 := grow _ _ _ _ 62 65 (by decide +kernel) tD63
theorem tD61 : GD 61 67 := grow _ _ _ _ 61 66 (by decide +kernel) tD62
theorem tD60 : GD 60 68 := grow _ _ _ _ 60 67 (by decide +kernel) tD61
theorem tD59 : GD 59 69 := grow _ _ _ _ 59 68 (by decide +kernel) tD60
theorem tD58 : GD 58 70 := grow _ _ _ _ 58 69 (by decide +kernel) tD59
theorem tD57 : GD 57 71 := grow _ _ _ _ 57 70 (by decide +kernel) tD58
theorem tD56 : GD 56 72 := grow _ _ _ _ 56 71 (by decide +kernel) tD57
theorem tD55 : GD 55 73 := grow _ _ _ _ 55 72 (by decide +kernel) tD56
theorem tD54 : GD 54 74 := grow _ _ _ _ 54 73 (by decide +kernel) tD55
theorem tD53 : GD 53 75 := grow _ _ _ _ 53 74 (by decide +kernel) tD54
theorem tD52 : GD 52 76 := grow _ _ _ _ 52 75 (by decide +kernel) tD53
theorem tD51 : GD 51 77 := grow _ _ _ _ 51 76 (by decide +kernel) tD52
theorem tD50 : GD 50 78 := grow _ _ _ _ 50 77 (by decide +kernel) tD51
theorem tD49 : GD 49 79 := grow _ _ _ _ 49 78 (by decide +kernel) tD50
theorem tD48 : GD 48 80 := grow _ _ _ _ 48 79 (by decide +kernel) tD49
theorem tD47 : GD 47 81 := grow _ _ _ _ 47 80 (by decide +kernel) tD48
theorem tD46 : GD 46 82 := grow _ _ _ _ 46 81 (by decide +kernel) tD47
theorem tD45 : GD 45 83 := grow _ _ _ _ 45 82 (by decide +kernel) tD46
theorem tD44 : GD 44 84 := grow _ _ _ _ 44 83 (by decide +kernel) tD45
theorem tD43 : GD 43 85 := grow _ _ _ _ 43 84 (by decide +kernel) tD44
theorem tD42 : GD 42 86 := grow _ _ _ _ 42 85 (by decide +kernel) tD43
theorem tD41 : GD 41 87 := grow _ _ _ _ 41 86 (by decide +kernel) tD42
theorem tD40 : GD 40 88 := grow _ _ _ _ 40 87 (by decide +kernel) tD41
theorem tD39 : GD 39 89 := grow _ _ _ _ 39 88 (by decide +kernel) tD40
theorem tD38 : GD 38 90 := grow _ _ _ _ 38 89 (by decide +kernel) tD39
theorem tD37 : GD 37 91 := grow _ _ _ _ 37 90 (by decide +kernel) tD38
theorem tD36 : GD 36 92 := grow _ _ _ _ 36 91 (by decide +kernel) tD37
theorem tD35 : GD 35 93 := grow _ _ _ _ 35 92 (by decide +kernel) tD36
theorem tD34 : GD 34 94 := grow _ _ _ _ 34 93 (by decide +kernel) tD35
theorem tD33 : GD 33 95 := grow _ _ _ _ 33 94 (by decide +kernel) tD34
theorem tD32 : GD 32 96 := grow _ _ _ _ 32 95 (by decide +kernel) tD33
theorem tD31 : GD 31 97 := grow _ _ _ _ 31 96 (by decide +kernel) tD32
theorem tD30 : GD 30 98 := grow _ _ _ _ 30 97 (by decide +kernel) tD31
theorem tD29 : GD 29 99 := grow _ _ _ _ 29 98 (by decide +kernel) tD30
theorem tD28 : GD 28 100 := grow _ _ _ _ 28 99 (by decide +kernel) tD29
theorem tD27 : GD 27 101 := grow _ _ _ _ 27 100 (by decide +kernel) tD28
theorem tD26 : GD 26 102 := grow _ _ _ _ 26 101 (by decide +kernel) tD27
theorem tD25 : GD 25 103 := grow _ _ _ _ 25 102 (by decide +kernel) tD26
theorem tD24 : GD 24 104 := grow _ _ _ _ 24 103 (by decide +kernel) tD25
theorem tD23 : GD 23 105 := grow _ _ _ _ 23 104 (by decide +kernel) tD24
theorem tD22 : GD 22 106 := grow _ _ _ _ 22 105 (by decide +kernel) tD23
theorem tD21 : GD 21 107 := grow _ _ _ _ 21 106 (by decide +kernel) tD22
theorem tD20 : GD 20 108 := grow _ _ _ _ 20 107 (by decide +kernel) tD21
theorem tD19 : GD 19 109 := grow _ _ _ _ 19 108 (by decide +kernel) tD20
theorem tD18 : GD 18 110 := grow _ _ _ _ 18 109 (by decide +kernel) tD19
theorem tD17 : GD 17 111 := grow _ _ _ _ 17 110 (by decide +kernel) tD18
theorem tD16 : GD 16 112 := grow _ _ _ _ 16 111 (by decide +kernel) tD17
theorem tD15 : GD 15 113 := grow _ _ _ _ 15 112 (by decide +kernel) tD16
theorem tD14 : GD 14 114 := grow _ _ _ _ 14 113 (by decide +kernel) tD15
theorem tD13 : GD 13 115 := grow _ _ _ _ 13 114 (by decide +kernel) tD14
theorem tD12 : GD 12 116 := grow _ _ _ _ 12 115 (by decide +kernel) tD13
theorem tD11 : GD 11 117 := grow _ _ _ _ 11 116 (by decide +kernel) tD12
theorem tD10 : GD 10 118 := grow _ _ _ _ 10 117 (by decide +kernel) tD11
theorem tD9 : GD 9 119 := grow _ _ _ _ 9 118 (by decide +kernel) tD10
theorem tD8 : GD 8 120 := grow _ _ _ _ 8 119 (by decide +kernel) tD9
theorem tD7 : GD 7 121 := grow _ _ _ _ 7 120 (by decide +kernel) tD8
theorem tD6 : GD 6 122 := grow _ _ _ _ 6 121 (by decide +kernel) tD7
theorem tD5 : GD 5 123 := grow _ _ _ _ 5 122 (by decide +kernel) tD6
theorem tD4 : GD 4 124 := grow _ _ _ _ 4 123 (by decide +kernel) tD5
theorem tD3 : GD 3 125 := grow _ _ _ _ 3 124 (by decide +kernel) tD4
theorem tD2 : GD 2 126 := grow _ _ _ _ 2 125 (by decide +kernel) tD3
theorem tD1 : GD 1 127 := grow _ _ _ _ 1 126 (by decide +kernel) tD2
theorem tD0 : GD 0 128 := grow _ _ _ _ 0 127 (by decide +kernel) tD1
theorem hD : Holds 33554432 128 [m9,m12,m8] rD := stage _ _ (by decide) _ _ _ _ hC tD0
#print axioms hD
def fE0 (a b : Nat) := a ||| (a <<< 1024) ||| (a <<< 16777216) ||| (b >>> 33553408) ||| (b >>> 16777216)
def wE0 : Nat := (show Entry (keep (fE0 wD0 0)) from by
  dsimp only [fE0,wD0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wE1 : Nat := (show Entry (keep (fE0 wD1 wD0)) from by
  dsimp only [fE0,wD1,wD0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wE2 : Nat := (show Entry (keep (fE0 0 wD1)) from by
  dsimp only [fE0,wD1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def rE : List Nat := [wE0,wE1,wE2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
abbrev GE := Segment 33554432 rD m14 rE
theorem tE128 : GE 128 0 := empty _ _ _ _ _
theorem tE127 : GE 127 1 := grow _ _ _ _ 127 0 (by decide +kernel) tE128
theorem tE126 : GE 126 2 := grow _ _ _ _ 126 1 (by decide +kernel) tE127
theorem tE125 : GE 125 3 := grow _ _ _ _ 125 2 (by decide +kernel) tE126
theorem tE124 : GE 124 4 := grow _ _ _ _ 124 3 (by decide +kernel) tE125
theorem tE123 : GE 123 5 := grow _ _ _ _ 123 4 (by decide +kernel) tE124
theorem tE122 : GE 122 6 := grow _ _ _ _ 122 5 (by decide +kernel) tE123
theorem tE121 : GE 121 7 := grow _ _ _ _ 121 6 (by decide +kernel) tE122
theorem tE120 : GE 120 8 := grow _ _ _ _ 120 7 (by decide +kernel) tE121
theorem tE119 : GE 119 9 := grow _ _ _ _ 119 8 (by decide +kernel) tE120
theorem tE118 : GE 118 10 := grow _ _ _ _ 118 9 (by decide +kernel) tE119
theorem tE117 : GE 117 11 := grow _ _ _ _ 117 10 (by decide +kernel) tE118
theorem tE116 : GE 116 12 := grow _ _ _ _ 116 11 (by decide +kernel) tE117
theorem tE115 : GE 115 13 := grow _ _ _ _ 115 12 (by decide +kernel) tE116
theorem tE114 : GE 114 14 := grow _ _ _ _ 114 13 (by decide +kernel) tE115
theorem tE113 : GE 113 15 := grow _ _ _ _ 113 14 (by decide +kernel) tE114
theorem tE112 : GE 112 16 := grow _ _ _ _ 112 15 (by decide +kernel) tE113
theorem tE111 : GE 111 17 := grow _ _ _ _ 111 16 (by decide +kernel) tE112
theorem tE110 : GE 110 18 := grow _ _ _ _ 110 17 (by decide +kernel) tE111
theorem tE109 : GE 109 19 := grow _ _ _ _ 109 18 (by decide +kernel) tE110
theorem tE108 : GE 108 20 := grow _ _ _ _ 108 19 (by decide +kernel) tE109
theorem tE107 : GE 107 21 := grow _ _ _ _ 107 20 (by decide +kernel) tE108
theorem tE106 : GE 106 22 := grow _ _ _ _ 106 21 (by decide +kernel) tE107
theorem tE105 : GE 105 23 := grow _ _ _ _ 105 22 (by decide +kernel) tE106
theorem tE104 : GE 104 24 := grow _ _ _ _ 104 23 (by decide +kernel) tE105
theorem tE103 : GE 103 25 := grow _ _ _ _ 103 24 (by decide +kernel) tE104
theorem tE102 : GE 102 26 := grow _ _ _ _ 102 25 (by decide +kernel) tE103
theorem tE101 : GE 101 27 := grow _ _ _ _ 101 26 (by decide +kernel) tE102
theorem tE100 : GE 100 28 := grow _ _ _ _ 100 27 (by decide +kernel) tE101
theorem tE99 : GE 99 29 := grow _ _ _ _ 99 28 (by decide +kernel) tE100
theorem tE98 : GE 98 30 := grow _ _ _ _ 98 29 (by decide +kernel) tE99
theorem tE97 : GE 97 31 := grow _ _ _ _ 97 30 (by decide +kernel) tE98
theorem tE96 : GE 96 32 := grow _ _ _ _ 96 31 (by decide +kernel) tE97
theorem tE95 : GE 95 33 := grow _ _ _ _ 95 32 (by decide +kernel) tE96
theorem tE94 : GE 94 34 := grow _ _ _ _ 94 33 (by decide +kernel) tE95
theorem tE93 : GE 93 35 := grow _ _ _ _ 93 34 (by decide +kernel) tE94
theorem tE92 : GE 92 36 := grow _ _ _ _ 92 35 (by decide +kernel) tE93
theorem tE91 : GE 91 37 := grow _ _ _ _ 91 36 (by decide +kernel) tE92
theorem tE90 : GE 90 38 := grow _ _ _ _ 90 37 (by decide +kernel) tE91
theorem tE89 : GE 89 39 := grow _ _ _ _ 89 38 (by decide +kernel) tE90
theorem tE88 : GE 88 40 := grow _ _ _ _ 88 39 (by decide +kernel) tE89
theorem tE87 : GE 87 41 := grow _ _ _ _ 87 40 (by decide +kernel) tE88
theorem tE86 : GE 86 42 := grow _ _ _ _ 86 41 (by decide +kernel) tE87
theorem tE85 : GE 85 43 := grow _ _ _ _ 85 42 (by decide +kernel) tE86
theorem tE84 : GE 84 44 := grow _ _ _ _ 84 43 (by decide +kernel) tE85
theorem tE83 : GE 83 45 := grow _ _ _ _ 83 44 (by decide +kernel) tE84
theorem tE82 : GE 82 46 := grow _ _ _ _ 82 45 (by decide +kernel) tE83
theorem tE81 : GE 81 47 := grow _ _ _ _ 81 46 (by decide +kernel) tE82
theorem tE80 : GE 80 48 := grow _ _ _ _ 80 47 (by decide +kernel) tE81
theorem tE79 : GE 79 49 := grow _ _ _ _ 79 48 (by decide +kernel) tE80
theorem tE78 : GE 78 50 := grow _ _ _ _ 78 49 (by decide +kernel) tE79
theorem tE77 : GE 77 51 := grow _ _ _ _ 77 50 (by decide +kernel) tE78
theorem tE76 : GE 76 52 := grow _ _ _ _ 76 51 (by decide +kernel) tE77
theorem tE75 : GE 75 53 := grow _ _ _ _ 75 52 (by decide +kernel) tE76
theorem tE74 : GE 74 54 := grow _ _ _ _ 74 53 (by decide +kernel) tE75
theorem tE73 : GE 73 55 := grow _ _ _ _ 73 54 (by decide +kernel) tE74
theorem tE72 : GE 72 56 := grow _ _ _ _ 72 55 (by decide +kernel) tE73
theorem tE71 : GE 71 57 := grow _ _ _ _ 71 56 (by decide +kernel) tE72
theorem tE70 : GE 70 58 := grow _ _ _ _ 70 57 (by decide +kernel) tE71
theorem tE69 : GE 69 59 := grow _ _ _ _ 69 58 (by decide +kernel) tE70
theorem tE68 : GE 68 60 := grow _ _ _ _ 68 59 (by decide +kernel) tE69
theorem tE67 : GE 67 61 := grow _ _ _ _ 67 60 (by decide +kernel) tE68
theorem tE66 : GE 66 62 := grow _ _ _ _ 66 61 (by decide +kernel) tE67
theorem tE65 : GE 65 63 := grow _ _ _ _ 65 62 (by decide +kernel) tE66
theorem tE64 : GE 64 64 := grow _ _ _ _ 64 63 (by decide +kernel) tE65
theorem tE63 : GE 63 65 := grow _ _ _ _ 63 64 (by decide +kernel) tE64
theorem tE62 : GE 62 66 := grow _ _ _ _ 62 65 (by decide +kernel) tE63
theorem tE61 : GE 61 67 := grow _ _ _ _ 61 66 (by decide +kernel) tE62
theorem tE60 : GE 60 68 := grow _ _ _ _ 60 67 (by decide +kernel) tE61
theorem tE59 : GE 59 69 := grow _ _ _ _ 59 68 (by decide +kernel) tE60
theorem tE58 : GE 58 70 := grow _ _ _ _ 58 69 (by decide +kernel) tE59
theorem tE57 : GE 57 71 := grow _ _ _ _ 57 70 (by decide +kernel) tE58
theorem tE56 : GE 56 72 := grow _ _ _ _ 56 71 (by decide +kernel) tE57
theorem tE55 : GE 55 73 := grow _ _ _ _ 55 72 (by decide +kernel) tE56
theorem tE54 : GE 54 74 := grow _ _ _ _ 54 73 (by decide +kernel) tE55
theorem tE53 : GE 53 75 := grow _ _ _ _ 53 74 (by decide +kernel) tE54
theorem tE52 : GE 52 76 := grow _ _ _ _ 52 75 (by decide +kernel) tE53
theorem tE51 : GE 51 77 := grow _ _ _ _ 51 76 (by decide +kernel) tE52
theorem tE50 : GE 50 78 := grow _ _ _ _ 50 77 (by decide +kernel) tE51
theorem tE49 : GE 49 79 := grow _ _ _ _ 49 78 (by decide +kernel) tE50
theorem tE48 : GE 48 80 := grow _ _ _ _ 48 79 (by decide +kernel) tE49
theorem tE47 : GE 47 81 := grow _ _ _ _ 47 80 (by decide +kernel) tE48
theorem tE46 : GE 46 82 := grow _ _ _ _ 46 81 (by decide +kernel) tE47
theorem tE45 : GE 45 83 := grow _ _ _ _ 45 82 (by decide +kernel) tE46
theorem tE44 : GE 44 84 := grow _ _ _ _ 44 83 (by decide +kernel) tE45
theorem tE43 : GE 43 85 := grow _ _ _ _ 43 84 (by decide +kernel) tE44
theorem tE42 : GE 42 86 := grow _ _ _ _ 42 85 (by decide +kernel) tE43
theorem tE41 : GE 41 87 := grow _ _ _ _ 41 86 (by decide +kernel) tE42
theorem tE40 : GE 40 88 := grow _ _ _ _ 40 87 (by decide +kernel) tE41
theorem tE39 : GE 39 89 := grow _ _ _ _ 39 88 (by decide +kernel) tE40
theorem tE38 : GE 38 90 := grow _ _ _ _ 38 89 (by decide +kernel) tE39
theorem tE37 : GE 37 91 := grow _ _ _ _ 37 90 (by decide +kernel) tE38
theorem tE36 : GE 36 92 := grow _ _ _ _ 36 91 (by decide +kernel) tE37
theorem tE35 : GE 35 93 := grow _ _ _ _ 35 92 (by decide +kernel) tE36
theorem tE34 : GE 34 94 := grow _ _ _ _ 34 93 (by decide +kernel) tE35
theorem tE33 : GE 33 95 := grow _ _ _ _ 33 94 (by decide +kernel) tE34
theorem tE32 : GE 32 96 := grow _ _ _ _ 32 95 (by decide +kernel) tE33
theorem tE31 : GE 31 97 := grow _ _ _ _ 31 96 (by decide +kernel) tE32
theorem tE30 : GE 30 98 := grow _ _ _ _ 30 97 (by decide +kernel) tE31
theorem tE29 : GE 29 99 := grow _ _ _ _ 29 98 (by decide +kernel) tE30
theorem tE28 : GE 28 100 := grow _ _ _ _ 28 99 (by decide +kernel) tE29
theorem tE27 : GE 27 101 := grow _ _ _ _ 27 100 (by decide +kernel) tE28
theorem tE26 : GE 26 102 := grow _ _ _ _ 26 101 (by decide +kernel) tE27
theorem tE25 : GE 25 103 := grow _ _ _ _ 25 102 (by decide +kernel) tE26
theorem tE24 : GE 24 104 := grow _ _ _ _ 24 103 (by decide +kernel) tE25
theorem tE23 : GE 23 105 := grow _ _ _ _ 23 104 (by decide +kernel) tE24
theorem tE22 : GE 22 106 := grow _ _ _ _ 22 105 (by decide +kernel) tE23
theorem tE21 : GE 21 107 := grow _ _ _ _ 21 106 (by decide +kernel) tE22
theorem tE20 : GE 20 108 := grow _ _ _ _ 20 107 (by decide +kernel) tE21
theorem tE19 : GE 19 109 := grow _ _ _ _ 19 108 (by decide +kernel) tE20
theorem tE18 : GE 18 110 := grow _ _ _ _ 18 109 (by decide +kernel) tE19
theorem tE17 : GE 17 111 := grow _ _ _ _ 17 110 (by decide +kernel) tE18
theorem tE16 : GE 16 112 := grow _ _ _ _ 16 111 (by decide +kernel) tE17
theorem tE15 : GE 15 113 := grow _ _ _ _ 15 112 (by decide +kernel) tE16
theorem tE14 : GE 14 114 := grow _ _ _ _ 14 113 (by decide +kernel) tE15
theorem tE13 : GE 13 115 := grow _ _ _ _ 13 114 (by decide +kernel) tE14
theorem tE12 : GE 12 116 := grow _ _ _ _ 12 115 (by decide +kernel) tE13
theorem tE11 : GE 11 117 := grow _ _ _ _ 11 116 (by decide +kernel) tE12
theorem tE10 : GE 10 118 := grow _ _ _ _ 10 117 (by decide +kernel) tE11
theorem tE9 : GE 9 119 := grow _ _ _ _ 9 118 (by decide +kernel) tE10
theorem tE8 : GE 8 120 := grow _ _ _ _ 8 119 (by decide +kernel) tE9
theorem tE7 : GE 7 121 := grow _ _ _ _ 7 120 (by decide +kernel) tE8
theorem tE6 : GE 6 122 := grow _ _ _ _ 6 121 (by decide +kernel) tE7
theorem tE5 : GE 5 123 := grow _ _ _ _ 5 122 (by decide +kernel) tE6
theorem tE4 : GE 4 124 := grow _ _ _ _ 4 123 (by decide +kernel) tE5
theorem tE3 : GE 3 125 := grow _ _ _ _ 3 124 (by decide +kernel) tE4
theorem tE2 : GE 2 126 := grow _ _ _ _ 2 125 (by decide +kernel) tE3
theorem tE1 : GE 1 127 := grow _ _ _ _ 1 126 (by decide +kernel) tE2
theorem tE0 : GE 0 128 := grow _ _ _ _ 0 127 (by decide +kernel) tE1
theorem hE : Holds 33554432 128 [m14,m9,m12,m8] rE := stage _ _ (by decide) _ _ _ _ hD tE0
#print axioms hE
def fF0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 1024) ||| (a <<< 1048576) ||| (b >>> 33554431) ||| (b >>> 33553408) ||| (b >>> 32505856)
def wF0 : Nat := (show Entry (keep (fF0 wE0 0)) from by
  dsimp only [fF0,wE0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wF1 : Nat := (show Entry (keep (fF0 wE1 wE0)) from by
  dsimp only [fF0,wE1,wE0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wF2 : Nat := (show Entry (keep (fF0 wE2 wE1)) from by
  dsimp only [fF0,wE2,wE1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wF32 : Nat := (show Entry (keep (wE0)) from by
  dsimp only [wE0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wF33 : Nat := (show Entry (keep (wE1)) from by
  dsimp only [wE1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wF34 : Nat := (show Entry (keep (wE2)) from by
  dsimp only [wE2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def rF : List Nat := [wF0,wF1,wF2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wF32,wF33,wF34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
abbrev GF := Segment 33554432 rE m10 rF
theorem tF128 : GF 128 0 := empty _ _ _ _ _
theorem tF127 : GF 127 1 := grow _ _ _ _ 127 0 (by decide +kernel) tF128
theorem tF126 : GF 126 2 := grow _ _ _ _ 126 1 (by decide +kernel) tF127
theorem tF125 : GF 125 3 := grow _ _ _ _ 125 2 (by decide +kernel) tF126
theorem tF124 : GF 124 4 := grow _ _ _ _ 124 3 (by decide +kernel) tF125
theorem tF123 : GF 123 5 := grow _ _ _ _ 123 4 (by decide +kernel) tF124
theorem tF122 : GF 122 6 := grow _ _ _ _ 122 5 (by decide +kernel) tF123
theorem tF121 : GF 121 7 := grow _ _ _ _ 121 6 (by decide +kernel) tF122
theorem tF120 : GF 120 8 := grow _ _ _ _ 120 7 (by decide +kernel) tF121
theorem tF119 : GF 119 9 := grow _ _ _ _ 119 8 (by decide +kernel) tF120
theorem tF118 : GF 118 10 := grow _ _ _ _ 118 9 (by decide +kernel) tF119
theorem tF117 : GF 117 11 := grow _ _ _ _ 117 10 (by decide +kernel) tF118
theorem tF116 : GF 116 12 := grow _ _ _ _ 116 11 (by decide +kernel) tF117
theorem tF115 : GF 115 13 := grow _ _ _ _ 115 12 (by decide +kernel) tF116
theorem tF114 : GF 114 14 := grow _ _ _ _ 114 13 (by decide +kernel) tF115
theorem tF113 : GF 113 15 := grow _ _ _ _ 113 14 (by decide +kernel) tF114
theorem tF112 : GF 112 16 := grow _ _ _ _ 112 15 (by decide +kernel) tF113
theorem tF111 : GF 111 17 := grow _ _ _ _ 111 16 (by decide +kernel) tF112
theorem tF110 : GF 110 18 := grow _ _ _ _ 110 17 (by decide +kernel) tF111
theorem tF109 : GF 109 19 := grow _ _ _ _ 109 18 (by decide +kernel) tF110
theorem tF108 : GF 108 20 := grow _ _ _ _ 108 19 (by decide +kernel) tF109
theorem tF107 : GF 107 21 := grow _ _ _ _ 107 20 (by decide +kernel) tF108
theorem tF106 : GF 106 22 := grow _ _ _ _ 106 21 (by decide +kernel) tF107
theorem tF105 : GF 105 23 := grow _ _ _ _ 105 22 (by decide +kernel) tF106
theorem tF104 : GF 104 24 := grow _ _ _ _ 104 23 (by decide +kernel) tF105
theorem tF103 : GF 103 25 := grow _ _ _ _ 103 24 (by decide +kernel) tF104
theorem tF102 : GF 102 26 := grow _ _ _ _ 102 25 (by decide +kernel) tF103
theorem tF101 : GF 101 27 := grow _ _ _ _ 101 26 (by decide +kernel) tF102
theorem tF100 : GF 100 28 := grow _ _ _ _ 100 27 (by decide +kernel) tF101
theorem tF99 : GF 99 29 := grow _ _ _ _ 99 28 (by decide +kernel) tF100
theorem tF98 : GF 98 30 := grow _ _ _ _ 98 29 (by decide +kernel) tF99
theorem tF97 : GF 97 31 := grow _ _ _ _ 97 30 (by decide +kernel) tF98
theorem tF96 : GF 96 32 := grow _ _ _ _ 96 31 (by decide +kernel) tF97
theorem tF95 : GF 95 33 := grow _ _ _ _ 95 32 (by decide +kernel) tF96
theorem tF94 : GF 94 34 := grow _ _ _ _ 94 33 (by decide +kernel) tF95
theorem tF93 : GF 93 35 := grow _ _ _ _ 93 34 (by decide +kernel) tF94
theorem tF92 : GF 92 36 := grow _ _ _ _ 92 35 (by decide +kernel) tF93
theorem tF91 : GF 91 37 := grow _ _ _ _ 91 36 (by decide +kernel) tF92
theorem tF90 : GF 90 38 := grow _ _ _ _ 90 37 (by decide +kernel) tF91
theorem tF89 : GF 89 39 := grow _ _ _ _ 89 38 (by decide +kernel) tF90
theorem tF88 : GF 88 40 := grow _ _ _ _ 88 39 (by decide +kernel) tF89
theorem tF87 : GF 87 41 := grow _ _ _ _ 87 40 (by decide +kernel) tF88
theorem tF86 : GF 86 42 := grow _ _ _ _ 86 41 (by decide +kernel) tF87
theorem tF85 : GF 85 43 := grow _ _ _ _ 85 42 (by decide +kernel) tF86
theorem tF84 : GF 84 44 := grow _ _ _ _ 84 43 (by decide +kernel) tF85
theorem tF83 : GF 83 45 := grow _ _ _ _ 83 44 (by decide +kernel) tF84
theorem tF82 : GF 82 46 := grow _ _ _ _ 82 45 (by decide +kernel) tF83
theorem tF81 : GF 81 47 := grow _ _ _ _ 81 46 (by decide +kernel) tF82
theorem tF80 : GF 80 48 := grow _ _ _ _ 80 47 (by decide +kernel) tF81
theorem tF79 : GF 79 49 := grow _ _ _ _ 79 48 (by decide +kernel) tF80
theorem tF78 : GF 78 50 := grow _ _ _ _ 78 49 (by decide +kernel) tF79
theorem tF77 : GF 77 51 := grow _ _ _ _ 77 50 (by decide +kernel) tF78
theorem tF76 : GF 76 52 := grow _ _ _ _ 76 51 (by decide +kernel) tF77
theorem tF75 : GF 75 53 := grow _ _ _ _ 75 52 (by decide +kernel) tF76
theorem tF74 : GF 74 54 := grow _ _ _ _ 74 53 (by decide +kernel) tF75
theorem tF73 : GF 73 55 := grow _ _ _ _ 73 54 (by decide +kernel) tF74
theorem tF72 : GF 72 56 := grow _ _ _ _ 72 55 (by decide +kernel) tF73
theorem tF71 : GF 71 57 := grow _ _ _ _ 71 56 (by decide +kernel) tF72
theorem tF70 : GF 70 58 := grow _ _ _ _ 70 57 (by decide +kernel) tF71
theorem tF69 : GF 69 59 := grow _ _ _ _ 69 58 (by decide +kernel) tF70
theorem tF68 : GF 68 60 := grow _ _ _ _ 68 59 (by decide +kernel) tF69
theorem tF67 : GF 67 61 := grow _ _ _ _ 67 60 (by decide +kernel) tF68
theorem tF66 : GF 66 62 := grow _ _ _ _ 66 61 (by decide +kernel) tF67
theorem tF65 : GF 65 63 := grow _ _ _ _ 65 62 (by decide +kernel) tF66
theorem tF64 : GF 64 64 := grow _ _ _ _ 64 63 (by decide +kernel) tF65
theorem tF63 : GF 63 65 := grow _ _ _ _ 63 64 (by decide +kernel) tF64
theorem tF62 : GF 62 66 := grow _ _ _ _ 62 65 (by decide +kernel) tF63
theorem tF61 : GF 61 67 := grow _ _ _ _ 61 66 (by decide +kernel) tF62
theorem tF60 : GF 60 68 := grow _ _ _ _ 60 67 (by decide +kernel) tF61
theorem tF59 : GF 59 69 := grow _ _ _ _ 59 68 (by decide +kernel) tF60
theorem tF58 : GF 58 70 := grow _ _ _ _ 58 69 (by decide +kernel) tF59
theorem tF57 : GF 57 71 := grow _ _ _ _ 57 70 (by decide +kernel) tF58
theorem tF56 : GF 56 72 := grow _ _ _ _ 56 71 (by decide +kernel) tF57
theorem tF55 : GF 55 73 := grow _ _ _ _ 55 72 (by decide +kernel) tF56
theorem tF54 : GF 54 74 := grow _ _ _ _ 54 73 (by decide +kernel) tF55
theorem tF53 : GF 53 75 := grow _ _ _ _ 53 74 (by decide +kernel) tF54
theorem tF52 : GF 52 76 := grow _ _ _ _ 52 75 (by decide +kernel) tF53
theorem tF51 : GF 51 77 := grow _ _ _ _ 51 76 (by decide +kernel) tF52
theorem tF50 : GF 50 78 := grow _ _ _ _ 50 77 (by decide +kernel) tF51
theorem tF49 : GF 49 79 := grow _ _ _ _ 49 78 (by decide +kernel) tF50
theorem tF48 : GF 48 80 := grow _ _ _ _ 48 79 (by decide +kernel) tF49
theorem tF47 : GF 47 81 := grow _ _ _ _ 47 80 (by decide +kernel) tF48
theorem tF46 : GF 46 82 := grow _ _ _ _ 46 81 (by decide +kernel) tF47
theorem tF45 : GF 45 83 := grow _ _ _ _ 45 82 (by decide +kernel) tF46
theorem tF44 : GF 44 84 := grow _ _ _ _ 44 83 (by decide +kernel) tF45
theorem tF43 : GF 43 85 := grow _ _ _ _ 43 84 (by decide +kernel) tF44
theorem tF42 : GF 42 86 := grow _ _ _ _ 42 85 (by decide +kernel) tF43
theorem tF41 : GF 41 87 := grow _ _ _ _ 41 86 (by decide +kernel) tF42
theorem tF40 : GF 40 88 := grow _ _ _ _ 40 87 (by decide +kernel) tF41
theorem tF39 : GF 39 89 := grow _ _ _ _ 39 88 (by decide +kernel) tF40
theorem tF38 : GF 38 90 := grow _ _ _ _ 38 89 (by decide +kernel) tF39
theorem tF37 : GF 37 91 := grow _ _ _ _ 37 90 (by decide +kernel) tF38
theorem tF36 : GF 36 92 := grow _ _ _ _ 36 91 (by decide +kernel) tF37
theorem tF35 : GF 35 93 := grow _ _ _ _ 35 92 (by decide +kernel) tF36
theorem tF34 : GF 34 94 := grow _ _ _ _ 34 93 (by decide +kernel) tF35
theorem tF33 : GF 33 95 := grow _ _ _ _ 33 94 (by decide +kernel) tF34
theorem tF32 : GF 32 96 := grow _ _ _ _ 32 95 (by decide +kernel) tF33
theorem tF31 : GF 31 97 := grow _ _ _ _ 31 96 (by decide +kernel) tF32
theorem tF30 : GF 30 98 := grow _ _ _ _ 30 97 (by decide +kernel) tF31
theorem tF29 : GF 29 99 := grow _ _ _ _ 29 98 (by decide +kernel) tF30
theorem tF28 : GF 28 100 := grow _ _ _ _ 28 99 (by decide +kernel) tF29
theorem tF27 : GF 27 101 := grow _ _ _ _ 27 100 (by decide +kernel) tF28
theorem tF26 : GF 26 102 := grow _ _ _ _ 26 101 (by decide +kernel) tF27
theorem tF25 : GF 25 103 := grow _ _ _ _ 25 102 (by decide +kernel) tF26
theorem tF24 : GF 24 104 := grow _ _ _ _ 24 103 (by decide +kernel) tF25
theorem tF23 : GF 23 105 := grow _ _ _ _ 23 104 (by decide +kernel) tF24
theorem tF22 : GF 22 106 := grow _ _ _ _ 22 105 (by decide +kernel) tF23
theorem tF21 : GF 21 107 := grow _ _ _ _ 21 106 (by decide +kernel) tF22
theorem tF20 : GF 20 108 := grow _ _ _ _ 20 107 (by decide +kernel) tF21
theorem tF19 : GF 19 109 := grow _ _ _ _ 19 108 (by decide +kernel) tF20
theorem tF18 : GF 18 110 := grow _ _ _ _ 18 109 (by decide +kernel) tF19
theorem tF17 : GF 17 111 := grow _ _ _ _ 17 110 (by decide +kernel) tF18
theorem tF16 : GF 16 112 := grow _ _ _ _ 16 111 (by decide +kernel) tF17
theorem tF15 : GF 15 113 := grow _ _ _ _ 15 112 (by decide +kernel) tF16
theorem tF14 : GF 14 114 := grow _ _ _ _ 14 113 (by decide +kernel) tF15
theorem tF13 : GF 13 115 := grow _ _ _ _ 13 114 (by decide +kernel) tF14
theorem tF12 : GF 12 116 := grow _ _ _ _ 12 115 (by decide +kernel) tF13
theorem tF11 : GF 11 117 := grow _ _ _ _ 11 116 (by decide +kernel) tF12
theorem tF10 : GF 10 118 := grow _ _ _ _ 10 117 (by decide +kernel) tF11
theorem tF9 : GF 9 119 := grow _ _ _ _ 9 118 (by decide +kernel) tF10
theorem tF8 : GF 8 120 := grow _ _ _ _ 8 119 (by decide +kernel) tF9
theorem tF7 : GF 7 121 := grow _ _ _ _ 7 120 (by decide +kernel) tF8
theorem tF6 : GF 6 122 := grow _ _ _ _ 6 121 (by decide +kernel) tF7
theorem tF5 : GF 5 123 := grow _ _ _ _ 5 122 (by decide +kernel) tF6
theorem tF4 : GF 4 124 := grow _ _ _ _ 4 123 (by decide +kernel) tF5
theorem tF3 : GF 3 125 := grow _ _ _ _ 3 124 (by decide +kernel) tF4
theorem tF2 : GF 2 126 := grow _ _ _ _ 2 125 (by decide +kernel) tF3
theorem tF1 : GF 1 127 := grow _ _ _ _ 1 126 (by decide +kernel) tF2
theorem tF0 : GF 0 128 := grow _ _ _ _ 0 127 (by decide +kernel) tF1
theorem hF : Holds 33554432 128 [m10,m14,m9,m12,m8] rF := stage _ _ (by decide) _ _ _ _ hE tF0
#print axioms hF
def fG0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 64) ||| (a <<< 4096) ||| (a <<< 262144) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554368) ||| (b >>> 33550336) ||| (b >>> 33292288) ||| (b >>> 16777216)
def wG0 : Nat := (show Entry (keep (fG0 wF0 0)) from by
  dsimp only [fG0,wF0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wG1 : Nat := (show Entry (keep (fG0 wF1 wF0)) from by
  dsimp only [fG0,wF1,wF0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wG2 : Nat := (show Entry (keep (fG0 wF2 wF1)) from by
  dsimp only [fG0,wF2,wF1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wG32 : Nat := (show Entry (keep (fG0 wF32 0 ||| wF0)) from by
  dsimp only [fG0,wF32,wF0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wG33 : Nat := (show Entry (keep (fG0 wF33 wF32 ||| wF1)) from by
  dsimp only [fG0,wF33,wF32,wF1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wG34 : Nat := (show Entry (keep (fG0 wF34 wF33 ||| wF2)) from by
  dsimp only [fG0,wF34,wF33,wF2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wG64 : Nat := (show Entry (keep (wF32)) from by
  dsimp only [wF32,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wG65 : Nat := (show Entry (keep (wF33)) from by
  dsimp only [wF33,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wG66 : Nat := (show Entry (keep (wF34)) from by
  dsimp only [wF34,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def rG : List Nat := [wG0,wG1,wG2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wG32,wG33,wG34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wG64,wG65,wG66,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
abbrev GG := Segment 33554432 rF m6 rG
theorem tG128 : GG 128 0 := empty _ _ _ _ _
theorem tG127 : GG 127 1 := grow _ _ _ _ 127 0 (by decide +kernel) tG128
theorem tG126 : GG 126 2 := grow _ _ _ _ 126 1 (by decide +kernel) tG127
theorem tG125 : GG 125 3 := grow _ _ _ _ 125 2 (by decide +kernel) tG126
theorem tG124 : GG 124 4 := grow _ _ _ _ 124 3 (by decide +kernel) tG125
theorem tG123 : GG 123 5 := grow _ _ _ _ 123 4 (by decide +kernel) tG124
theorem tG122 : GG 122 6 := grow _ _ _ _ 122 5 (by decide +kernel) tG123
theorem tG121 : GG 121 7 := grow _ _ _ _ 121 6 (by decide +kernel) tG122
theorem tG120 : GG 120 8 := grow _ _ _ _ 120 7 (by decide +kernel) tG121
theorem tG119 : GG 119 9 := grow _ _ _ _ 119 8 (by decide +kernel) tG120
theorem tG118 : GG 118 10 := grow _ _ _ _ 118 9 (by decide +kernel) tG119
theorem tG117 : GG 117 11 := grow _ _ _ _ 117 10 (by decide +kernel) tG118
theorem tG116 : GG 116 12 := grow _ _ _ _ 116 11 (by decide +kernel) tG117
theorem tG115 : GG 115 13 := grow _ _ _ _ 115 12 (by decide +kernel) tG116
theorem tG114 : GG 114 14 := grow _ _ _ _ 114 13 (by decide +kernel) tG115
theorem tG113 : GG 113 15 := grow _ _ _ _ 113 14 (by decide +kernel) tG114
theorem tG112 : GG 112 16 := grow _ _ _ _ 112 15 (by decide +kernel) tG113
theorem tG111 : GG 111 17 := grow _ _ _ _ 111 16 (by decide +kernel) tG112
theorem tG110 : GG 110 18 := grow _ _ _ _ 110 17 (by decide +kernel) tG111
theorem tG109 : GG 109 19 := grow _ _ _ _ 109 18 (by decide +kernel) tG110
theorem tG108 : GG 108 20 := grow _ _ _ _ 108 19 (by decide +kernel) tG109
theorem tG107 : GG 107 21 := grow _ _ _ _ 107 20 (by decide +kernel) tG108
theorem tG106 : GG 106 22 := grow _ _ _ _ 106 21 (by decide +kernel) tG107
theorem tG105 : GG 105 23 := grow _ _ _ _ 105 22 (by decide +kernel) tG106
theorem tG104 : GG 104 24 := grow _ _ _ _ 104 23 (by decide +kernel) tG105
theorem tG103 : GG 103 25 := grow _ _ _ _ 103 24 (by decide +kernel) tG104
theorem tG102 : GG 102 26 := grow _ _ _ _ 102 25 (by decide +kernel) tG103
theorem tG101 : GG 101 27 := grow _ _ _ _ 101 26 (by decide +kernel) tG102
theorem tG100 : GG 100 28 := grow _ _ _ _ 100 27 (by decide +kernel) tG101
theorem tG99 : GG 99 29 := grow _ _ _ _ 99 28 (by decide +kernel) tG100
theorem tG98 : GG 98 30 := grow _ _ _ _ 98 29 (by decide +kernel) tG99
theorem tG97 : GG 97 31 := grow _ _ _ _ 97 30 (by decide +kernel) tG98
theorem tG96 : GG 96 32 := grow _ _ _ _ 96 31 (by decide +kernel) tG97
theorem tG95 : GG 95 33 := grow _ _ _ _ 95 32 (by decide +kernel) tG96
theorem tG94 : GG 94 34 := grow _ _ _ _ 94 33 (by decide +kernel) tG95
theorem tG93 : GG 93 35 := grow _ _ _ _ 93 34 (by decide +kernel) tG94
theorem tG92 : GG 92 36 := grow _ _ _ _ 92 35 (by decide +kernel) tG93
theorem tG91 : GG 91 37 := grow _ _ _ _ 91 36 (by decide +kernel) tG92
theorem tG90 : GG 90 38 := grow _ _ _ _ 90 37 (by decide +kernel) tG91
theorem tG89 : GG 89 39 := grow _ _ _ _ 89 38 (by decide +kernel) tG90
theorem tG88 : GG 88 40 := grow _ _ _ _ 88 39 (by decide +kernel) tG89
theorem tG87 : GG 87 41 := grow _ _ _ _ 87 40 (by decide +kernel) tG88
theorem tG86 : GG 86 42 := grow _ _ _ _ 86 41 (by decide +kernel) tG87
theorem tG85 : GG 85 43 := grow _ _ _ _ 85 42 (by decide +kernel) tG86
theorem tG84 : GG 84 44 := grow _ _ _ _ 84 43 (by decide +kernel) tG85
theorem tG83 : GG 83 45 := grow _ _ _ _ 83 44 (by decide +kernel) tG84
theorem tG82 : GG 82 46 := grow _ _ _ _ 82 45 (by decide +kernel) tG83
theorem tG81 : GG 81 47 := grow _ _ _ _ 81 46 (by decide +kernel) tG82
theorem tG80 : GG 80 48 := grow _ _ _ _ 80 47 (by decide +kernel) tG81
theorem tG79 : GG 79 49 := grow _ _ _ _ 79 48 (by decide +kernel) tG80
theorem tG78 : GG 78 50 := grow _ _ _ _ 78 49 (by decide +kernel) tG79
theorem tG77 : GG 77 51 := grow _ _ _ _ 77 50 (by decide +kernel) tG78
theorem tG76 : GG 76 52 := grow _ _ _ _ 76 51 (by decide +kernel) tG77
theorem tG75 : GG 75 53 := grow _ _ _ _ 75 52 (by decide +kernel) tG76
theorem tG74 : GG 74 54 := grow _ _ _ _ 74 53 (by decide +kernel) tG75
theorem tG73 : GG 73 55 := grow _ _ _ _ 73 54 (by decide +kernel) tG74
theorem tG72 : GG 72 56 := grow _ _ _ _ 72 55 (by decide +kernel) tG73
theorem tG71 : GG 71 57 := grow _ _ _ _ 71 56 (by decide +kernel) tG72
theorem tG70 : GG 70 58 := grow _ _ _ _ 70 57 (by decide +kernel) tG71
theorem tG69 : GG 69 59 := grow _ _ _ _ 69 58 (by decide +kernel) tG70
theorem tG68 : GG 68 60 := grow _ _ _ _ 68 59 (by decide +kernel) tG69
theorem tG67 : GG 67 61 := grow _ _ _ _ 67 60 (by decide +kernel) tG68
theorem tG66 : GG 66 62 := grow _ _ _ _ 66 61 (by decide +kernel) tG67
theorem tG65 : GG 65 63 := grow _ _ _ _ 65 62 (by decide +kernel) tG66
theorem tG64 : GG 64 64 := grow _ _ _ _ 64 63 (by decide +kernel) tG65
theorem tG63 : GG 63 65 := grow _ _ _ _ 63 64 (by decide +kernel) tG64
theorem tG62 : GG 62 66 := grow _ _ _ _ 62 65 (by decide +kernel) tG63
theorem tG61 : GG 61 67 := grow _ _ _ _ 61 66 (by decide +kernel) tG62
theorem tG60 : GG 60 68 := grow _ _ _ _ 60 67 (by decide +kernel) tG61
theorem tG59 : GG 59 69 := grow _ _ _ _ 59 68 (by decide +kernel) tG60
theorem tG58 : GG 58 70 := grow _ _ _ _ 58 69 (by decide +kernel) tG59
theorem tG57 : GG 57 71 := grow _ _ _ _ 57 70 (by decide +kernel) tG58
theorem tG56 : GG 56 72 := grow _ _ _ _ 56 71 (by decide +kernel) tG57
theorem tG55 : GG 55 73 := grow _ _ _ _ 55 72 (by decide +kernel) tG56
theorem tG54 : GG 54 74 := grow _ _ _ _ 54 73 (by decide +kernel) tG55
theorem tG53 : GG 53 75 := grow _ _ _ _ 53 74 (by decide +kernel) tG54
theorem tG52 : GG 52 76 := grow _ _ _ _ 52 75 (by decide +kernel) tG53
theorem tG51 : GG 51 77 := grow _ _ _ _ 51 76 (by decide +kernel) tG52
theorem tG50 : GG 50 78 := grow _ _ _ _ 50 77 (by decide +kernel) tG51
theorem tG49 : GG 49 79 := grow _ _ _ _ 49 78 (by decide +kernel) tG50
theorem tG48 : GG 48 80 := grow _ _ _ _ 48 79 (by decide +kernel) tG49
theorem tG47 : GG 47 81 := grow _ _ _ _ 47 80 (by decide +kernel) tG48
theorem tG46 : GG 46 82 := grow _ _ _ _ 46 81 (by decide +kernel) tG47
theorem tG45 : GG 45 83 := grow _ _ _ _ 45 82 (by decide +kernel) tG46
theorem tG44 : GG 44 84 := grow _ _ _ _ 44 83 (by decide +kernel) tG45
theorem tG43 : GG 43 85 := grow _ _ _ _ 43 84 (by decide +kernel) tG44
theorem tG42 : GG 42 86 := grow _ _ _ _ 42 85 (by decide +kernel) tG43
theorem tG41 : GG 41 87 := grow _ _ _ _ 41 86 (by decide +kernel) tG42
theorem tG40 : GG 40 88 := grow _ _ _ _ 40 87 (by decide +kernel) tG41
theorem tG39 : GG 39 89 := grow _ _ _ _ 39 88 (by decide +kernel) tG40
theorem tG38 : GG 38 90 := grow _ _ _ _ 38 89 (by decide +kernel) tG39
theorem tG37 : GG 37 91 := grow _ _ _ _ 37 90 (by decide +kernel) tG38
theorem tG36 : GG 36 92 := grow _ _ _ _ 36 91 (by decide +kernel) tG37
theorem tG35 : GG 35 93 := grow _ _ _ _ 35 92 (by decide +kernel) tG36
theorem tG34 : GG 34 94 := grow _ _ _ _ 34 93 (by decide +kernel) tG35
theorem tG33 : GG 33 95 := grow _ _ _ _ 33 94 (by decide +kernel) tG34
theorem tG32 : GG 32 96 := grow _ _ _ _ 32 95 (by decide +kernel) tG33
theorem tG31 : GG 31 97 := grow _ _ _ _ 31 96 (by decide +kernel) tG32
theorem tG30 : GG 30 98 := grow _ _ _ _ 30 97 (by decide +kernel) tG31
theorem tG29 : GG 29 99 := grow _ _ _ _ 29 98 (by decide +kernel) tG30
theorem tG28 : GG 28 100 := grow _ _ _ _ 28 99 (by decide +kernel) tG29
theorem tG27 : GG 27 101 := grow _ _ _ _ 27 100 (by decide +kernel) tG28
theorem tG26 : GG 26 102 := grow _ _ _ _ 26 101 (by decide +kernel) tG27
theorem tG25 : GG 25 103 := grow _ _ _ _ 25 102 (by decide +kernel) tG26
theorem tG24 : GG 24 104 := grow _ _ _ _ 24 103 (by decide +kernel) tG25
theorem tG23 : GG 23 105 := grow _ _ _ _ 23 104 (by decide +kernel) tG24
theorem tG22 : GG 22 106 := grow _ _ _ _ 22 105 (by decide +kernel) tG23
theorem tG21 : GG 21 107 := grow _ _ _ _ 21 106 (by decide +kernel) tG22
theorem tG20 : GG 20 108 := grow _ _ _ _ 20 107 (by decide +kernel) tG21
theorem tG19 : GG 19 109 := grow _ _ _ _ 19 108 (by decide +kernel) tG20
theorem tG18 : GG 18 110 := grow _ _ _ _ 18 109 (by decide +kernel) tG19
theorem tG17 : GG 17 111 := grow _ _ _ _ 17 110 (by decide +kernel) tG18
theorem tG16 : GG 16 112 := grow _ _ _ _ 16 111 (by decide +kernel) tG17
theorem tG15 : GG 15 113 := grow _ _ _ _ 15 112 (by decide +kernel) tG16
theorem tG14 : GG 14 114 := grow _ _ _ _ 14 113 (by decide +kernel) tG15
theorem tG13 : GG 13 115 := grow _ _ _ _ 13 114 (by decide +kernel) tG14
theorem tG12 : GG 12 116 := grow _ _ _ _ 12 115 (by decide +kernel) tG13
theorem tG11 : GG 11 117 := grow _ _ _ _ 11 116 (by decide +kernel) tG12
theorem tG10 : GG 10 118 := grow _ _ _ _ 10 117 (by decide +kernel) tG11
theorem tG9 : GG 9 119 := grow _ _ _ _ 9 118 (by decide +kernel) tG10
theorem tG8 : GG 8 120 := grow _ _ _ _ 8 119 (by decide +kernel) tG9
theorem tG7 : GG 7 121 := grow _ _ _ _ 7 120 (by decide +kernel) tG8
theorem tG6 : GG 6 122 := grow _ _ _ _ 6 121 (by decide +kernel) tG7
theorem tG5 : GG 5 123 := grow _ _ _ _ 5 122 (by decide +kernel) tG6
theorem tG4 : GG 4 124 := grow _ _ _ _ 4 123 (by decide +kernel) tG5
theorem tG3 : GG 3 125 := grow _ _ _ _ 3 124 (by decide +kernel) tG4
theorem tG2 : GG 2 126 := grow _ _ _ _ 2 125 (by decide +kernel) tG3
theorem tG1 : GG 1 127 := grow _ _ _ _ 1 126 (by decide +kernel) tG2
theorem tG0 : GG 0 128 := grow _ _ _ _ 0 127 (by decide +kernel) tG1
theorem hG : Holds 33554432 128 [m6,m10,m14,m9,m12,m8] rG := stage _ _ (by decide) _ _ _ _ hF tG0
#print axioms hG
def fH0 (a b : Nat) := a ||| (a <<< 8) ||| (a <<< 1024) ||| (a <<< 131072) ||| (a <<< 16777216) ||| (b >>> 33554424) ||| (b >>> 33553408) ||| (b >>> 33423360) ||| (b >>> 16777216)
def wH0 : Nat := (show Entry (keep (fH0 wG0 0)) from by
  dsimp only [fH0,wG0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wH1 : Nat := (show Entry (keep (fH0 wG1 wG0)) from by
  dsimp only [fH0,wG1,wG0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wH2 : Nat := (show Entry (keep (fH0 wG2 wG1)) from by
  dsimp only [fH0,wG2,wG1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wH3 : Nat := (show Entry (keep (fH0 0 wG2)) from by
  dsimp only [fH0,wG2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wH32 : Nat := (show Entry (keep (fH0 wG32 0)) from by
  dsimp only [fH0,wG32,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wH33 : Nat := (show Entry (keep (fH0 wG33 wG32)) from by
  dsimp only [fH0,wG33,wG32,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wH34 : Nat := (show Entry (keep (fH0 wG34 wG33)) from by
  dsimp only [fH0,wG34,wG33,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wH35 : Nat := (show Entry (keep (fH0 0 wG34)) from by
  dsimp only [fH0,wG34,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wH64 : Nat := (show Entry (keep (fH0 wG64 0 ||| wG0)) from by
  dsimp only [fH0,wG64,wG0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wH65 : Nat := (show Entry (keep (fH0 wG65 wG64 ||| wG1)) from by
  dsimp only [fH0,wG65,wG64,wG1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wH66 : Nat := (show Entry (keep (fH0 wG66 wG65 ||| wG2)) from by
  dsimp only [fH0,wG66,wG65,wG2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wH96 : Nat := (show Entry (keep (wG32)) from by
  dsimp only [wG32,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wH97 : Nat := (show Entry (keep (wG33)) from by
  dsimp only [wG33,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wH98 : Nat := (show Entry (keep (wG34)) from by
  dsimp only [wG34,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def rH : List Nat := [wH0,wH1,wH2,wH3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wH32,wH33,wH34,wH35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wH64,wH65,wH66,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wH96,wH97,wH98,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
abbrev GH := Segment 33554432 rG m7 rH
theorem tH128 : GH 128 0 := empty _ _ _ _ _
theorem tH127 : GH 127 1 := grow _ _ _ _ 127 0 (by decide +kernel) tH128
theorem tH126 : GH 126 2 := grow _ _ _ _ 126 1 (by decide +kernel) tH127
theorem tH125 : GH 125 3 := grow _ _ _ _ 125 2 (by decide +kernel) tH126
theorem tH124 : GH 124 4 := grow _ _ _ _ 124 3 (by decide +kernel) tH125
theorem tH123 : GH 123 5 := grow _ _ _ _ 123 4 (by decide +kernel) tH124
theorem tH122 : GH 122 6 := grow _ _ _ _ 122 5 (by decide +kernel) tH123
theorem tH121 : GH 121 7 := grow _ _ _ _ 121 6 (by decide +kernel) tH122
theorem tH120 : GH 120 8 := grow _ _ _ _ 120 7 (by decide +kernel) tH121
theorem tH119 : GH 119 9 := grow _ _ _ _ 119 8 (by decide +kernel) tH120
theorem tH118 : GH 118 10 := grow _ _ _ _ 118 9 (by decide +kernel) tH119
theorem tH117 : GH 117 11 := grow _ _ _ _ 117 10 (by decide +kernel) tH118
theorem tH116 : GH 116 12 := grow _ _ _ _ 116 11 (by decide +kernel) tH117
theorem tH115 : GH 115 13 := grow _ _ _ _ 115 12 (by decide +kernel) tH116
theorem tH114 : GH 114 14 := grow _ _ _ _ 114 13 (by decide +kernel) tH115
theorem tH113 : GH 113 15 := grow _ _ _ _ 113 14 (by decide +kernel) tH114
theorem tH112 : GH 112 16 := grow _ _ _ _ 112 15 (by decide +kernel) tH113
theorem tH111 : GH 111 17 := grow _ _ _ _ 111 16 (by decide +kernel) tH112
theorem tH110 : GH 110 18 := grow _ _ _ _ 110 17 (by decide +kernel) tH111
theorem tH109 : GH 109 19 := grow _ _ _ _ 109 18 (by decide +kernel) tH110
theorem tH108 : GH 108 20 := grow _ _ _ _ 108 19 (by decide +kernel) tH109
theorem tH107 : GH 107 21 := grow _ _ _ _ 107 20 (by decide +kernel) tH108
theorem tH106 : GH 106 22 := grow _ _ _ _ 106 21 (by decide +kernel) tH107
theorem tH105 : GH 105 23 := grow _ _ _ _ 105 22 (by decide +kernel) tH106
theorem tH104 : GH 104 24 := grow _ _ _ _ 104 23 (by decide +kernel) tH105
theorem tH103 : GH 103 25 := grow _ _ _ _ 103 24 (by decide +kernel) tH104
theorem tH102 : GH 102 26 := grow _ _ _ _ 102 25 (by decide +kernel) tH103
theorem tH101 : GH 101 27 := grow _ _ _ _ 101 26 (by decide +kernel) tH102
theorem tH100 : GH 100 28 := grow _ _ _ _ 100 27 (by decide +kernel) tH101
theorem tH99 : GH 99 29 := grow _ _ _ _ 99 28 (by decide +kernel) tH100
theorem tH98 : GH 98 30 := grow _ _ _ _ 98 29 (by decide +kernel) tH99
theorem tH97 : GH 97 31 := grow _ _ _ _ 97 30 (by decide +kernel) tH98
theorem tH96 : GH 96 32 := grow _ _ _ _ 96 31 (by decide +kernel) tH97
theorem tH95 : GH 95 33 := grow _ _ _ _ 95 32 (by decide +kernel) tH96
theorem tH94 : GH 94 34 := grow _ _ _ _ 94 33 (by decide +kernel) tH95
theorem tH93 : GH 93 35 := grow _ _ _ _ 93 34 (by decide +kernel) tH94
theorem tH92 : GH 92 36 := grow _ _ _ _ 92 35 (by decide +kernel) tH93
theorem tH91 : GH 91 37 := grow _ _ _ _ 91 36 (by decide +kernel) tH92
theorem tH90 : GH 90 38 := grow _ _ _ _ 90 37 (by decide +kernel) tH91
theorem tH89 : GH 89 39 := grow _ _ _ _ 89 38 (by decide +kernel) tH90
theorem tH88 : GH 88 40 := grow _ _ _ _ 88 39 (by decide +kernel) tH89
theorem tH87 : GH 87 41 := grow _ _ _ _ 87 40 (by decide +kernel) tH88
theorem tH86 : GH 86 42 := grow _ _ _ _ 86 41 (by decide +kernel) tH87
theorem tH85 : GH 85 43 := grow _ _ _ _ 85 42 (by decide +kernel) tH86
theorem tH84 : GH 84 44 := grow _ _ _ _ 84 43 (by decide +kernel) tH85
theorem tH83 : GH 83 45 := grow _ _ _ _ 83 44 (by decide +kernel) tH84
theorem tH82 : GH 82 46 := grow _ _ _ _ 82 45 (by decide +kernel) tH83
theorem tH81 : GH 81 47 := grow _ _ _ _ 81 46 (by decide +kernel) tH82
theorem tH80 : GH 80 48 := grow _ _ _ _ 80 47 (by decide +kernel) tH81
theorem tH79 : GH 79 49 := grow _ _ _ _ 79 48 (by decide +kernel) tH80
theorem tH78 : GH 78 50 := grow _ _ _ _ 78 49 (by decide +kernel) tH79
theorem tH77 : GH 77 51 := grow _ _ _ _ 77 50 (by decide +kernel) tH78
theorem tH76 : GH 76 52 := grow _ _ _ _ 76 51 (by decide +kernel) tH77
theorem tH75 : GH 75 53 := grow _ _ _ _ 75 52 (by decide +kernel) tH76
theorem tH74 : GH 74 54 := grow _ _ _ _ 74 53 (by decide +kernel) tH75
theorem tH73 : GH 73 55 := grow _ _ _ _ 73 54 (by decide +kernel) tH74
theorem tH72 : GH 72 56 := grow _ _ _ _ 72 55 (by decide +kernel) tH73
theorem tH71 : GH 71 57 := grow _ _ _ _ 71 56 (by decide +kernel) tH72
theorem tH70 : GH 70 58 := grow _ _ _ _ 70 57 (by decide +kernel) tH71
theorem tH69 : GH 69 59 := grow _ _ _ _ 69 58 (by decide +kernel) tH70
theorem tH68 : GH 68 60 := grow _ _ _ _ 68 59 (by decide +kernel) tH69
theorem tH67 : GH 67 61 := grow _ _ _ _ 67 60 (by decide +kernel) tH68
theorem tH66 : GH 66 62 := grow _ _ _ _ 66 61 (by decide +kernel) tH67
theorem tH65 : GH 65 63 := grow _ _ _ _ 65 62 (by decide +kernel) tH66
theorem tH64 : GH 64 64 := grow _ _ _ _ 64 63 (by decide +kernel) tH65
theorem tH63 : GH 63 65 := grow _ _ _ _ 63 64 (by decide +kernel) tH64
theorem tH62 : GH 62 66 := grow _ _ _ _ 62 65 (by decide +kernel) tH63
theorem tH61 : GH 61 67 := grow _ _ _ _ 61 66 (by decide +kernel) tH62
theorem tH60 : GH 60 68 := grow _ _ _ _ 60 67 (by decide +kernel) tH61
theorem tH59 : GH 59 69 := grow _ _ _ _ 59 68 (by decide +kernel) tH60
theorem tH58 : GH 58 70 := grow _ _ _ _ 58 69 (by decide +kernel) tH59
theorem tH57 : GH 57 71 := grow _ _ _ _ 57 70 (by decide +kernel) tH58
theorem tH56 : GH 56 72 := grow _ _ _ _ 56 71 (by decide +kernel) tH57
theorem tH55 : GH 55 73 := grow _ _ _ _ 55 72 (by decide +kernel) tH56
theorem tH54 : GH 54 74 := grow _ _ _ _ 54 73 (by decide +kernel) tH55
theorem tH53 : GH 53 75 := grow _ _ _ _ 53 74 (by decide +kernel) tH54
theorem tH52 : GH 52 76 := grow _ _ _ _ 52 75 (by decide +kernel) tH53
theorem tH51 : GH 51 77 := grow _ _ _ _ 51 76 (by decide +kernel) tH52
theorem tH50 : GH 50 78 := grow _ _ _ _ 50 77 (by decide +kernel) tH51
theorem tH49 : GH 49 79 := grow _ _ _ _ 49 78 (by decide +kernel) tH50
theorem tH48 : GH 48 80 := grow _ _ _ _ 48 79 (by decide +kernel) tH49
theorem tH47 : GH 47 81 := grow _ _ _ _ 47 80 (by decide +kernel) tH48
theorem tH46 : GH 46 82 := grow _ _ _ _ 46 81 (by decide +kernel) tH47
theorem tH45 : GH 45 83 := grow _ _ _ _ 45 82 (by decide +kernel) tH46
theorem tH44 : GH 44 84 := grow _ _ _ _ 44 83 (by decide +kernel) tH45
theorem tH43 : GH 43 85 := grow _ _ _ _ 43 84 (by decide +kernel) tH44
theorem tH42 : GH 42 86 := grow _ _ _ _ 42 85 (by decide +kernel) tH43
theorem tH41 : GH 41 87 := grow _ _ _ _ 41 86 (by decide +kernel) tH42
theorem tH40 : GH 40 88 := grow _ _ _ _ 40 87 (by decide +kernel) tH41
theorem tH39 : GH 39 89 := grow _ _ _ _ 39 88 (by decide +kernel) tH40
theorem tH38 : GH 38 90 := grow _ _ _ _ 38 89 (by decide +kernel) tH39
theorem tH37 : GH 37 91 := grow _ _ _ _ 37 90 (by decide +kernel) tH38
theorem tH36 : GH 36 92 := grow _ _ _ _ 36 91 (by decide +kernel) tH37
theorem tH35 : GH 35 93 := grow _ _ _ _ 35 92 (by decide +kernel) tH36
theorem tH34 : GH 34 94 := grow _ _ _ _ 34 93 (by decide +kernel) tH35
theorem tH33 : GH 33 95 := grow _ _ _ _ 33 94 (by decide +kernel) tH34
theorem tH32 : GH 32 96 := grow _ _ _ _ 32 95 (by decide +kernel) tH33
theorem tH31 : GH 31 97 := grow _ _ _ _ 31 96 (by decide +kernel) tH32
theorem tH30 : GH 30 98 := grow _ _ _ _ 30 97 (by decide +kernel) tH31
theorem tH29 : GH 29 99 := grow _ _ _ _ 29 98 (by decide +kernel) tH30
theorem tH28 : GH 28 100 := grow _ _ _ _ 28 99 (by decide +kernel) tH29
theorem tH27 : GH 27 101 := grow _ _ _ _ 27 100 (by decide +kernel) tH28
theorem tH26 : GH 26 102 := grow _ _ _ _ 26 101 (by decide +kernel) tH27
theorem tH25 : GH 25 103 := grow _ _ _ _ 25 102 (by decide +kernel) tH26
theorem tH24 : GH 24 104 := grow _ _ _ _ 24 103 (by decide +kernel) tH25
theorem tH23 : GH 23 105 := grow _ _ _ _ 23 104 (by decide +kernel) tH24
theorem tH22 : GH 22 106 := grow _ _ _ _ 22 105 (by decide +kernel) tH23
theorem tH21 : GH 21 107 := grow _ _ _ _ 21 106 (by decide +kernel) tH22
theorem tH20 : GH 20 108 := grow _ _ _ _ 20 107 (by decide +kernel) tH21
theorem tH19 : GH 19 109 := grow _ _ _ _ 19 108 (by decide +kernel) tH20
theorem tH18 : GH 18 110 := grow _ _ _ _ 18 109 (by decide +kernel) tH19
theorem tH17 : GH 17 111 := grow _ _ _ _ 17 110 (by decide +kernel) tH18
theorem tH16 : GH 16 112 := grow _ _ _ _ 16 111 (by decide +kernel) tH17
theorem tH15 : GH 15 113 := grow _ _ _ _ 15 112 (by decide +kernel) tH16
theorem tH14 : GH 14 114 := grow _ _ _ _ 14 113 (by decide +kernel) tH15
theorem tH13 : GH 13 115 := grow _ _ _ _ 13 114 (by decide +kernel) tH14
theorem tH12 : GH 12 116 := grow _ _ _ _ 12 115 (by decide +kernel) tH13
theorem tH11 : GH 11 117 := grow _ _ _ _ 11 116 (by decide +kernel) tH12
theorem tH10 : GH 10 118 := grow _ _ _ _ 10 117 (by decide +kernel) tH11
theorem tH9 : GH 9 119 := grow _ _ _ _ 9 118 (by decide +kernel) tH10
theorem tH8 : GH 8 120 := grow _ _ _ _ 8 119 (by decide +kernel) tH9
theorem tH7 : GH 7 121 := grow _ _ _ _ 7 120 (by decide +kernel) tH8
theorem tH6 : GH 6 122 := grow _ _ _ _ 6 121 (by decide +kernel) tH7
theorem tH5 : GH 5 123 := grow _ _ _ _ 5 122 (by decide +kernel) tH6
theorem tH4 : GH 4 124 := grow _ _ _ _ 4 123 (by decide +kernel) tH5
theorem tH3 : GH 3 125 := grow _ _ _ _ 3 124 (by decide +kernel) tH4
theorem tH2 : GH 2 126 := grow _ _ _ _ 2 125 (by decide +kernel) tH3
theorem tH1 : GH 1 127 := grow _ _ _ _ 1 126 (by decide +kernel) tH2
theorem tH0 : GH 0 128 := grow _ _ _ _ 0 127 (by decide +kernel) tH1
theorem hH : Holds 33554432 128 [m7,m6,m10,m14,m9,m12,m8] rH := stage _ _ (by decide) _ _ _ _ hG tH0
#print axioms hH
def fI0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 32) ||| (a <<< 1024) ||| (a <<< 32768) ||| (a <<< 1048576) ||| (b >>> 33554431) ||| (b >>> 33554400) ||| (b >>> 33553408) ||| (b >>> 33521664) ||| (b >>> 32505856)
def wI0 : Nat := (show Entry (keep (fI0 wH0 0)) from by
  dsimp only [fI0,wH0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wI1 : Nat := (show Entry (keep (fI0 wH1 wH0 ||| wH0)) from by
  dsimp only [fI0,wH1,wH0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wI2 : Nat := (show Entry (keep (fI0 wH2 wH1 ||| wH1)) from by
  dsimp only [fI0,wH2,wH1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wI3 : Nat := (show Entry (keep (fI0 wH3 wH2 ||| wH2)) from by
  dsimp only [fI0,wH3,wH2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wI4 : Nat := (show Entry (keep (wH3)) from by
  dsimp only [wH3,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wI32 : Nat := (show Entry (keep (fI0 wH32 0 ||| wH0)) from by
  dsimp only [fI0,wH32,wH0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wI33 : Nat := (show Entry (keep (fI0 wH33 wH32 ||| wH32 ||| wH1)) from by
  dsimp only [fI0,wH33,wH32,wH1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wI34 : Nat := (show Entry (keep (fI0 wH34 wH33 ||| wH33 ||| wH2)) from by
  dsimp only [fI0,wH34,wH33,wH2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wI35 : Nat := (show Entry (keep (fI0 wH35 wH34 ||| wH34 ||| wH3)) from by
  dsimp only [fI0,wH35,wH34,wH3,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wI36 : Nat := (show Entry (keep (wH35)) from by
  dsimp only [wH35,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wI64 : Nat := (show Entry (keep (fI0 wH64 0 ||| wH32)) from by
  dsimp only [fI0,wH64,wH32,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wI65 : Nat := (show Entry (keep (fI0 wH65 wH64 ||| wH64 ||| wH33)) from by
  dsimp only [fI0,wH65,wH64,wH33,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wI66 : Nat := (show Entry (keep (fI0 wH66 wH65 ||| wH65 ||| wH34)) from by
  dsimp only [fI0,wH66,wH65,wH34,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wI67 : Nat := (show Entry (keep (wH66 ||| wH35)) from by
  dsimp only [wH66,wH35,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wI96 : Nat := (show Entry (keep (fI0 wH96 0 ||| wH64)) from by
  dsimp only [fI0,wH96,wH64,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wI97 : Nat := (show Entry (keep (fI0 wH97 wH96 ||| wH96 ||| wH65)) from by
  dsimp only [fI0,wH97,wH96,wH65,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wI98 : Nat := (show Entry (keep (fI0 wH98 wH97 ||| wH97 ||| wH66)) from by
  dsimp only [fI0,wH98,wH97,wH66,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wI99 : Nat := (show Entry (keep (wH98)) from by
  dsimp only [wH98,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def rI : List Nat := [wI0,wI1,wI2,wI3,wI4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wI32,wI33,wI34,wI35,wI36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wI64,wI65,wI66,wI67,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wI96,wI97,wI98,wI99,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
abbrev GI := Segment 33554432 rH m5 rI
theorem tI128 : GI 128 0 := empty _ _ _ _ _
theorem tI127 : GI 127 1 := grow _ _ _ _ 127 0 (by decide +kernel) tI128
theorem tI126 : GI 126 2 := grow _ _ _ _ 126 1 (by decide +kernel) tI127
theorem tI125 : GI 125 3 := grow _ _ _ _ 125 2 (by decide +kernel) tI126
theorem tI124 : GI 124 4 := grow _ _ _ _ 124 3 (by decide +kernel) tI125
theorem tI123 : GI 123 5 := grow _ _ _ _ 123 4 (by decide +kernel) tI124
theorem tI122 : GI 122 6 := grow _ _ _ _ 122 5 (by decide +kernel) tI123
theorem tI121 : GI 121 7 := grow _ _ _ _ 121 6 (by decide +kernel) tI122
theorem tI120 : GI 120 8 := grow _ _ _ _ 120 7 (by decide +kernel) tI121
theorem tI119 : GI 119 9 := grow _ _ _ _ 119 8 (by decide +kernel) tI120
theorem tI118 : GI 118 10 := grow _ _ _ _ 118 9 (by decide +kernel) tI119
theorem tI117 : GI 117 11 := grow _ _ _ _ 117 10 (by decide +kernel) tI118
theorem tI116 : GI 116 12 := grow _ _ _ _ 116 11 (by decide +kernel) tI117
theorem tI115 : GI 115 13 := grow _ _ _ _ 115 12 (by decide +kernel) tI116
theorem tI114 : GI 114 14 := grow _ _ _ _ 114 13 (by decide +kernel) tI115
theorem tI113 : GI 113 15 := grow _ _ _ _ 113 14 (by decide +kernel) tI114
theorem tI112 : GI 112 16 := grow _ _ _ _ 112 15 (by decide +kernel) tI113
theorem tI111 : GI 111 17 := grow _ _ _ _ 111 16 (by decide +kernel) tI112
theorem tI110 : GI 110 18 := grow _ _ _ _ 110 17 (by decide +kernel) tI111
theorem tI109 : GI 109 19 := grow _ _ _ _ 109 18 (by decide +kernel) tI110
theorem tI108 : GI 108 20 := grow _ _ _ _ 108 19 (by decide +kernel) tI109
theorem tI107 : GI 107 21 := grow _ _ _ _ 107 20 (by decide +kernel) tI108
theorem tI106 : GI 106 22 := grow _ _ _ _ 106 21 (by decide +kernel) tI107
theorem tI105 : GI 105 23 := grow _ _ _ _ 105 22 (by decide +kernel) tI106
theorem tI104 : GI 104 24 := grow _ _ _ _ 104 23 (by decide +kernel) tI105
theorem tI103 : GI 103 25 := grow _ _ _ _ 103 24 (by decide +kernel) tI104
theorem tI102 : GI 102 26 := grow _ _ _ _ 102 25 (by decide +kernel) tI103
theorem tI101 : GI 101 27 := grow _ _ _ _ 101 26 (by decide +kernel) tI102
theorem tI100 : GI 100 28 := grow _ _ _ _ 100 27 (by decide +kernel) tI101
theorem tI99 : GI 99 29 := grow _ _ _ _ 99 28 (by decide +kernel) tI100
theorem tI98 : GI 98 30 := grow _ _ _ _ 98 29 (by decide +kernel) tI99
theorem tI97 : GI 97 31 := grow _ _ _ _ 97 30 (by decide +kernel) tI98
theorem tI96 : GI 96 32 := grow _ _ _ _ 96 31 (by decide +kernel) tI97
theorem tI95 : GI 95 33 := grow _ _ _ _ 95 32 (by decide +kernel) tI96
theorem tI94 : GI 94 34 := grow _ _ _ _ 94 33 (by decide +kernel) tI95
theorem tI93 : GI 93 35 := grow _ _ _ _ 93 34 (by decide +kernel) tI94
theorem tI92 : GI 92 36 := grow _ _ _ _ 92 35 (by decide +kernel) tI93
theorem tI91 : GI 91 37 := grow _ _ _ _ 91 36 (by decide +kernel) tI92
theorem tI90 : GI 90 38 := grow _ _ _ _ 90 37 (by decide +kernel) tI91
theorem tI89 : GI 89 39 := grow _ _ _ _ 89 38 (by decide +kernel) tI90
theorem tI88 : GI 88 40 := grow _ _ _ _ 88 39 (by decide +kernel) tI89
theorem tI87 : GI 87 41 := grow _ _ _ _ 87 40 (by decide +kernel) tI88
theorem tI86 : GI 86 42 := grow _ _ _ _ 86 41 (by decide +kernel) tI87
theorem tI85 : GI 85 43 := grow _ _ _ _ 85 42 (by decide +kernel) tI86
theorem tI84 : GI 84 44 := grow _ _ _ _ 84 43 (by decide +kernel) tI85
theorem tI83 : GI 83 45 := grow _ _ _ _ 83 44 (by decide +kernel) tI84
theorem tI82 : GI 82 46 := grow _ _ _ _ 82 45 (by decide +kernel) tI83
theorem tI81 : GI 81 47 := grow _ _ _ _ 81 46 (by decide +kernel) tI82
theorem tI80 : GI 80 48 := grow _ _ _ _ 80 47 (by decide +kernel) tI81
theorem tI79 : GI 79 49 := grow _ _ _ _ 79 48 (by decide +kernel) tI80
theorem tI78 : GI 78 50 := grow _ _ _ _ 78 49 (by decide +kernel) tI79
theorem tI77 : GI 77 51 := grow _ _ _ _ 77 50 (by decide +kernel) tI78
theorem tI76 : GI 76 52 := grow _ _ _ _ 76 51 (by decide +kernel) tI77
theorem tI75 : GI 75 53 := grow _ _ _ _ 75 52 (by decide +kernel) tI76
theorem tI74 : GI 74 54 := grow _ _ _ _ 74 53 (by decide +kernel) tI75
theorem tI73 : GI 73 55 := grow _ _ _ _ 73 54 (by decide +kernel) tI74
theorem tI72 : GI 72 56 := grow _ _ _ _ 72 55 (by decide +kernel) tI73
theorem tI71 : GI 71 57 := grow _ _ _ _ 71 56 (by decide +kernel) tI72
theorem tI70 : GI 70 58 := grow _ _ _ _ 70 57 (by decide +kernel) tI71
theorem tI69 : GI 69 59 := grow _ _ _ _ 69 58 (by decide +kernel) tI70
theorem tI68 : GI 68 60 := grow _ _ _ _ 68 59 (by decide +kernel) tI69
theorem tI67 : GI 67 61 := grow _ _ _ _ 67 60 (by decide +kernel) tI68
theorem tI66 : GI 66 62 := grow _ _ _ _ 66 61 (by decide +kernel) tI67
theorem tI65 : GI 65 63 := grow _ _ _ _ 65 62 (by decide +kernel) tI66
theorem tI64 : GI 64 64 := grow _ _ _ _ 64 63 (by decide +kernel) tI65
theorem tI63 : GI 63 65 := grow _ _ _ _ 63 64 (by decide +kernel) tI64
theorem tI62 : GI 62 66 := grow _ _ _ _ 62 65 (by decide +kernel) tI63
theorem tI61 : GI 61 67 := grow _ _ _ _ 61 66 (by decide +kernel) tI62
theorem tI60 : GI 60 68 := grow _ _ _ _ 60 67 (by decide +kernel) tI61
theorem tI59 : GI 59 69 := grow _ _ _ _ 59 68 (by decide +kernel) tI60
theorem tI58 : GI 58 70 := grow _ _ _ _ 58 69 (by decide +kernel) tI59
theorem tI57 : GI 57 71 := grow _ _ _ _ 57 70 (by decide +kernel) tI58
theorem tI56 : GI 56 72 := grow _ _ _ _ 56 71 (by decide +kernel) tI57
theorem tI55 : GI 55 73 := grow _ _ _ _ 55 72 (by decide +kernel) tI56
theorem tI54 : GI 54 74 := grow _ _ _ _ 54 73 (by decide +kernel) tI55
theorem tI53 : GI 53 75 := grow _ _ _ _ 53 74 (by decide +kernel) tI54
theorem tI52 : GI 52 76 := grow _ _ _ _ 52 75 (by decide +kernel) tI53
theorem tI51 : GI 51 77 := grow _ _ _ _ 51 76 (by decide +kernel) tI52
theorem tI50 : GI 50 78 := grow _ _ _ _ 50 77 (by decide +kernel) tI51
theorem tI49 : GI 49 79 := grow _ _ _ _ 49 78 (by decide +kernel) tI50
theorem tI48 : GI 48 80 := grow _ _ _ _ 48 79 (by decide +kernel) tI49
theorem tI47 : GI 47 81 := grow _ _ _ _ 47 80 (by decide +kernel) tI48
theorem tI46 : GI 46 82 := grow _ _ _ _ 46 81 (by decide +kernel) tI47
theorem tI45 : GI 45 83 := grow _ _ _ _ 45 82 (by decide +kernel) tI46
theorem tI44 : GI 44 84 := grow _ _ _ _ 44 83 (by decide +kernel) tI45
theorem tI43 : GI 43 85 := grow _ _ _ _ 43 84 (by decide +kernel) tI44
theorem tI42 : GI 42 86 := grow _ _ _ _ 42 85 (by decide +kernel) tI43
theorem tI41 : GI 41 87 := grow _ _ _ _ 41 86 (by decide +kernel) tI42
theorem tI40 : GI 40 88 := grow _ _ _ _ 40 87 (by decide +kernel) tI41
theorem tI39 : GI 39 89 := grow _ _ _ _ 39 88 (by decide +kernel) tI40
theorem tI38 : GI 38 90 := grow _ _ _ _ 38 89 (by decide +kernel) tI39
theorem tI37 : GI 37 91 := grow _ _ _ _ 37 90 (by decide +kernel) tI38
theorem tI36 : GI 36 92 := grow _ _ _ _ 36 91 (by decide +kernel) tI37
theorem tI35 : GI 35 93 := grow _ _ _ _ 35 92 (by decide +kernel) tI36
theorem tI34 : GI 34 94 := grow _ _ _ _ 34 93 (by decide +kernel) tI35
theorem tI33 : GI 33 95 := grow _ _ _ _ 33 94 (by decide +kernel) tI34
theorem tI32 : GI 32 96 := grow _ _ _ _ 32 95 (by decide +kernel) tI33
theorem tI31 : GI 31 97 := grow _ _ _ _ 31 96 (by decide +kernel) tI32
theorem tI30 : GI 30 98 := grow _ _ _ _ 30 97 (by decide +kernel) tI31
theorem tI29 : GI 29 99 := grow _ _ _ _ 29 98 (by decide +kernel) tI30
theorem tI28 : GI 28 100 := grow _ _ _ _ 28 99 (by decide +kernel) tI29
theorem tI27 : GI 27 101 := grow _ _ _ _ 27 100 (by decide +kernel) tI28
theorem tI26 : GI 26 102 := grow _ _ _ _ 26 101 (by decide +kernel) tI27
theorem tI25 : GI 25 103 := grow _ _ _ _ 25 102 (by decide +kernel) tI26
theorem tI24 : GI 24 104 := grow _ _ _ _ 24 103 (by decide +kernel) tI25
theorem tI23 : GI 23 105 := grow _ _ _ _ 23 104 (by decide +kernel) tI24
theorem tI22 : GI 22 106 := grow _ _ _ _ 22 105 (by decide +kernel) tI23
theorem tI21 : GI 21 107 := grow _ _ _ _ 21 106 (by decide +kernel) tI22
theorem tI20 : GI 20 108 := grow _ _ _ _ 20 107 (by decide +kernel) tI21
theorem tI19 : GI 19 109 := grow _ _ _ _ 19 108 (by decide +kernel) tI20
theorem tI18 : GI 18 110 := grow _ _ _ _ 18 109 (by decide +kernel) tI19
theorem tI17 : GI 17 111 := grow _ _ _ _ 17 110 (by decide +kernel) tI18
theorem tI16 : GI 16 112 := grow _ _ _ _ 16 111 (by decide +kernel) tI17
theorem tI15 : GI 15 113 := grow _ _ _ _ 15 112 (by decide +kernel) tI16
theorem tI14 : GI 14 114 := grow _ _ _ _ 14 113 (by decide +kernel) tI15
theorem tI13 : GI 13 115 := grow _ _ _ _ 13 114 (by decide +kernel) tI14
theorem tI12 : GI 12 116 := grow _ _ _ _ 12 115 (by decide +kernel) tI13
theorem tI11 : GI 11 117 := grow _ _ _ _ 11 116 (by decide +kernel) tI12
theorem tI10 : GI 10 118 := grow _ _ _ _ 10 117 (by decide +kernel) tI11
theorem tI9 : GI 9 119 := grow _ _ _ _ 9 118 (by decide +kernel) tI10
theorem tI8 : GI 8 120 := grow _ _ _ _ 8 119 (by decide +kernel) tI9
theorem tI7 : GI 7 121 := grow _ _ _ _ 7 120 (by decide +kernel) tI8
theorem tI6 : GI 6 122 := grow _ _ _ _ 6 121 (by decide +kernel) tI7
theorem tI5 : GI 5 123 := grow _ _ _ _ 5 122 (by decide +kernel) tI6
theorem tI4 : GI 4 124 := grow _ _ _ _ 4 123 (by decide +kernel) tI5
theorem tI3 : GI 3 125 := grow _ _ _ _ 3 124 (by decide +kernel) tI4
theorem tI2 : GI 2 126 := grow _ _ _ _ 2 125 (by decide +kernel) tI3
theorem tI1 : GI 1 127 := grow _ _ _ _ 1 126 (by decide +kernel) tI2
theorem tI0 : GI 0 128 := grow _ _ _ _ 0 127 (by decide +kernel) tI1
theorem hI : Holds 33554432 128 [m5,m7,m6,m10,m14,m9,m12,m8] rI := stage _ _ (by decide) _ _ _ _ hH tI0
#print axioms hI
def fJ0 (a b : Nat) := a ||| (a <<< 16) ||| (a <<< 32768) ||| (b >>> 33554416) ||| (b >>> 33521664)
def wJ0 : Nat := (show Entry (keep (fJ0 wI0 0)) from by
  dsimp only [fJ0,wI0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ1 : Nat := (show Entry (keep (fJ0 wI1 wI0)) from by
  dsimp only [fJ0,wI1,wI0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ2 : Nat := (show Entry (keep (fJ0 wI2 wI1 ||| wI0)) from by
  dsimp only [fJ0,wI2,wI1,wI0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ3 : Nat := (show Entry (keep (fJ0 wI3 wI2 ||| wI1)) from by
  dsimp only [fJ0,wI3,wI2,wI1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ4 : Nat := (show Entry (keep (fJ0 wI4 wI3 ||| wI2)) from by
  dsimp only [fJ0,wI4,wI3,wI2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ5 : Nat := (show Entry (keep (wI3)) from by
  dsimp only [wI3,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ6 : Nat := (show Entry (keep (wI4)) from by
  dsimp only [wI4,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ32 : Nat := (show Entry (keep (fJ0 wI32 0)) from by
  dsimp only [fJ0,wI32,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ33 : Nat := (show Entry (keep (fJ0 wI33 wI32)) from by
  dsimp only [fJ0,wI33,wI32,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ34 : Nat := (show Entry (keep (fJ0 wI34 wI33 ||| wI32)) from by
  dsimp only [fJ0,wI34,wI33,wI32,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ35 : Nat := (show Entry (keep (fJ0 wI35 wI34 ||| wI33)) from by
  dsimp only [fJ0,wI35,wI34,wI33,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ36 : Nat := (show Entry (keep (fJ0 wI36 wI35 ||| wI34)) from by
  dsimp only [fJ0,wI36,wI35,wI34,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ37 : Nat := (show Entry (keep (wI35)) from by
  dsimp only [wI35,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ38 : Nat := (show Entry (keep (wI36)) from by
  dsimp only [wI36,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ64 : Nat := (show Entry (keep (fJ0 wI64 0)) from by
  dsimp only [fJ0,wI64,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ65 : Nat := (show Entry (keep (fJ0 wI65 wI64)) from by
  dsimp only [fJ0,wI65,wI64,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ66 : Nat := (show Entry (keep (fJ0 wI66 wI65 ||| wI64)) from by
  dsimp only [fJ0,wI66,wI65,wI64,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ67 : Nat := (show Entry (keep (fJ0 wI67 wI66 ||| wI65)) from by
  dsimp only [fJ0,wI67,wI66,wI65,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ68 : Nat := (show Entry (keep (wI66)) from by
  dsimp only [wI66,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ69 : Nat := (show Entry (keep (wI67)) from by
  dsimp only [wI67,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ96 : Nat := (show Entry (keep (fJ0 wI96 0)) from by
  dsimp only [fJ0,wI96,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ97 : Nat := (show Entry (keep (fJ0 wI97 wI96)) from by
  dsimp only [fJ0,wI97,wI96,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ98 : Nat := (show Entry (keep (fJ0 wI98 wI97 ||| wI96)) from by
  dsimp only [fJ0,wI98,wI97,wI96,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ99 : Nat := (show Entry (keep (fJ0 wI99 wI98 ||| wI97)) from by
  dsimp only [fJ0,wI99,wI98,wI97,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ100 : Nat := (show Entry (keep (wI98)) from by
  dsimp only [wI98,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wJ101 : Nat := (show Entry (keep (wI99)) from by
  dsimp only [wI99,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def rJ : List Nat := [wJ0,wJ1,wJ2,wJ3,wJ4,wJ5,wJ6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wJ32,wJ33,wJ34,wJ35,wJ36,wJ37,wJ38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wJ64,wJ65,wJ66,wJ67,wJ68,wJ69,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wJ96,wJ97,wJ98,wJ99,wJ100,wJ101,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
abbrev GJ := Segment 33554432 rI m11 rJ
theorem tJ128 : GJ 128 0 := empty _ _ _ _ _
theorem tJ127 : GJ 127 1 := grow _ _ _ _ 127 0 (by decide +kernel) tJ128
theorem tJ126 : GJ 126 2 := grow _ _ _ _ 126 1 (by decide +kernel) tJ127
theorem tJ125 : GJ 125 3 := grow _ _ _ _ 125 2 (by decide +kernel) tJ126
theorem tJ124 : GJ 124 4 := grow _ _ _ _ 124 3 (by decide +kernel) tJ125
theorem tJ123 : GJ 123 5 := grow _ _ _ _ 123 4 (by decide +kernel) tJ124
theorem tJ122 : GJ 122 6 := grow _ _ _ _ 122 5 (by decide +kernel) tJ123
theorem tJ121 : GJ 121 7 := grow _ _ _ _ 121 6 (by decide +kernel) tJ122
theorem tJ120 : GJ 120 8 := grow _ _ _ _ 120 7 (by decide +kernel) tJ121
theorem tJ119 : GJ 119 9 := grow _ _ _ _ 119 8 (by decide +kernel) tJ120
theorem tJ118 : GJ 118 10 := grow _ _ _ _ 118 9 (by decide +kernel) tJ119
theorem tJ117 : GJ 117 11 := grow _ _ _ _ 117 10 (by decide +kernel) tJ118
theorem tJ116 : GJ 116 12 := grow _ _ _ _ 116 11 (by decide +kernel) tJ117
theorem tJ115 : GJ 115 13 := grow _ _ _ _ 115 12 (by decide +kernel) tJ116
theorem tJ114 : GJ 114 14 := grow _ _ _ _ 114 13 (by decide +kernel) tJ115
theorem tJ113 : GJ 113 15 := grow _ _ _ _ 113 14 (by decide +kernel) tJ114
theorem tJ112 : GJ 112 16 := grow _ _ _ _ 112 15 (by decide +kernel) tJ113
theorem tJ111 : GJ 111 17 := grow _ _ _ _ 111 16 (by decide +kernel) tJ112
theorem tJ110 : GJ 110 18 := grow _ _ _ _ 110 17 (by decide +kernel) tJ111
theorem tJ109 : GJ 109 19 := grow _ _ _ _ 109 18 (by decide +kernel) tJ110
theorem tJ108 : GJ 108 20 := grow _ _ _ _ 108 19 (by decide +kernel) tJ109
theorem tJ107 : GJ 107 21 := grow _ _ _ _ 107 20 (by decide +kernel) tJ108
theorem tJ106 : GJ 106 22 := grow _ _ _ _ 106 21 (by decide +kernel) tJ107
theorem tJ105 : GJ 105 23 := grow _ _ _ _ 105 22 (by decide +kernel) tJ106
theorem tJ104 : GJ 104 24 := grow _ _ _ _ 104 23 (by decide +kernel) tJ105
theorem tJ103 : GJ 103 25 := grow _ _ _ _ 103 24 (by decide +kernel) tJ104
theorem tJ102 : GJ 102 26 := grow _ _ _ _ 102 25 (by decide +kernel) tJ103
theorem tJ101 : GJ 101 27 := grow _ _ _ _ 101 26 (by decide +kernel) tJ102
theorem tJ100 : GJ 100 28 := grow _ _ _ _ 100 27 (by decide +kernel) tJ101
theorem tJ99 : GJ 99 29 := grow _ _ _ _ 99 28 (by decide +kernel) tJ100
theorem tJ98 : GJ 98 30 := grow _ _ _ _ 98 29 (by decide +kernel) tJ99
theorem tJ97 : GJ 97 31 := grow _ _ _ _ 97 30 (by decide +kernel) tJ98
theorem tJ96 : GJ 96 32 := grow _ _ _ _ 96 31 (by decide +kernel) tJ97
theorem tJ95 : GJ 95 33 := grow _ _ _ _ 95 32 (by decide +kernel) tJ96
theorem tJ94 : GJ 94 34 := grow _ _ _ _ 94 33 (by decide +kernel) tJ95
theorem tJ93 : GJ 93 35 := grow _ _ _ _ 93 34 (by decide +kernel) tJ94
theorem tJ92 : GJ 92 36 := grow _ _ _ _ 92 35 (by decide +kernel) tJ93
theorem tJ91 : GJ 91 37 := grow _ _ _ _ 91 36 (by decide +kernel) tJ92
theorem tJ90 : GJ 90 38 := grow _ _ _ _ 90 37 (by decide +kernel) tJ91
theorem tJ89 : GJ 89 39 := grow _ _ _ _ 89 38 (by decide +kernel) tJ90
theorem tJ88 : GJ 88 40 := grow _ _ _ _ 88 39 (by decide +kernel) tJ89
theorem tJ87 : GJ 87 41 := grow _ _ _ _ 87 40 (by decide +kernel) tJ88
theorem tJ86 : GJ 86 42 := grow _ _ _ _ 86 41 (by decide +kernel) tJ87
theorem tJ85 : GJ 85 43 := grow _ _ _ _ 85 42 (by decide +kernel) tJ86
theorem tJ84 : GJ 84 44 := grow _ _ _ _ 84 43 (by decide +kernel) tJ85
theorem tJ83 : GJ 83 45 := grow _ _ _ _ 83 44 (by decide +kernel) tJ84
theorem tJ82 : GJ 82 46 := grow _ _ _ _ 82 45 (by decide +kernel) tJ83
theorem tJ81 : GJ 81 47 := grow _ _ _ _ 81 46 (by decide +kernel) tJ82
theorem tJ80 : GJ 80 48 := grow _ _ _ _ 80 47 (by decide +kernel) tJ81
theorem tJ79 : GJ 79 49 := grow _ _ _ _ 79 48 (by decide +kernel) tJ80
theorem tJ78 : GJ 78 50 := grow _ _ _ _ 78 49 (by decide +kernel) tJ79
theorem tJ77 : GJ 77 51 := grow _ _ _ _ 77 50 (by decide +kernel) tJ78
theorem tJ76 : GJ 76 52 := grow _ _ _ _ 76 51 (by decide +kernel) tJ77
theorem tJ75 : GJ 75 53 := grow _ _ _ _ 75 52 (by decide +kernel) tJ76
theorem tJ74 : GJ 74 54 := grow _ _ _ _ 74 53 (by decide +kernel) tJ75
theorem tJ73 : GJ 73 55 := grow _ _ _ _ 73 54 (by decide +kernel) tJ74
theorem tJ72 : GJ 72 56 := grow _ _ _ _ 72 55 (by decide +kernel) tJ73
theorem tJ71 : GJ 71 57 := grow _ _ _ _ 71 56 (by decide +kernel) tJ72
theorem tJ70 : GJ 70 58 := grow _ _ _ _ 70 57 (by decide +kernel) tJ71
theorem tJ69 : GJ 69 59 := grow _ _ _ _ 69 58 (by decide +kernel) tJ70
theorem tJ68 : GJ 68 60 := grow _ _ _ _ 68 59 (by decide +kernel) tJ69
theorem tJ67 : GJ 67 61 := grow _ _ _ _ 67 60 (by decide +kernel) tJ68
theorem tJ66 : GJ 66 62 := grow _ _ _ _ 66 61 (by decide +kernel) tJ67
theorem tJ65 : GJ 65 63 := grow _ _ _ _ 65 62 (by decide +kernel) tJ66
theorem tJ64 : GJ 64 64 := grow _ _ _ _ 64 63 (by decide +kernel) tJ65
theorem tJ63 : GJ 63 65 := grow _ _ _ _ 63 64 (by decide +kernel) tJ64
theorem tJ62 : GJ 62 66 := grow _ _ _ _ 62 65 (by decide +kernel) tJ63
theorem tJ61 : GJ 61 67 := grow _ _ _ _ 61 66 (by decide +kernel) tJ62
theorem tJ60 : GJ 60 68 := grow _ _ _ _ 60 67 (by decide +kernel) tJ61
theorem tJ59 : GJ 59 69 := grow _ _ _ _ 59 68 (by decide +kernel) tJ60
theorem tJ58 : GJ 58 70 := grow _ _ _ _ 58 69 (by decide +kernel) tJ59
theorem tJ57 : GJ 57 71 := grow _ _ _ _ 57 70 (by decide +kernel) tJ58
theorem tJ56 : GJ 56 72 := grow _ _ _ _ 56 71 (by decide +kernel) tJ57
theorem tJ55 : GJ 55 73 := grow _ _ _ _ 55 72 (by decide +kernel) tJ56
theorem tJ54 : GJ 54 74 := grow _ _ _ _ 54 73 (by decide +kernel) tJ55
theorem tJ53 : GJ 53 75 := grow _ _ _ _ 53 74 (by decide +kernel) tJ54
theorem tJ52 : GJ 52 76 := grow _ _ _ _ 52 75 (by decide +kernel) tJ53
theorem tJ51 : GJ 51 77 := grow _ _ _ _ 51 76 (by decide +kernel) tJ52
theorem tJ50 : GJ 50 78 := grow _ _ _ _ 50 77 (by decide +kernel) tJ51
theorem tJ49 : GJ 49 79 := grow _ _ _ _ 49 78 (by decide +kernel) tJ50
theorem tJ48 : GJ 48 80 := grow _ _ _ _ 48 79 (by decide +kernel) tJ49
theorem tJ47 : GJ 47 81 := grow _ _ _ _ 47 80 (by decide +kernel) tJ48
theorem tJ46 : GJ 46 82 := grow _ _ _ _ 46 81 (by decide +kernel) tJ47
theorem tJ45 : GJ 45 83 := grow _ _ _ _ 45 82 (by decide +kernel) tJ46
theorem tJ44 : GJ 44 84 := grow _ _ _ _ 44 83 (by decide +kernel) tJ45
theorem tJ43 : GJ 43 85 := grow _ _ _ _ 43 84 (by decide +kernel) tJ44
theorem tJ42 : GJ 42 86 := grow _ _ _ _ 42 85 (by decide +kernel) tJ43
theorem tJ41 : GJ 41 87 := grow _ _ _ _ 41 86 (by decide +kernel) tJ42
theorem tJ40 : GJ 40 88 := grow _ _ _ _ 40 87 (by decide +kernel) tJ41
theorem tJ39 : GJ 39 89 := grow _ _ _ _ 39 88 (by decide +kernel) tJ40
theorem tJ38 : GJ 38 90 := grow _ _ _ _ 38 89 (by decide +kernel) tJ39
theorem tJ37 : GJ 37 91 := grow _ _ _ _ 37 90 (by decide +kernel) tJ38
theorem tJ36 : GJ 36 92 := grow _ _ _ _ 36 91 (by decide +kernel) tJ37
theorem tJ35 : GJ 35 93 := grow _ _ _ _ 35 92 (by decide +kernel) tJ36
theorem tJ34 : GJ 34 94 := grow _ _ _ _ 34 93 (by decide +kernel) tJ35
theorem tJ33 : GJ 33 95 := grow _ _ _ _ 33 94 (by decide +kernel) tJ34
theorem tJ32 : GJ 32 96 := grow _ _ _ _ 32 95 (by decide +kernel) tJ33
theorem tJ31 : GJ 31 97 := grow _ _ _ _ 31 96 (by decide +kernel) tJ32
theorem tJ30 : GJ 30 98 := grow _ _ _ _ 30 97 (by decide +kernel) tJ31
theorem tJ29 : GJ 29 99 := grow _ _ _ _ 29 98 (by decide +kernel) tJ30
theorem tJ28 : GJ 28 100 := grow _ _ _ _ 28 99 (by decide +kernel) tJ29
theorem tJ27 : GJ 27 101 := grow _ _ _ _ 27 100 (by decide +kernel) tJ28
theorem tJ26 : GJ 26 102 := grow _ _ _ _ 26 101 (by decide +kernel) tJ27
theorem tJ25 : GJ 25 103 := grow _ _ _ _ 25 102 (by decide +kernel) tJ26
theorem tJ24 : GJ 24 104 := grow _ _ _ _ 24 103 (by decide +kernel) tJ25
theorem tJ23 : GJ 23 105 := grow _ _ _ _ 23 104 (by decide +kernel) tJ24
theorem tJ22 : GJ 22 106 := grow _ _ _ _ 22 105 (by decide +kernel) tJ23
theorem tJ21 : GJ 21 107 := grow _ _ _ _ 21 106 (by decide +kernel) tJ22
theorem tJ20 : GJ 20 108 := grow _ _ _ _ 20 107 (by decide +kernel) tJ21
theorem tJ19 : GJ 19 109 := grow _ _ _ _ 19 108 (by decide +kernel) tJ20
theorem tJ18 : GJ 18 110 := grow _ _ _ _ 18 109 (by decide +kernel) tJ19
theorem tJ17 : GJ 17 111 := grow _ _ _ _ 17 110 (by decide +kernel) tJ18
theorem tJ16 : GJ 16 112 := grow _ _ _ _ 16 111 (by decide +kernel) tJ17
theorem tJ15 : GJ 15 113 := grow _ _ _ _ 15 112 (by decide +kernel) tJ16
theorem tJ14 : GJ 14 114 := grow _ _ _ _ 14 113 (by decide +kernel) tJ15
theorem tJ13 : GJ 13 115 := grow _ _ _ _ 13 114 (by decide +kernel) tJ14
theorem tJ12 : GJ 12 116 := grow _ _ _ _ 12 115 (by decide +kernel) tJ13
theorem tJ11 : GJ 11 117 := grow _ _ _ _ 11 116 (by decide +kernel) tJ12
theorem tJ10 : GJ 10 118 := grow _ _ _ _ 10 117 (by decide +kernel) tJ11
theorem tJ9 : GJ 9 119 := grow _ _ _ _ 9 118 (by decide +kernel) tJ10
theorem tJ8 : GJ 8 120 := grow _ _ _ _ 8 119 (by decide +kernel) tJ9
theorem tJ7 : GJ 7 121 := grow _ _ _ _ 7 120 (by decide +kernel) tJ8
theorem tJ6 : GJ 6 122 := grow _ _ _ _ 6 121 (by decide +kernel) tJ7
theorem tJ5 : GJ 5 123 := grow _ _ _ _ 5 122 (by decide +kernel) tJ6
theorem tJ4 : GJ 4 124 := grow _ _ _ _ 4 123 (by decide +kernel) tJ5
theorem tJ3 : GJ 3 125 := grow _ _ _ _ 3 124 (by decide +kernel) tJ4
theorem tJ2 : GJ 2 126 := grow _ _ _ _ 2 125 (by decide +kernel) tJ3
theorem tJ1 : GJ 1 127 := grow _ _ _ _ 1 126 (by decide +kernel) tJ2
theorem tJ0 : GJ 0 128 := grow _ _ _ _ 0 127 (by decide +kernel) tJ1
theorem hJ : Holds 33554432 128 [m11,m5,m7,m6,m10,m14,m9,m12,m8] rJ := stage _ _ (by decide) _ _ _ _ hI tJ0
#print axioms hJ
def fK0 (a b : Nat) := a ||| (a <<< 2) ||| (a <<< 16384) ||| (b >>> 33554430) ||| (b >>> 33538048)
def wK0 : Nat := (show Entry (keep (fK0 wJ0 0)) from by
  dsimp only [fK0,wJ0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK1 : Nat := (show Entry (keep (fK0 wJ1 wJ0)) from by
  dsimp only [fK0,wJ1,wJ0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK2 : Nat := (show Entry (keep (fK0 wJ2 wJ1)) from by
  dsimp only [fK0,wJ2,wJ1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK3 : Nat := (show Entry (keep (fK0 wJ3 wJ2)) from by
  dsimp only [fK0,wJ3,wJ2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK4 : Nat := (show Entry (keep (fK0 wJ4 wJ3 ||| wJ0)) from by
  dsimp only [fK0,wJ4,wJ3,wJ0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK5 : Nat := (show Entry (keep (fK0 wJ5 wJ4 ||| wJ1)) from by
  dsimp only [fK0,wJ5,wJ4,wJ1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK6 : Nat := (show Entry (keep (fK0 wJ6 wJ5 ||| wJ2)) from by
  dsimp only [fK0,wJ6,wJ5,wJ2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK7 : Nat := (show Entry (keep (wJ3)) from by
  dsimp only [wJ3,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK8 : Nat := (show Entry (keep (wJ4)) from by
  dsimp only [wJ4,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK9 : Nat := (show Entry (keep (wJ5)) from by
  dsimp only [wJ5,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK10 : Nat := (show Entry (keep (wJ6)) from by
  dsimp only [wJ6,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK32 : Nat := (show Entry (keep (fK0 wJ32 0)) from by
  dsimp only [fK0,wJ32,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK33 : Nat := (show Entry (keep (fK0 wJ33 wJ32)) from by
  dsimp only [fK0,wJ33,wJ32,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK34 : Nat := (show Entry (keep (fK0 wJ34 wJ33)) from by
  dsimp only [fK0,wJ34,wJ33,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK35 : Nat := (show Entry (keep (fK0 wJ35 wJ34)) from by
  dsimp only [fK0,wJ35,wJ34,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK36 : Nat := (show Entry (keep (fK0 wJ36 wJ35 ||| wJ32)) from by
  dsimp only [fK0,wJ36,wJ35,wJ32,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK37 : Nat := (show Entry (keep (fK0 wJ37 wJ36 ||| wJ33)) from by
  dsimp only [fK0,wJ37,wJ36,wJ33,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK38 : Nat := (show Entry (keep (fK0 wJ38 wJ37 ||| wJ34)) from by
  dsimp only [fK0,wJ38,wJ37,wJ34,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK39 : Nat := (show Entry (keep (wJ35)) from by
  dsimp only [wJ35,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK40 : Nat := (show Entry (keep (wJ36)) from by
  dsimp only [wJ36,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK41 : Nat := (show Entry (keep (wJ37)) from by
  dsimp only [wJ37,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK42 : Nat := (show Entry (keep (wJ38)) from by
  dsimp only [wJ38,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK64 : Nat := (show Entry (keep (fK0 wJ64 0)) from by
  dsimp only [fK0,wJ64,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK65 : Nat := (show Entry (keep (fK0 wJ65 wJ64)) from by
  dsimp only [fK0,wJ65,wJ64,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK66 : Nat := (show Entry (keep (fK0 wJ66 wJ65)) from by
  dsimp only [fK0,wJ66,wJ65,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK67 : Nat := (show Entry (keep (fK0 wJ67 wJ66)) from by
  dsimp only [fK0,wJ67,wJ66,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK68 : Nat := (show Entry (keep (fK0 wJ68 wJ67 ||| wJ64)) from by
  dsimp only [fK0,wJ68,wJ67,wJ64,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK69 : Nat := (show Entry (keep (fK0 wJ69 wJ68 ||| wJ65)) from by
  dsimp only [fK0,wJ69,wJ68,wJ65,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK70 : Nat := (show Entry (keep (wJ66)) from by
  dsimp only [wJ66,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK71 : Nat := (show Entry (keep (wJ67)) from by
  dsimp only [wJ67,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK72 : Nat := (show Entry (keep (wJ68)) from by
  dsimp only [wJ68,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK73 : Nat := (show Entry (keep (wJ69)) from by
  dsimp only [wJ69,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK96 : Nat := (show Entry (keep (fK0 wJ96 0)) from by
  dsimp only [fK0,wJ96,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK97 : Nat := (show Entry (keep (fK0 wJ97 wJ96)) from by
  dsimp only [fK0,wJ97,wJ96,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK98 : Nat := (show Entry (keep (fK0 wJ98 wJ97)) from by
  dsimp only [fK0,wJ98,wJ97,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK99 : Nat := (show Entry (keep (fK0 wJ99 wJ98)) from by
  dsimp only [fK0,wJ99,wJ98,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK100 : Nat := (show Entry (keep (fK0 wJ100 wJ99 ||| wJ96)) from by
  dsimp only [fK0,wJ100,wJ99,wJ96,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK101 : Nat := (show Entry (keep (fK0 wJ101 wJ100 ||| wJ97)) from by
  dsimp only [fK0,wJ101,wJ100,wJ97,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK102 : Nat := (show Entry (keep (wJ98)) from by
  dsimp only [wJ98,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK103 : Nat := (show Entry (keep (wJ99)) from by
  dsimp only [wJ99,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK104 : Nat := (show Entry (keep (wJ100)) from by
  dsimp only [wJ100,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wK105 : Nat := (show Entry (keep (wJ101)) from by
  dsimp only [wJ101,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def rK : List Nat := [wK0,wK1,wK2,wK3,wK4,wK5,wK6,wK7,wK8,wK9,wK10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wK32,wK33,wK34,wK35,wK36,wK37,wK38,wK39,wK40,wK41,wK42,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wK64,wK65,wK66,wK67,wK68,wK69,wK70,wK71,wK72,wK73,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,wK96,wK97,wK98,wK99,wK100,wK101,wK102,wK103,wK104,wK105,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
abbrev GK := Segment 33554432 rJ m13 rK
theorem tK128 : GK 128 0 := empty _ _ _ _ _
theorem tK127 : GK 127 1 := grow _ _ _ _ 127 0 (by decide +kernel) tK128
theorem tK126 : GK 126 2 := grow _ _ _ _ 126 1 (by decide +kernel) tK127
theorem tK125 : GK 125 3 := grow _ _ _ _ 125 2 (by decide +kernel) tK126
theorem tK124 : GK 124 4 := grow _ _ _ _ 124 3 (by decide +kernel) tK125
theorem tK123 : GK 123 5 := grow _ _ _ _ 123 4 (by decide +kernel) tK124
theorem tK122 : GK 122 6 := grow _ _ _ _ 122 5 (by decide +kernel) tK123
theorem tK121 : GK 121 7 := grow _ _ _ _ 121 6 (by decide +kernel) tK122
theorem tK120 : GK 120 8 := grow _ _ _ _ 120 7 (by decide +kernel) tK121
theorem tK119 : GK 119 9 := grow _ _ _ _ 119 8 (by decide +kernel) tK120
theorem tK118 : GK 118 10 := grow _ _ _ _ 118 9 (by decide +kernel) tK119
theorem tK117 : GK 117 11 := grow _ _ _ _ 117 10 (by decide +kernel) tK118
theorem tK116 : GK 116 12 := grow _ _ _ _ 116 11 (by decide +kernel) tK117
theorem tK115 : GK 115 13 := grow _ _ _ _ 115 12 (by decide +kernel) tK116
theorem tK114 : GK 114 14 := grow _ _ _ _ 114 13 (by decide +kernel) tK115
theorem tK113 : GK 113 15 := grow _ _ _ _ 113 14 (by decide +kernel) tK114
theorem tK112 : GK 112 16 := grow _ _ _ _ 112 15 (by decide +kernel) tK113
theorem tK111 : GK 111 17 := grow _ _ _ _ 111 16 (by decide +kernel) tK112
theorem tK110 : GK 110 18 := grow _ _ _ _ 110 17 (by decide +kernel) tK111
theorem tK109 : GK 109 19 := grow _ _ _ _ 109 18 (by decide +kernel) tK110
theorem tK108 : GK 108 20 := grow _ _ _ _ 108 19 (by decide +kernel) tK109
theorem tK107 : GK 107 21 := grow _ _ _ _ 107 20 (by decide +kernel) tK108
theorem tK106 : GK 106 22 := grow _ _ _ _ 106 21 (by decide +kernel) tK107
theorem tK105 : GK 105 23 := grow _ _ _ _ 105 22 (by decide +kernel) tK106
theorem tK104 : GK 104 24 := grow _ _ _ _ 104 23 (by decide +kernel) tK105
theorem tK103 : GK 103 25 := grow _ _ _ _ 103 24 (by decide +kernel) tK104
theorem tK102 : GK 102 26 := grow _ _ _ _ 102 25 (by decide +kernel) tK103
theorem tK101 : GK 101 27 := grow _ _ _ _ 101 26 (by decide +kernel) tK102
theorem tK100 : GK 100 28 := grow _ _ _ _ 100 27 (by decide +kernel) tK101
theorem tK99 : GK 99 29 := grow _ _ _ _ 99 28 (by decide +kernel) tK100
theorem tK98 : GK 98 30 := grow _ _ _ _ 98 29 (by decide +kernel) tK99
theorem tK97 : GK 97 31 := grow _ _ _ _ 97 30 (by decide +kernel) tK98
theorem tK96 : GK 96 32 := grow _ _ _ _ 96 31 (by decide +kernel) tK97
theorem tK95 : GK 95 33 := grow _ _ _ _ 95 32 (by decide +kernel) tK96
theorem tK94 : GK 94 34 := grow _ _ _ _ 94 33 (by decide +kernel) tK95
theorem tK93 : GK 93 35 := grow _ _ _ _ 93 34 (by decide +kernel) tK94
theorem tK92 : GK 92 36 := grow _ _ _ _ 92 35 (by decide +kernel) tK93
theorem tK91 : GK 91 37 := grow _ _ _ _ 91 36 (by decide +kernel) tK92
theorem tK90 : GK 90 38 := grow _ _ _ _ 90 37 (by decide +kernel) tK91
theorem tK89 : GK 89 39 := grow _ _ _ _ 89 38 (by decide +kernel) tK90
theorem tK88 : GK 88 40 := grow _ _ _ _ 88 39 (by decide +kernel) tK89
theorem tK87 : GK 87 41 := grow _ _ _ _ 87 40 (by decide +kernel) tK88
theorem tK86 : GK 86 42 := grow _ _ _ _ 86 41 (by decide +kernel) tK87
theorem tK85 : GK 85 43 := grow _ _ _ _ 85 42 (by decide +kernel) tK86
theorem tK84 : GK 84 44 := grow _ _ _ _ 84 43 (by decide +kernel) tK85
theorem tK83 : GK 83 45 := grow _ _ _ _ 83 44 (by decide +kernel) tK84
theorem tK82 : GK 82 46 := grow _ _ _ _ 82 45 (by decide +kernel) tK83
theorem tK81 : GK 81 47 := grow _ _ _ _ 81 46 (by decide +kernel) tK82
theorem tK80 : GK 80 48 := grow _ _ _ _ 80 47 (by decide +kernel) tK81
theorem tK79 : GK 79 49 := grow _ _ _ _ 79 48 (by decide +kernel) tK80
theorem tK78 : GK 78 50 := grow _ _ _ _ 78 49 (by decide +kernel) tK79
theorem tK77 : GK 77 51 := grow _ _ _ _ 77 50 (by decide +kernel) tK78
theorem tK76 : GK 76 52 := grow _ _ _ _ 76 51 (by decide +kernel) tK77
theorem tK75 : GK 75 53 := grow _ _ _ _ 75 52 (by decide +kernel) tK76
theorem tK74 : GK 74 54 := grow _ _ _ _ 74 53 (by decide +kernel) tK75
theorem tK73 : GK 73 55 := grow _ _ _ _ 73 54 (by decide +kernel) tK74
theorem tK72 : GK 72 56 := grow _ _ _ _ 72 55 (by decide +kernel) tK73
theorem tK71 : GK 71 57 := grow _ _ _ _ 71 56 (by decide +kernel) tK72
theorem tK70 : GK 70 58 := grow _ _ _ _ 70 57 (by decide +kernel) tK71
theorem tK69 : GK 69 59 := grow _ _ _ _ 69 58 (by decide +kernel) tK70
theorem tK68 : GK 68 60 := grow _ _ _ _ 68 59 (by decide +kernel) tK69
theorem tK67 : GK 67 61 := grow _ _ _ _ 67 60 (by decide +kernel) tK68
theorem tK66 : GK 66 62 := grow _ _ _ _ 66 61 (by decide +kernel) tK67
theorem tK65 : GK 65 63 := grow _ _ _ _ 65 62 (by decide +kernel) tK66
theorem tK64 : GK 64 64 := grow _ _ _ _ 64 63 (by decide +kernel) tK65
theorem tK63 : GK 63 65 := grow _ _ _ _ 63 64 (by decide +kernel) tK64
theorem tK62 : GK 62 66 := grow _ _ _ _ 62 65 (by decide +kernel) tK63
theorem tK61 : GK 61 67 := grow _ _ _ _ 61 66 (by decide +kernel) tK62
theorem tK60 : GK 60 68 := grow _ _ _ _ 60 67 (by decide +kernel) tK61
theorem tK59 : GK 59 69 := grow _ _ _ _ 59 68 (by decide +kernel) tK60
theorem tK58 : GK 58 70 := grow _ _ _ _ 58 69 (by decide +kernel) tK59
theorem tK57 : GK 57 71 := grow _ _ _ _ 57 70 (by decide +kernel) tK58
theorem tK56 : GK 56 72 := grow _ _ _ _ 56 71 (by decide +kernel) tK57
theorem tK55 : GK 55 73 := grow _ _ _ _ 55 72 (by decide +kernel) tK56
theorem tK54 : GK 54 74 := grow _ _ _ _ 54 73 (by decide +kernel) tK55
theorem tK53 : GK 53 75 := grow _ _ _ _ 53 74 (by decide +kernel) tK54
theorem tK52 : GK 52 76 := grow _ _ _ _ 52 75 (by decide +kernel) tK53
theorem tK51 : GK 51 77 := grow _ _ _ _ 51 76 (by decide +kernel) tK52
theorem tK50 : GK 50 78 := grow _ _ _ _ 50 77 (by decide +kernel) tK51
theorem tK49 : GK 49 79 := grow _ _ _ _ 49 78 (by decide +kernel) tK50
theorem tK48 : GK 48 80 := grow _ _ _ _ 48 79 (by decide +kernel) tK49
theorem tK47 : GK 47 81 := grow _ _ _ _ 47 80 (by decide +kernel) tK48
theorem tK46 : GK 46 82 := grow _ _ _ _ 46 81 (by decide +kernel) tK47
theorem tK45 : GK 45 83 := grow _ _ _ _ 45 82 (by decide +kernel) tK46
theorem tK44 : GK 44 84 := grow _ _ _ _ 44 83 (by decide +kernel) tK45
theorem tK43 : GK 43 85 := grow _ _ _ _ 43 84 (by decide +kernel) tK44
theorem tK42 : GK 42 86 := grow _ _ _ _ 42 85 (by decide +kernel) tK43
theorem tK41 : GK 41 87 := grow _ _ _ _ 41 86 (by decide +kernel) tK42
theorem tK40 : GK 40 88 := grow _ _ _ _ 40 87 (by decide +kernel) tK41
theorem tK39 : GK 39 89 := grow _ _ _ _ 39 88 (by decide +kernel) tK40
theorem tK38 : GK 38 90 := grow _ _ _ _ 38 89 (by decide +kernel) tK39
theorem tK37 : GK 37 91 := grow _ _ _ _ 37 90 (by decide +kernel) tK38
theorem tK36 : GK 36 92 := grow _ _ _ _ 36 91 (by decide +kernel) tK37
theorem tK35 : GK 35 93 := grow _ _ _ _ 35 92 (by decide +kernel) tK36
theorem tK34 : GK 34 94 := grow _ _ _ _ 34 93 (by decide +kernel) tK35
theorem tK33 : GK 33 95 := grow _ _ _ _ 33 94 (by decide +kernel) tK34
theorem tK32 : GK 32 96 := grow _ _ _ _ 32 95 (by decide +kernel) tK33
theorem tK31 : GK 31 97 := grow _ _ _ _ 31 96 (by decide +kernel) tK32
theorem tK30 : GK 30 98 := grow _ _ _ _ 30 97 (by decide +kernel) tK31
theorem tK29 : GK 29 99 := grow _ _ _ _ 29 98 (by decide +kernel) tK30
theorem tK28 : GK 28 100 := grow _ _ _ _ 28 99 (by decide +kernel) tK29
theorem tK27 : GK 27 101 := grow _ _ _ _ 27 100 (by decide +kernel) tK28
theorem tK26 : GK 26 102 := grow _ _ _ _ 26 101 (by decide +kernel) tK27
theorem tK25 : GK 25 103 := grow _ _ _ _ 25 102 (by decide +kernel) tK26
theorem tK24 : GK 24 104 := grow _ _ _ _ 24 103 (by decide +kernel) tK25
theorem tK23 : GK 23 105 := grow _ _ _ _ 23 104 (by decide +kernel) tK24
theorem tK22 : GK 22 106 := grow _ _ _ _ 22 105 (by decide +kernel) tK23
theorem tK21 : GK 21 107 := grow _ _ _ _ 21 106 (by decide +kernel) tK22
theorem tK20 : GK 20 108 := grow _ _ _ _ 20 107 (by decide +kernel) tK21
theorem tK19 : GK 19 109 := grow _ _ _ _ 19 108 (by decide +kernel) tK20
theorem tK18 : GK 18 110 := grow _ _ _ _ 18 109 (by decide +kernel) tK19
theorem tK17 : GK 17 111 := grow _ _ _ _ 17 110 (by decide +kernel) tK18
theorem tK16 : GK 16 112 := grow _ _ _ _ 16 111 (by decide +kernel) tK17
theorem tK15 : GK 15 113 := grow _ _ _ _ 15 112 (by decide +kernel) tK16
theorem tK14 : GK 14 114 := grow _ _ _ _ 14 113 (by decide +kernel) tK15
theorem tK13 : GK 13 115 := grow _ _ _ _ 13 114 (by decide +kernel) tK14
theorem tK12 : GK 12 116 := grow _ _ _ _ 12 115 (by decide +kernel) tK13
theorem tK11 : GK 11 117 := grow _ _ _ _ 11 116 (by decide +kernel) tK12
theorem tK10 : GK 10 118 := grow _ _ _ _ 10 117 (by decide +kernel) tK11
theorem tK9 : GK 9 119 := grow _ _ _ _ 9 118 (by decide +kernel) tK10
theorem tK8 : GK 8 120 := grow _ _ _ _ 8 119 (by decide +kernel) tK9
theorem tK7 : GK 7 121 := grow _ _ _ _ 7 120 (by decide +kernel) tK8
theorem tK6 : GK 6 122 := grow _ _ _ _ 6 121 (by decide +kernel) tK7
theorem tK5 : GK 5 123 := grow _ _ _ _ 5 122 (by decide +kernel) tK6
theorem tK4 : GK 4 124 := grow _ _ _ _ 4 123 (by decide +kernel) tK5
theorem tK3 : GK 3 125 := grow _ _ _ _ 3 124 (by decide +kernel) tK4
theorem tK2 : GK 2 126 := grow _ _ _ _ 2 125 (by decide +kernel) tK3
theorem tK1 : GK 1 127 := grow _ _ _ _ 1 126 (by decide +kernel) tK2
theorem tK0 : GK 0 128 := grow _ _ _ _ 0 127 (by decide +kernel) tK1
theorem hK : Holds 33554432 128 [m13,m11,m5,m7,m6,m10,m14,m9,m12,m8] rK := stage _ _ (by decide) _ _ _ _ hJ tK0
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
  dsimp only [fL0,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL1 : Nat := (show Entry (keep (fL0 wK1 wK0 ||| fL1 wK0 0)) from by
  dsimp only [fL0,fL1,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL2 : Nat := (show Entry (keep (fL0 wK2 wK1 ||| fL1 wK1 wK0 ||| fL2 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL3 : Nat := (show Entry (keep (fL0 wK3 wK2 ||| fL1 wK2 wK1 ||| fL2 wK1 wK0 ||| fL3 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL3,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL4 : Nat := (show Entry (keep (fL0 wK4 wK3 ||| fL1 wK3 wK2 ||| fL2 wK2 wK1 ||| fL3 wK1 wK0 ||| fL4 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL3,fL4,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL5 : Nat := (show Entry (keep (fL0 wK5 wK4 ||| fL1 wK4 wK3 ||| fL2 wK3 wK2 ||| fL3 wK2 wK1 ||| fL4 wK1 wK0 ||| fL5 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL3,fL4,fL5,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL6 : Nat := (show Entry (keep (fL0 wK6 wK5 ||| fL1 wK5 wK4 ||| fL2 wK4 wK3 ||| fL3 wK3 wK2 ||| fL4 wK2 wK1 ||| fL5 wK1 wK0 ||| fL6 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL3,fL4,fL5,fL6,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL7 : Nat := (show Entry (keep (fL0 wK7 wK6 ||| fL1 wK6 wK5 ||| fL2 wK5 wK4 ||| fL3 wK4 wK3 ||| fL4 wK3 wK2 ||| fL5 wK2 wK1 ||| fL6 wK1 wK0 ||| fL7 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL3,fL4,fL5,fL6,fL7,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL8 : Nat := (show Entry (keep (fL0 wK8 wK7 ||| fL1 wK7 wK6 ||| fL2 wK6 wK5 ||| fL3 wK5 wK4 ||| fL4 wK4 wK3 ||| fL5 wK3 wK2 ||| fL6 wK2 wK1 ||| fL7 wK1 wK0 ||| fL8 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL3,fL4,fL5,fL6,fL7,fL8,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL9 : Nat := (show Entry (keep (fL0 wK9 wK8 ||| fL1 wK8 wK7 ||| fL2 wK7 wK6 ||| fL3 wK6 wK5 ||| fL4 wK5 wK4 ||| fL5 wK4 wK3 ||| fL6 wK3 wK2 ||| fL7 wK2 wK1 ||| fL8 wK1 wK0 ||| fL9 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL3,fL4,fL5,fL6,fL7,fL8,fL9,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL10 : Nat := (show Entry (keep (fL0 wK10 wK9 ||| fL1 wK9 wK8 ||| fL2 wK8 wK7 ||| fL3 wK7 wK6 ||| fL4 wK6 wK5 ||| fL5 wK5 wK4 ||| fL6 wK4 wK3 ||| fL7 wK3 wK2 ||| fL8 wK2 wK1 ||| fL9 wK1 wK0 ||| fL10 wK0 0)) from by
  dsimp only [fL0,fL1,fL10,fL2,fL3,fL4,fL5,fL6,fL7,fL8,fL9,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL11 : Nat := (show Entry (keep (fL1 wK10 wK9 ||| fL2 wK9 wK8 ||| fL3 wK8 wK7 ||| fL4 wK7 wK6 ||| fL5 wK6 wK5 ||| fL6 wK5 wK4 ||| fL7 wK4 wK3 ||| fL8 wK3 wK2 ||| fL9 wK2 wK1 ||| fL10 wK1 wK0 ||| fL11 wK0 0)) from by
  dsimp only [fL1,fL10,fL11,fL2,fL3,fL4,fL5,fL6,fL7,fL8,fL9,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL12 : Nat := (show Entry (keep (fL1 0 wK10 ||| fL2 wK10 wK9 ||| fL3 wK9 wK8 ||| fL4 wK8 wK7 ||| fL5 wK7 wK6 ||| fL6 wK6 wK5 ||| fL7 wK5 wK4 ||| fL8 wK4 wK3 ||| fL9 wK3 wK2 ||| fL10 wK2 wK1 ||| fL11 wK1 wK0 ||| fL12 wK0 0)) from by
  dsimp only [fL1,fL10,fL11,fL12,fL2,fL3,fL4,fL5,fL6,fL7,fL8,fL9,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL13 : Nat := (show Entry (keep (fL3 wK10 wK9 ||| fL4 wK9 wK8 ||| fL5 wK8 wK7 ||| fL6 wK7 wK6 ||| fL7 wK6 wK5 ||| fL8 wK5 wK4 ||| fL9 wK4 wK3 ||| fL10 wK3 wK2 ||| fL11 wK2 wK1 ||| fL12 wK1 wK0 ||| fL13 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL3,fL4,fL5,fL6,fL7,fL8,fL9,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL14 : Nat := (show Entry (keep (fL3 0 wK10 ||| fL4 wK10 wK9 ||| fL5 wK9 wK8 ||| fL6 wK8 wK7 ||| fL7 wK7 wK6 ||| fL8 wK6 wK5 ||| fL9 wK5 wK4 ||| fL10 wK4 wK3 ||| fL11 wK3 wK2 ||| fL12 wK2 wK1 ||| fL13 wK1 wK0 ||| fL14 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL3,fL4,fL5,fL6,fL7,fL8,fL9,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL15 : Nat := (show Entry (keep (fL5 wK10 wK9 ||| fL6 wK9 wK8 ||| fL7 wK8 wK7 ||| fL8 wK7 wK6 ||| fL9 wK6 wK5 ||| fL10 wK5 wK4 ||| fL11 wK4 wK3 ||| fL12 wK3 wK2 ||| fL13 wK2 wK1 ||| fL14 wK1 wK0 ||| fL15 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL5,fL6,fL7,fL8,fL9,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL16 : Nat := (show Entry (keep (fL6 wK10 wK9 ||| fL7 wK9 wK8 ||| fL8 wK8 wK7 ||| fL9 wK7 wK6 ||| fL10 wK6 wK5 ||| fL11 wK5 wK4 ||| fL12 wK4 wK3 ||| fL13 wK3 wK2 ||| fL14 wK2 wK1 ||| fL15 wK1 wK0 ||| fL16 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL6,fL7,fL8,fL9,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL17 : Nat := (show Entry (keep (fL7 wK10 wK9 ||| fL8 wK9 wK8 ||| fL9 wK8 wK7 ||| fL10 wK7 wK6 ||| fL11 wK6 wK5 ||| fL12 wK5 wK4 ||| fL13 wK4 wK3 ||| fL14 wK3 wK2 ||| fL15 wK2 wK1 ||| fL16 wK1 wK0 ||| fL17 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL7,fL8,fL9,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL18 : Nat := (show Entry (keep (fL8 wK10 wK9 ||| fL9 wK9 wK8 ||| fL10 wK8 wK7 ||| fL11 wK7 wK6 ||| fL12 wK6 wK5 ||| fL13 wK5 wK4 ||| fL14 wK4 wK3 ||| fL15 wK3 wK2 ||| fL16 wK2 wK1 ||| fL17 wK1 wK0 ||| fL18 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL8,fL9,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL19 : Nat := (show Entry (keep (fL9 wK10 wK9 ||| fL10 wK9 wK8 ||| fL11 wK8 wK7 ||| fL12 wK7 wK6 ||| fL13 wK6 wK5 ||| fL14 wK5 wK4 ||| fL15 wK4 wK3 ||| fL16 wK3 wK2 ||| fL17 wK2 wK1 ||| fL18 wK1 wK0 ||| fL19 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL9,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL20 : Nat := (show Entry (keep (fL10 wK10 wK9 ||| fL11 wK9 wK8 ||| fL12 wK8 wK7 ||| fL13 wK7 wK6 ||| fL14 wK6 wK5 ||| fL15 wK5 wK4 ||| fL16 wK4 wK3 ||| fL17 wK3 wK2 ||| fL18 wK2 wK1 ||| fL19 wK1 wK0 ||| fL20 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL21 : Nat := (show Entry (keep (fL11 wK10 wK9 ||| fL12 wK9 wK8 ||| fL13 wK8 wK7 ||| fL14 wK7 wK6 ||| fL15 wK6 wK5 ||| fL16 wK5 wK4 ||| fL17 wK4 wK3 ||| fL18 wK3 wK2 ||| fL19 wK2 wK1 ||| fL20 wK1 wK0 ||| fL21 wK0 0)) from by
  dsimp only [fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL22 : Nat := (show Entry (keep (fL12 wK10 wK9 ||| fL13 wK9 wK8 ||| fL14 wK8 wK7 ||| fL15 wK7 wK6 ||| fL16 wK6 wK5 ||| fL17 wK5 wK4 ||| fL18 wK4 wK3 ||| fL19 wK3 wK2 ||| fL20 wK2 wK1 ||| fL21 wK1 wK0 ||| fL22 wK0 0)) from by
  dsimp only [fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL23 : Nat := (show Entry (keep (fL12 0 wK10 ||| fL13 wK10 wK9 ||| fL14 wK9 wK8 ||| fL15 wK8 wK7 ||| fL16 wK7 wK6 ||| fL17 wK6 wK5 ||| fL18 wK5 wK4 ||| fL19 wK4 wK3 ||| fL20 wK3 wK2 ||| fL21 wK2 wK1 ||| fL22 wK1 wK0 ||| fL23 wK0 0)) from by
  dsimp only [fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL24 : Nat := (show Entry (keep (fL14 wK10 wK9 ||| fL15 wK9 wK8 ||| fL16 wK8 wK7 ||| fL17 wK7 wK6 ||| fL18 wK6 wK5 ||| fL19 wK5 wK4 ||| fL20 wK4 wK3 ||| fL21 wK3 wK2 ||| fL22 wK2 wK1 ||| fL23 wK1 wK0 ||| fL24 wK0 0)) from by
  dsimp only [fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL25 : Nat := (show Entry (keep (fL15 wK10 wK9 ||| fL16 wK9 wK8 ||| fL17 wK8 wK7 ||| fL18 wK7 wK6 ||| fL19 wK6 wK5 ||| fL20 wK5 wK4 ||| fL21 wK4 wK3 ||| fL22 wK3 wK2 ||| fL23 wK2 wK1 ||| fL24 wK1 wK0 ||| fL25 wK0 0)) from by
  dsimp only [fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL26 : Nat := (show Entry (keep (fL16 wK10 wK9 ||| fL17 wK9 wK8 ||| fL18 wK8 wK7 ||| fL19 wK7 wK6 ||| fL20 wK6 wK5 ||| fL21 wK5 wK4 ||| fL22 wK4 wK3 ||| fL23 wK3 wK2 ||| fL24 wK2 wK1 ||| fL25 wK1 wK0 ||| fL26 wK0 0)) from by
  dsimp only [fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL27 : Nat := (show Entry (keep (fL16 0 wK10 ||| fL17 wK10 wK9 ||| fL18 wK9 wK8 ||| fL19 wK8 wK7 ||| fL20 wK7 wK6 ||| fL21 wK6 wK5 ||| fL22 wK5 wK4 ||| fL23 wK4 wK3 ||| fL24 wK3 wK2 ||| fL25 wK2 wK1 ||| fL26 wK1 wK0 ||| fL27 wK0 0)) from by
  dsimp only [fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL28 : Nat := (show Entry (keep (fL18 wK10 wK9 ||| fL19 wK9 wK8 ||| fL20 wK8 wK7 ||| fL21 wK7 wK6 ||| fL22 wK6 wK5 ||| fL23 wK5 wK4 ||| fL24 wK4 wK3 ||| fL25 wK3 wK2 ||| fL26 wK2 wK1 ||| fL27 wK1 wK0 ||| fL28 wK0 0)) from by
  dsimp only [fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL29 : Nat := (show Entry (keep (fL19 wK10 wK9 ||| fL20 wK9 wK8 ||| fL21 wK8 wK7 ||| fL22 wK7 wK6 ||| fL23 wK6 wK5 ||| fL24 wK5 wK4 ||| fL25 wK4 wK3 ||| fL26 wK3 wK2 ||| fL27 wK2 wK1 ||| fL28 wK1 wK0 ||| fL29 wK0 0)) from by
  dsimp only [fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL30 : Nat := (show Entry (keep (fL20 wK10 wK9 ||| fL21 wK9 wK8 ||| fL22 wK8 wK7 ||| fL23 wK7 wK6 ||| fL24 wK6 wK5 ||| fL25 wK5 wK4 ||| fL26 wK4 wK3 ||| fL27 wK3 wK2 ||| fL28 wK2 wK1 ||| fL29 wK1 wK0 ||| fL30 wK0 0)) from by
  dsimp only [fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL31 : Nat := (show Entry (keep (fL21 wK10 wK9 ||| fL22 wK9 wK8 ||| fL23 wK8 wK7 ||| fL24 wK7 wK6 ||| fL25 wK6 wK5 ||| fL26 wK5 wK4 ||| fL27 wK4 wK3 ||| fL28 wK3 wK2 ||| fL29 wK2 wK1 ||| fL30 wK1 wK0 ||| fL31 wK0 0)) from by
  dsimp only [fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL32 : Nat := (show Entry (keep (fL0 wK32 0 ||| fL22 wK10 wK9 ||| fL23 wK9 wK8 ||| fL24 wK8 wK7 ||| fL25 wK7 wK6 ||| fL26 wK6 wK5 ||| fL27 wK5 wK4 ||| fL28 wK4 wK3 ||| fL29 wK3 wK2 ||| fL30 wK2 wK1 ||| fL31 wK1 wK0 ||| fL32 wK0 0)) from by
  dsimp only [fL0,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL33 : Nat := (show Entry (keep (fL0 wK33 wK32 ||| fL1 wK32 0 ||| fL23 wK10 wK9 ||| fL24 wK9 wK8 ||| fL25 wK8 wK7 ||| fL26 wK7 wK6 ||| fL27 wK6 wK5 ||| fL28 wK5 wK4 ||| fL29 wK4 wK3 ||| fL30 wK3 wK2 ||| fL31 wK2 wK1 ||| fL32 wK1 wK0 ||| fL33 wK0 0)) from by
  dsimp only [fL0,fL1,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,fL33,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL34 : Nat := (show Entry (keep (fL0 wK34 wK33 ||| fL1 wK33 wK32 ||| fL2 wK32 0 ||| fL24 wK10 wK9 ||| fL25 wK9 wK8 ||| fL26 wK8 wK7 ||| fL27 wK7 wK6 ||| fL28 wK6 wK5 ||| fL29 wK5 wK4 ||| fL30 wK4 wK3 ||| fL31 wK3 wK2 ||| fL32 wK2 wK1 ||| fL33 wK1 wK0 ||| fL34 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,fL33,fL34,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL35 : Nat := (show Entry (keep (fL0 wK35 wK34 ||| fL1 wK34 wK33 ||| fL2 wK33 wK32 ||| fL3 wK32 0 ||| fL25 wK10 wK9 ||| fL26 wK9 wK8 ||| fL27 wK8 wK7 ||| fL28 wK7 wK6 ||| fL29 wK6 wK5 ||| fL30 wK5 wK4 ||| fL31 wK4 wK3 ||| fL32 wK3 wK2 ||| fL33 wK2 wK1 ||| fL34 wK1 wK0 ||| fL35 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL25,fL26,fL27,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL36 : Nat := (show Entry (keep (fL0 wK36 wK35 ||| fL1 wK35 wK34 ||| fL2 wK34 wK33 ||| fL3 wK33 wK32 ||| fL4 wK32 0 ||| fL26 wK10 wK9 ||| fL27 wK9 wK8 ||| fL28 wK8 wK7 ||| fL29 wK7 wK6 ||| fL30 wK6 wK5 ||| fL31 wK5 wK4 ||| fL32 wK4 wK3 ||| fL33 wK3 wK2 ||| fL34 wK2 wK1 ||| fL35 wK1 wK0 ||| fL36 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL26,fL27,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL4,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL37 : Nat := (show Entry (keep (fL0 wK37 wK36 ||| fL1 wK36 wK35 ||| fL2 wK35 wK34 ||| fL3 wK34 wK33 ||| fL4 wK33 wK32 ||| fL5 wK32 0 ||| fL27 wK10 wK9 ||| fL28 wK9 wK8 ||| fL29 wK8 wK7 ||| fL30 wK7 wK6 ||| fL31 wK6 wK5 ||| fL32 wK5 wK4 ||| fL33 wK4 wK3 ||| fL34 wK3 wK2 ||| fL35 wK2 wK1 ||| fL36 wK1 wK0 ||| fL37 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL27,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL4,fL5,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL38 : Nat := (show Entry (keep (fL0 wK38 wK37 ||| fL1 wK37 wK36 ||| fL2 wK36 wK35 ||| fL3 wK35 wK34 ||| fL4 wK34 wK33 ||| fL5 wK33 wK32 ||| fL6 wK32 0 ||| fL28 wK10 wK9 ||| fL29 wK9 wK8 ||| fL30 wK8 wK7 ||| fL31 wK7 wK6 ||| fL32 wK6 wK5 ||| fL33 wK5 wK4 ||| fL34 wK4 wK3 ||| fL35 wK3 wK2 ||| fL36 wK2 wK1 ||| fL37 wK1 wK0 ||| fL38 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL4,fL5,fL6,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL39 : Nat := (show Entry (keep (fL0 wK39 wK38 ||| fL1 wK38 wK37 ||| fL2 wK37 wK36 ||| fL3 wK36 wK35 ||| fL4 wK35 wK34 ||| fL5 wK34 wK33 ||| fL6 wK33 wK32 ||| fL7 wK32 0 ||| fL29 wK10 wK9 ||| fL30 wK9 wK8 ||| fL31 wK8 wK7 ||| fL32 wK7 wK6 ||| fL33 wK6 wK5 ||| fL34 wK5 wK4 ||| fL35 wK4 wK3 ||| fL36 wK3 wK2 ||| fL37 wK2 wK1 ||| fL38 wK1 wK0 ||| fL39 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL5,fL6,fL7,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL40 : Nat := (show Entry (keep (fL0 wK40 wK39 ||| fL1 wK39 wK38 ||| fL2 wK38 wK37 ||| fL3 wK37 wK36 ||| fL4 wK36 wK35 ||| fL5 wK35 wK34 ||| fL6 wK34 wK33 ||| fL7 wK33 wK32 ||| fL8 wK32 0 ||| fL30 wK10 wK9 ||| fL31 wK9 wK8 ||| fL32 wK8 wK7 ||| fL33 wK7 wK6 ||| fL34 wK6 wK5 ||| fL35 wK5 wK4 ||| fL36 wK4 wK3 ||| fL37 wK3 wK2 ||| fL38 wK2 wK1 ||| fL39 wK1 wK0 ||| fL40 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL5,fL6,fL7,fL8,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL41 : Nat := (show Entry (keep (fL0 wK41 wK40 ||| fL1 wK40 wK39 ||| fL2 wK39 wK38 ||| fL3 wK38 wK37 ||| fL4 wK37 wK36 ||| fL5 wK36 wK35 ||| fL6 wK35 wK34 ||| fL7 wK34 wK33 ||| fL8 wK33 wK32 ||| fL9 wK32 0 ||| fL31 wK10 wK9 ||| fL32 wK9 wK8 ||| fL33 wK8 wK7 ||| fL34 wK7 wK6 ||| fL35 wK6 wK5 ||| fL36 wK5 wK4 ||| fL37 wK4 wK3 ||| fL38 wK3 wK2 ||| fL39 wK2 wK1 ||| fL40 wK1 wK0 ||| fL41 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL3,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL5,fL6,fL7,fL8,fL9,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL42 : Nat := (show Entry (keep (fL0 wK42 wK41 ||| fL1 wK41 wK40 ||| fL2 wK40 wK39 ||| fL3 wK39 wK38 ||| fL4 wK38 wK37 ||| fL5 wK37 wK36 ||| fL6 wK36 wK35 ||| fL7 wK35 wK34 ||| fL8 wK34 wK33 ||| fL9 wK33 wK32 ||| fL10 wK32 0 ||| fL32 wK10 wK9 ||| fL33 wK9 wK8 ||| fL34 wK8 wK7 ||| fL35 wK7 wK6 ||| fL36 wK6 wK5 ||| fL37 wK5 wK4 ||| fL38 wK4 wK3 ||| fL39 wK3 wK2 ||| fL40 wK2 wK1 ||| fL41 wK1 wK0 ||| fL42 wK0 0)) from by
  dsimp only [fL0,fL1,fL10,fL2,fL3,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL5,fL6,fL7,fL8,fL9,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL43 : Nat := (show Entry (keep (fL1 wK42 wK41 ||| fL2 wK41 wK40 ||| fL3 wK40 wK39 ||| fL4 wK39 wK38 ||| fL5 wK38 wK37 ||| fL6 wK37 wK36 ||| fL7 wK36 wK35 ||| fL8 wK35 wK34 ||| fL9 wK34 wK33 ||| fL10 wK33 wK32 ||| fL11 wK32 0 ||| fL33 wK10 wK9 ||| fL34 wK9 wK8 ||| fL35 wK8 wK7 ||| fL36 wK7 wK6 ||| fL37 wK6 wK5 ||| fL38 wK5 wK4 ||| fL39 wK4 wK3 ||| fL40 wK3 wK2 ||| fL41 wK2 wK1 ||| fL42 wK1 wK0 ||| fL43 wK0 0)) from by
  dsimp only [fL1,fL10,fL11,fL2,fL3,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL5,fL6,fL7,fL8,fL9,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL44 : Nat := (show Entry (keep (fL2 wK42 wK41 ||| fL3 wK41 wK40 ||| fL4 wK40 wK39 ||| fL5 wK39 wK38 ||| fL6 wK38 wK37 ||| fL7 wK37 wK36 ||| fL8 wK36 wK35 ||| fL9 wK35 wK34 ||| fL10 wK34 wK33 ||| fL11 wK33 wK32 ||| fL12 wK32 0 ||| fL34 wK10 wK9 ||| fL35 wK9 wK8 ||| fL36 wK8 wK7 ||| fL37 wK7 wK6 ||| fL38 wK6 wK5 ||| fL39 wK5 wK4 ||| fL40 wK4 wK3 ||| fL41 wK3 wK2 ||| fL42 wK2 wK1 ||| fL43 wK1 wK0 ||| fL44 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL2,fL3,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL44,fL5,fL6,fL7,fL8,fL9,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL45 : Nat := (show Entry (keep (fL3 wK42 wK41 ||| fL4 wK41 wK40 ||| fL5 wK40 wK39 ||| fL6 wK39 wK38 ||| fL7 wK38 wK37 ||| fL8 wK37 wK36 ||| fL9 wK36 wK35 ||| fL10 wK35 wK34 ||| fL11 wK34 wK33 ||| fL12 wK33 wK32 ||| fL13 wK32 0 ||| fL35 wK10 wK9 ||| fL36 wK9 wK8 ||| fL37 wK8 wK7 ||| fL38 wK7 wK6 ||| fL39 wK6 wK5 ||| fL40 wK5 wK4 ||| fL41 wK4 wK3 ||| fL42 wK3 wK2 ||| fL43 wK2 wK1 ||| fL44 wK1 wK0 ||| fL45 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL3,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL44,fL45,fL5,fL6,fL7,fL8,fL9,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL46 : Nat := (show Entry (keep (fL4 wK42 wK41 ||| fL5 wK41 wK40 ||| fL6 wK40 wK39 ||| fL7 wK39 wK38 ||| fL8 wK38 wK37 ||| fL9 wK37 wK36 ||| fL10 wK36 wK35 ||| fL11 wK35 wK34 ||| fL12 wK34 wK33 ||| fL13 wK33 wK32 ||| fL14 wK32 0 ||| fL36 wK10 wK9 ||| fL37 wK9 wK8 ||| fL38 wK8 wK7 ||| fL39 wK7 wK6 ||| fL40 wK6 wK5 ||| fL41 wK5 wK4 ||| fL42 wK4 wK3 ||| fL43 wK3 wK2 ||| fL44 wK2 wK1 ||| fL45 wK1 wK0 ||| fL46 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL5,fL6,fL7,fL8,fL9,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL47 : Nat := (show Entry (keep (fL5 wK42 wK41 ||| fL6 wK41 wK40 ||| fL7 wK40 wK39 ||| fL8 wK39 wK38 ||| fL9 wK38 wK37 ||| fL10 wK37 wK36 ||| fL11 wK36 wK35 ||| fL12 wK35 wK34 ||| fL13 wK34 wK33 ||| fL14 wK33 wK32 ||| fL15 wK32 0 ||| fL37 wK10 wK9 ||| fL38 wK9 wK8 ||| fL39 wK8 wK7 ||| fL40 wK7 wK6 ||| fL41 wK6 wK5 ||| fL42 wK5 wK4 ||| fL43 wK4 wK3 ||| fL44 wK3 wK2 ||| fL45 wK2 wK1 ||| fL46 wK1 wK0 ||| fL47 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL37,fL38,fL39,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL5,fL6,fL7,fL8,fL9,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL48 : Nat := (show Entry (keep (fL6 wK42 wK41 ||| fL7 wK41 wK40 ||| fL8 wK40 wK39 ||| fL9 wK39 wK38 ||| fL10 wK38 wK37 ||| fL11 wK37 wK36 ||| fL12 wK36 wK35 ||| fL13 wK35 wK34 ||| fL14 wK34 wK33 ||| fL15 wK33 wK32 ||| fL16 wK32 0 ||| fL38 wK10 wK9 ||| fL39 wK9 wK8 ||| fL40 wK8 wK7 ||| fL41 wK7 wK6 ||| fL42 wK6 wK5 ||| fL43 wK5 wK4 ||| fL44 wK4 wK3 ||| fL45 wK3 wK2 ||| fL46 wK2 wK1 ||| fL47 wK1 wK0 ||| fL48 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL38,fL39,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL6,fL7,fL8,fL9,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL49 : Nat := (show Entry (keep (fL7 wK42 wK41 ||| fL8 wK41 wK40 ||| fL9 wK40 wK39 ||| fL10 wK39 wK38 ||| fL11 wK38 wK37 ||| fL12 wK37 wK36 ||| fL13 wK36 wK35 ||| fL14 wK35 wK34 ||| fL15 wK34 wK33 ||| fL16 wK33 wK32 ||| fL17 wK32 0 ||| fL39 wK10 wK9 ||| fL40 wK9 wK8 ||| fL41 wK8 wK7 ||| fL42 wK7 wK6 ||| fL43 wK6 wK5 ||| fL44 wK5 wK4 ||| fL45 wK4 wK3 ||| fL46 wK3 wK2 ||| fL47 wK2 wK1 ||| fL48 wK1 wK0 ||| fL49 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL39,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL7,fL8,fL9,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL50 : Nat := (show Entry (keep (fL8 wK42 wK41 ||| fL9 wK41 wK40 ||| fL10 wK40 wK39 ||| fL11 wK39 wK38 ||| fL12 wK38 wK37 ||| fL13 wK37 wK36 ||| fL14 wK36 wK35 ||| fL15 wK35 wK34 ||| fL16 wK34 wK33 ||| fL17 wK33 wK32 ||| fL18 wK32 0 ||| fL40 wK10 wK9 ||| fL41 wK9 wK8 ||| fL42 wK8 wK7 ||| fL43 wK7 wK6 ||| fL44 wK6 wK5 ||| fL45 wK5 wK4 ||| fL46 wK4 wK3 ||| fL47 wK3 wK2 ||| fL48 wK2 wK1 ||| fL49 wK1 wK0 ||| fL50 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL8,fL9,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL51 : Nat := (show Entry (keep (fL9 wK42 wK41 ||| fL10 wK41 wK40 ||| fL11 wK40 wK39 ||| fL12 wK39 wK38 ||| fL13 wK38 wK37 ||| fL14 wK37 wK36 ||| fL15 wK36 wK35 ||| fL16 wK35 wK34 ||| fL17 wK34 wK33 ||| fL18 wK33 wK32 ||| fL19 wK32 0 ||| fL41 wK10 wK9 ||| fL42 wK9 wK8 ||| fL43 wK8 wK7 ||| fL44 wK7 wK6 ||| fL45 wK6 wK5 ||| fL46 wK5 wK4 ||| fL47 wK4 wK3 ||| fL48 wK3 wK2 ||| fL49 wK2 wK1 ||| fL50 wK1 wK0 ||| fL51 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL9,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL52 : Nat := (show Entry (keep (fL10 wK42 wK41 ||| fL11 wK41 wK40 ||| fL12 wK40 wK39 ||| fL13 wK39 wK38 ||| fL14 wK38 wK37 ||| fL15 wK37 wK36 ||| fL16 wK36 wK35 ||| fL17 wK35 wK34 ||| fL18 wK34 wK33 ||| fL19 wK33 wK32 ||| fL20 wK32 0 ||| fL42 wK10 wK9 ||| fL43 wK9 wK8 ||| fL44 wK8 wK7 ||| fL45 wK7 wK6 ||| fL46 wK6 wK5 ||| fL47 wK5 wK4 ||| fL48 wK4 wK3 ||| fL49 wK3 wK2 ||| fL50 wK2 wK1 ||| fL51 wK1 wK0 ||| fL52 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL53 : Nat := (show Entry (keep (fL11 wK42 wK41 ||| fL12 wK41 wK40 ||| fL13 wK40 wK39 ||| fL14 wK39 wK38 ||| fL15 wK38 wK37 ||| fL16 wK37 wK36 ||| fL17 wK36 wK35 ||| fL18 wK35 wK34 ||| fL19 wK34 wK33 ||| fL20 wK33 wK32 ||| fL21 wK32 0 ||| fL43 wK10 wK9 ||| fL44 wK9 wK8 ||| fL45 wK8 wK7 ||| fL46 wK7 wK6 ||| fL47 wK6 wK5 ||| fL48 wK5 wK4 ||| fL49 wK4 wK3 ||| fL50 wK3 wK2 ||| fL51 wK2 wK1 ||| fL52 wK1 wK0 ||| fL53 wK0 0)) from by
  dsimp only [fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL54 : Nat := (show Entry (keep (fL12 wK42 wK41 ||| fL13 wK41 wK40 ||| fL14 wK40 wK39 ||| fL15 wK39 wK38 ||| fL16 wK38 wK37 ||| fL17 wK37 wK36 ||| fL18 wK36 wK35 ||| fL19 wK35 wK34 ||| fL20 wK34 wK33 ||| fL21 wK33 wK32 ||| fL22 wK32 0 ||| fL44 wK10 wK9 ||| fL45 wK9 wK8 ||| fL46 wK8 wK7 ||| fL47 wK7 wK6 ||| fL48 wK6 wK5 ||| fL49 wK5 wK4 ||| fL50 wK4 wK3 ||| fL51 wK3 wK2 ||| fL52 wK2 wK1 ||| fL53 wK1 wK0 ||| fL54 wK0 0)) from by
  dsimp only [fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL55 : Nat := (show Entry (keep (fL13 wK42 wK41 ||| fL14 wK41 wK40 ||| fL15 wK40 wK39 ||| fL16 wK39 wK38 ||| fL17 wK38 wK37 ||| fL18 wK37 wK36 ||| fL19 wK36 wK35 ||| fL20 wK35 wK34 ||| fL21 wK34 wK33 ||| fL22 wK33 wK32 ||| fL23 wK32 0 ||| fL45 wK10 wK9 ||| fL46 wK9 wK8 ||| fL47 wK8 wK7 ||| fL48 wK7 wK6 ||| fL49 wK6 wK5 ||| fL50 wK5 wK4 ||| fL51 wK4 wK3 ||| fL52 wK3 wK2 ||| fL53 wK2 wK1 ||| fL54 wK1 wK0 ||| fL55 wK0 0)) from by
  dsimp only [fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL56 : Nat := (show Entry (keep (fL14 wK42 wK41 ||| fL15 wK41 wK40 ||| fL16 wK40 wK39 ||| fL17 wK39 wK38 ||| fL18 wK38 wK37 ||| fL19 wK37 wK36 ||| fL20 wK36 wK35 ||| fL21 wK35 wK34 ||| fL22 wK34 wK33 ||| fL23 wK33 wK32 ||| fL24 wK32 0 ||| fL46 wK10 wK9 ||| fL47 wK9 wK8 ||| fL48 wK8 wK7 ||| fL49 wK7 wK6 ||| fL50 wK6 wK5 ||| fL51 wK5 wK4 ||| fL52 wK4 wK3 ||| fL53 wK3 wK2 ||| fL54 wK2 wK1 ||| fL55 wK1 wK0 ||| fL56 wK0 0)) from by
  dsimp only [fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL57 : Nat := (show Entry (keep (fL15 wK42 wK41 ||| fL16 wK41 wK40 ||| fL17 wK40 wK39 ||| fL18 wK39 wK38 ||| fL19 wK38 wK37 ||| fL20 wK37 wK36 ||| fL21 wK36 wK35 ||| fL22 wK35 wK34 ||| fL23 wK34 wK33 ||| fL24 wK33 wK32 ||| fL25 wK32 0 ||| fL47 wK10 wK9 ||| fL48 wK9 wK8 ||| fL49 wK8 wK7 ||| fL50 wK7 wK6 ||| fL51 wK6 wK5 ||| fL52 wK5 wK4 ||| fL53 wK4 wK3 ||| fL54 wK3 wK2 ||| fL55 wK2 wK1 ||| fL56 wK1 wK0 ||| fL57 wK0 0)) from by
  dsimp only [fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL58 : Nat := (show Entry (keep (fL16 wK42 wK41 ||| fL17 wK41 wK40 ||| fL18 wK40 wK39 ||| fL19 wK39 wK38 ||| fL20 wK38 wK37 ||| fL21 wK37 wK36 ||| fL22 wK36 wK35 ||| fL23 wK35 wK34 ||| fL24 wK34 wK33 ||| fL25 wK33 wK32 ||| fL26 wK32 0 ||| fL48 wK10 wK9 ||| fL49 wK9 wK8 ||| fL50 wK8 wK7 ||| fL51 wK7 wK6 ||| fL52 wK6 wK5 ||| fL53 wK5 wK4 ||| fL54 wK4 wK3 ||| fL55 wK3 wK2 ||| fL56 wK2 wK1 ||| fL57 wK1 wK0 ||| fL58 wK0 0)) from by
  dsimp only [fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL59 : Nat := (show Entry (keep (fL17 wK42 wK41 ||| fL18 wK41 wK40 ||| fL19 wK40 wK39 ||| fL20 wK39 wK38 ||| fL21 wK38 wK37 ||| fL22 wK37 wK36 ||| fL23 wK36 wK35 ||| fL24 wK35 wK34 ||| fL25 wK34 wK33 ||| fL26 wK33 wK32 ||| fL27 wK32 0 ||| fL49 wK10 wK9 ||| fL50 wK9 wK8 ||| fL51 wK8 wK7 ||| fL52 wK7 wK6 ||| fL53 wK6 wK5 ||| fL54 wK5 wK4 ||| fL55 wK4 wK3 ||| fL56 wK3 wK2 ||| fL57 wK2 wK1 ||| fL58 wK1 wK0 ||| fL59 wK0 0)) from by
  dsimp only [fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL60 : Nat := (show Entry (keep (fL18 wK42 wK41 ||| fL19 wK41 wK40 ||| fL20 wK40 wK39 ||| fL21 wK39 wK38 ||| fL22 wK38 wK37 ||| fL23 wK37 wK36 ||| fL24 wK36 wK35 ||| fL25 wK35 wK34 ||| fL26 wK34 wK33 ||| fL27 wK33 wK32 ||| fL28 wK32 0 ||| fL50 wK10 wK9 ||| fL51 wK9 wK8 ||| fL52 wK8 wK7 ||| fL53 wK7 wK6 ||| fL54 wK6 wK5 ||| fL55 wK5 wK4 ||| fL56 wK4 wK3 ||| fL57 wK3 wK2 ||| fL58 wK2 wK1 ||| fL59 wK1 wK0 ||| fL60 wK0 0)) from by
  dsimp only [fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL61 : Nat := (show Entry (keep (fL19 wK42 wK41 ||| fL20 wK41 wK40 ||| fL21 wK40 wK39 ||| fL22 wK39 wK38 ||| fL23 wK38 wK37 ||| fL24 wK37 wK36 ||| fL25 wK36 wK35 ||| fL26 wK35 wK34 ||| fL27 wK34 wK33 ||| fL28 wK33 wK32 ||| fL29 wK32 0 ||| fL51 wK10 wK9 ||| fL52 wK9 wK8 ||| fL53 wK8 wK7 ||| fL54 wK7 wK6 ||| fL55 wK6 wK5 ||| fL56 wK5 wK4 ||| fL57 wK4 wK3 ||| fL58 wK3 wK2 ||| fL59 wK2 wK1 ||| fL60 wK1 wK0 ||| fL61 wK0 0)) from by
  dsimp only [fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL62 : Nat := (show Entry (keep (fL20 wK42 wK41 ||| fL21 wK41 wK40 ||| fL22 wK40 wK39 ||| fL23 wK39 wK38 ||| fL24 wK38 wK37 ||| fL25 wK37 wK36 ||| fL26 wK36 wK35 ||| fL27 wK35 wK34 ||| fL28 wK34 wK33 ||| fL29 wK33 wK32 ||| fL30 wK32 0 ||| fL52 wK10 wK9 ||| fL53 wK9 wK8 ||| fL54 wK8 wK7 ||| fL55 wK7 wK6 ||| fL56 wK6 wK5 ||| fL57 wK5 wK4 ||| fL58 wK4 wK3 ||| fL59 wK3 wK2 ||| fL60 wK2 wK1 ||| fL61 wK1 wK0)) from by
  dsimp only [fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL63 : Nat := (show Entry (keep (fL21 wK42 wK41 ||| fL22 wK41 wK40 ||| fL23 wK40 wK39 ||| fL24 wK39 wK38 ||| fL25 wK38 wK37 ||| fL26 wK37 wK36 ||| fL27 wK36 wK35 ||| fL28 wK35 wK34 ||| fL29 wK34 wK33 ||| fL30 wK33 wK32 ||| fL31 wK32 0 ||| fL53 wK10 wK9 ||| fL54 wK9 wK8 ||| fL55 wK8 wK7 ||| fL56 wK7 wK6 ||| fL57 wK6 wK5 ||| fL58 wK5 wK4 ||| fL59 wK4 wK3 ||| fL60 wK3 wK2 ||| fL61 wK2 wK1 ||| fL63 wK0 0)) from by
  dsimp only [fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL63,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL64 : Nat := (show Entry (keep (fL0 wK64 0 ||| fL22 wK42 wK41 ||| fL23 wK41 wK40 ||| fL24 wK40 wK39 ||| fL25 wK39 wK38 ||| fL26 wK38 wK37 ||| fL27 wK37 wK36 ||| fL28 wK36 wK35 ||| fL29 wK35 wK34 ||| fL30 wK34 wK33 ||| fL31 wK33 wK32 ||| fL32 wK32 0 ||| fL54 wK10 wK9 ||| fL55 wK9 wK8 ||| fL56 wK8 wK7 ||| fL57 wK7 wK6 ||| fL58 wK6 wK5 ||| fL59 wK5 wK4 ||| fL60 wK4 wK3 ||| fL61 wK3 wK2 ||| fL63 wK1 wK0 ||| fL64 wK0 0)) from by
  dsimp only [fL0,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL63,fL64,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL65 : Nat := (show Entry (keep (fL0 wK65 wK64 ||| fL1 wK64 0 ||| fL23 wK42 wK41 ||| fL24 wK41 wK40 ||| fL25 wK40 wK39 ||| fL26 wK39 wK38 ||| fL27 wK38 wK37 ||| fL28 wK37 wK36 ||| fL29 wK36 wK35 ||| fL30 wK35 wK34 ||| fL31 wK34 wK33 ||| fL32 wK33 wK32 ||| fL33 wK32 0 ||| fL55 wK10 wK9 ||| fL56 wK9 wK8 ||| fL57 wK8 wK7 ||| fL58 wK7 wK6 ||| fL59 wK6 wK5 ||| fL60 wK5 wK4 ||| fL61 wK4 wK3 ||| fL63 wK2 wK1 ||| fL64 wK1 wK0 ||| fL65 wK0 0)) from by
  dsimp only [fL0,fL1,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,fL33,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL63,fL64,fL65,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL66 : Nat := (show Entry (keep (fL0 wK66 wK65 ||| fL1 wK65 wK64 ||| fL2 wK64 0 ||| fL24 wK42 wK41 ||| fL25 wK41 wK40 ||| fL26 wK40 wK39 ||| fL27 wK39 wK38 ||| fL28 wK38 wK37 ||| fL29 wK37 wK36 ||| fL30 wK36 wK35 ||| fL31 wK35 wK34 ||| fL32 wK34 wK33 ||| fL33 wK33 wK32 ||| fL34 wK32 0 ||| fL56 wK10 wK9 ||| fL57 wK9 wK8 ||| fL58 wK8 wK7 ||| fL59 wK7 wK6 ||| fL60 wK6 wK5 ||| fL61 wK5 wK4 ||| fL63 wK3 wK2 ||| fL64 wK2 wK1 ||| fL65 wK1 wK0 ||| fL66 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,fL33,fL34,fL56,fL57,fL58,fL59,fL60,fL61,fL63,fL64,fL65,fL66,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL67 : Nat := (show Entry (keep (fL0 wK67 wK66 ||| fL1 wK66 wK65 ||| fL2 wK65 wK64 ||| fL3 wK64 0 ||| fL25 wK42 wK41 ||| fL26 wK41 wK40 ||| fL27 wK40 wK39 ||| fL28 wK39 wK38 ||| fL29 wK38 wK37 ||| fL30 wK37 wK36 ||| fL31 wK36 wK35 ||| fL32 wK35 wK34 ||| fL33 wK34 wK33 ||| fL34 wK33 wK32 ||| fL35 wK32 0 ||| fL57 wK10 wK9 ||| fL58 wK9 wK8 ||| fL59 wK8 wK7 ||| fL60 wK7 wK6 ||| fL61 wK6 wK5 ||| fL63 wK4 wK3 ||| fL64 wK3 wK2 ||| fL65 wK2 wK1 ||| fL66 wK1 wK0 ||| fL67 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL25,fL26,fL27,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL57,fL58,fL59,fL60,fL61,fL63,fL64,fL65,fL66,fL67,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL68 : Nat := (show Entry (keep (fL0 wK68 wK67 ||| fL1 wK67 wK66 ||| fL2 wK66 wK65 ||| fL3 wK65 wK64 ||| fL4 wK64 0 ||| fL26 wK42 wK41 ||| fL27 wK41 wK40 ||| fL28 wK40 wK39 ||| fL29 wK39 wK38 ||| fL30 wK38 wK37 ||| fL31 wK37 wK36 ||| fL32 wK36 wK35 ||| fL33 wK35 wK34 ||| fL34 wK34 wK33 ||| fL35 wK33 wK32 ||| fL36 wK32 0 ||| fL58 wK10 wK9 ||| fL59 wK9 wK8 ||| fL60 wK8 wK7 ||| fL61 wK7 wK6 ||| fL63 wK5 wK4 ||| fL64 wK4 wK3 ||| fL65 wK3 wK2 ||| fL66 wK2 wK1 ||| fL67 wK1 wK0)) from by
  dsimp only [fL0,fL1,fL2,fL26,fL27,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL4,fL58,fL59,fL60,fL61,fL63,fL64,fL65,fL66,fL67,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL69 : Nat := (show Entry (keep (fL0 wK69 wK68 ||| fL1 wK68 wK67 ||| fL2 wK67 wK66 ||| fL3 wK66 wK65 ||| fL4 wK65 wK64 ||| fL5 wK64 0 ||| fL27 wK42 wK41 ||| fL28 wK41 wK40 ||| fL29 wK40 wK39 ||| fL30 wK39 wK38 ||| fL31 wK38 wK37 ||| fL32 wK37 wK36 ||| fL33 wK36 wK35 ||| fL34 wK35 wK34 ||| fL35 wK34 wK33 ||| fL36 wK33 wK32 ||| fL37 wK32 0 ||| fL59 wK10 wK9 ||| fL60 wK9 wK8 ||| fL61 wK8 wK7 ||| fL63 wK6 wK5 ||| fL64 wK5 wK4 ||| fL65 wK4 wK3 ||| fL66 wK3 wK2 ||| fL67 wK2 wK1 ||| fL69 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL27,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL4,fL5,fL59,fL60,fL61,fL63,fL64,fL65,fL66,fL67,fL69,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL70 : Nat := (show Entry (keep (fL0 wK70 wK69 ||| fL1 wK69 wK68 ||| fL2 wK68 wK67 ||| fL3 wK67 wK66 ||| fL4 wK66 wK65 ||| fL5 wK65 wK64 ||| fL6 wK64 0 ||| fL28 wK42 wK41 ||| fL29 wK41 wK40 ||| fL30 wK40 wK39 ||| fL31 wK39 wK38 ||| fL32 wK38 wK37 ||| fL33 wK37 wK36 ||| fL34 wK36 wK35 ||| fL35 wK35 wK34 ||| fL36 wK34 wK33 ||| fL37 wK33 wK32 ||| fL38 wK32 0 ||| fL60 wK10 wK9 ||| fL61 wK9 wK8 ||| fL63 wK7 wK6 ||| fL64 wK6 wK5 ||| fL65 wK5 wK4 ||| fL66 wK4 wK3 ||| fL67 wK3 wK2 ||| fL69 wK1 wK0 ||| fL70 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL4,fL5,fL6,fL60,fL61,fL63,fL64,fL65,fL66,fL67,fL69,fL70,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL71 : Nat := (show Entry (keep (fL0 wK71 wK70 ||| fL1 wK70 wK69 ||| fL2 wK69 wK68 ||| fL3 wK68 wK67 ||| fL4 wK67 wK66 ||| fL5 wK66 wK65 ||| fL6 wK65 wK64 ||| fL7 wK64 0 ||| fL29 wK42 wK41 ||| fL30 wK41 wK40 ||| fL31 wK40 wK39 ||| fL32 wK39 wK38 ||| fL33 wK38 wK37 ||| fL34 wK37 wK36 ||| fL35 wK36 wK35 ||| fL36 wK35 wK34 ||| fL37 wK34 wK33 ||| fL38 wK33 wK32 ||| fL39 wK32 0 ||| fL61 wK10 wK9 ||| fL63 wK8 wK7 ||| fL64 wK7 wK6 ||| fL65 wK6 wK5 ||| fL66 wK5 wK4 ||| fL67 wK4 wK3 ||| fL69 wK2 wK1 ||| fL70 wK1 wK0 ||| fL71 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL5,fL6,fL61,fL63,fL64,fL65,fL66,fL67,fL69,fL7,fL70,fL71,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL72 : Nat := (show Entry (keep (fL0 wK72 wK71 ||| fL1 wK71 wK70 ||| fL2 wK70 wK69 ||| fL3 wK69 wK68 ||| fL4 wK68 wK67 ||| fL5 wK67 wK66 ||| fL6 wK66 wK65 ||| fL7 wK65 wK64 ||| fL8 wK64 0 ||| fL30 wK42 wK41 ||| fL31 wK41 wK40 ||| fL32 wK40 wK39 ||| fL33 wK39 wK38 ||| fL34 wK38 wK37 ||| fL35 wK37 wK36 ||| fL36 wK36 wK35 ||| fL37 wK35 wK34 ||| fL38 wK34 wK33 ||| fL39 wK33 wK32 ||| fL40 wK32 0 ||| fL63 wK9 wK8 ||| fL64 wK8 wK7 ||| fL65 wK7 wK6 ||| fL66 wK6 wK5 ||| fL67 wK5 wK4 ||| fL69 wK3 wK2 ||| fL70 wK2 wK1 ||| fL71 wK1 wK0)) from by
  dsimp only [fL0,fL1,fL2,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL5,fL6,fL63,fL64,fL65,fL66,fL67,fL69,fL7,fL70,fL71,fL8,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL73 : Nat := (show Entry (keep (fL0 wK73 wK72 ||| fL1 wK72 wK71 ||| fL2 wK71 wK70 ||| fL3 wK70 wK69 ||| fL4 wK69 wK68 ||| fL5 wK68 wK67 ||| fL6 wK67 wK66 ||| fL7 wK66 wK65 ||| fL8 wK65 wK64 ||| fL9 wK64 0 ||| fL31 wK42 wK41 ||| fL32 wK41 wK40 ||| fL33 wK40 wK39 ||| fL34 wK39 wK38 ||| fL35 wK38 wK37 ||| fL36 wK37 wK36 ||| fL37 wK36 wK35 ||| fL38 wK35 wK34 ||| fL39 wK34 wK33 ||| fL40 wK33 wK32 ||| fL41 wK32 0 ||| fL63 wK10 wK9 ||| fL64 wK9 wK8 ||| fL65 wK8 wK7 ||| fL66 wK7 wK6 ||| fL67 wK6 wK5 ||| fL69 wK4 wK3 ||| fL70 wK3 wK2 ||| fL71 wK2 wK1 ||| fL73 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL3,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL5,fL6,fL63,fL64,fL65,fL66,fL67,fL69,fL7,fL70,fL71,fL73,fL8,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL74 : Nat := (show Entry (keep (fL0 0 wK73 ||| fL1 wK73 wK72 ||| fL2 wK72 wK71 ||| fL3 wK71 wK70 ||| fL4 wK70 wK69 ||| fL5 wK69 wK68 ||| fL6 wK68 wK67 ||| fL7 wK67 wK66 ||| fL8 wK66 wK65 ||| fL9 wK65 wK64 ||| fL10 wK64 0 ||| fL32 wK42 wK41 ||| fL33 wK41 wK40 ||| fL34 wK40 wK39 ||| fL35 wK39 wK38 ||| fL36 wK38 wK37 ||| fL37 wK37 wK36 ||| fL38 wK36 wK35 ||| fL39 wK35 wK34 ||| fL40 wK34 wK33 ||| fL41 wK33 wK32 ||| fL42 wK32 0 ||| fL64 wK10 wK9 ||| fL65 wK9 wK8 ||| fL66 wK8 wK7 ||| fL67 wK7 wK6 ||| fL69 wK5 wK4 ||| fL70 wK4 wK3 ||| fL71 wK3 wK2 ||| fL73 wK1 wK0 ||| fL74 wK0 0)) from by
  dsimp only [fL0,fL1,fL10,fL2,fL3,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL5,fL6,fL64,fL65,fL66,fL67,fL69,fL7,fL70,fL71,fL73,fL74,fL8,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL75 : Nat := (show Entry (keep (fL1 0 wK73 ||| fL2 wK73 wK72 ||| fL3 wK72 wK71 ||| fL4 wK71 wK70 ||| fL5 wK70 wK69 ||| fL6 wK69 wK68 ||| fL7 wK68 wK67 ||| fL8 wK67 wK66 ||| fL9 wK66 wK65 ||| fL10 wK65 wK64 ||| fL11 wK64 0 ||| fL33 wK42 wK41 ||| fL34 wK41 wK40 ||| fL35 wK40 wK39 ||| fL36 wK39 wK38 ||| fL37 wK38 wK37 ||| fL38 wK37 wK36 ||| fL39 wK36 wK35 ||| fL40 wK35 wK34 ||| fL41 wK34 wK33 ||| fL42 wK33 wK32 ||| fL43 wK32 0 ||| fL65 wK10 wK9 ||| fL66 wK9 wK8 ||| fL67 wK8 wK7 ||| fL69 wK6 wK5 ||| fL70 wK5 wK4 ||| fL71 wK4 wK3 ||| fL73 wK2 wK1 ||| fL74 wK1 wK0 ||| fL75 wK0 0)) from by
  dsimp only [fL1,fL10,fL11,fL2,fL3,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL5,fL6,fL65,fL66,fL67,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL8,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL76 : Nat := (show Entry (keep (fL2 0 wK73 ||| fL3 wK73 wK72 ||| fL4 wK72 wK71 ||| fL5 wK71 wK70 ||| fL6 wK70 wK69 ||| fL7 wK69 wK68 ||| fL8 wK68 wK67 ||| fL9 wK67 wK66 ||| fL10 wK66 wK65 ||| fL11 wK65 wK64 ||| fL12 wK64 0 ||| fL34 wK42 wK41 ||| fL35 wK41 wK40 ||| fL36 wK40 wK39 ||| fL37 wK39 wK38 ||| fL38 wK38 wK37 ||| fL39 wK37 wK36 ||| fL40 wK36 wK35 ||| fL41 wK35 wK34 ||| fL42 wK34 wK33 ||| fL43 wK33 wK32 ||| fL44 wK32 0 ||| fL66 wK10 wK9 ||| fL67 wK9 wK8 ||| fL69 wK7 wK6 ||| fL70 wK6 wK5 ||| fL71 wK5 wK4 ||| fL73 wK3 wK2 ||| fL74 wK2 wK1 ||| fL75 wK1 wK0)) from by
  dsimp only [fL10,fL11,fL12,fL2,fL3,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL44,fL5,fL6,fL66,fL67,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL8,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL77 : Nat := (show Entry (keep (fL3 0 wK73 ||| fL4 wK73 wK72 ||| fL5 wK72 wK71 ||| fL6 wK71 wK70 ||| fL7 wK70 wK69 ||| fL8 wK69 wK68 ||| fL9 wK68 wK67 ||| fL10 wK67 wK66 ||| fL11 wK66 wK65 ||| fL12 wK65 wK64 ||| fL13 wK64 0 ||| fL35 wK42 wK41 ||| fL36 wK41 wK40 ||| fL37 wK40 wK39 ||| fL38 wK39 wK38 ||| fL39 wK38 wK37 ||| fL40 wK37 wK36 ||| fL41 wK36 wK35 ||| fL42 wK35 wK34 ||| fL43 wK34 wK33 ||| fL44 wK33 wK32 ||| fL45 wK32 0 ||| fL67 wK10 wK9 ||| fL69 wK8 wK7 ||| fL70 wK7 wK6 ||| fL71 wK6 wK5 ||| fL73 wK4 wK3 ||| fL74 wK3 wK2 ||| fL75 wK2 wK1 ||| fL77 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL3,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL44,fL45,fL5,fL6,fL67,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL77,fL8,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL78 : Nat := (show Entry (keep (fL4 0 wK73 ||| fL5 wK73 wK72 ||| fL6 wK72 wK71 ||| fL7 wK71 wK70 ||| fL8 wK70 wK69 ||| fL9 wK69 wK68 ||| fL10 wK68 wK67 ||| fL11 wK67 wK66 ||| fL12 wK66 wK65 ||| fL13 wK65 wK64 ||| fL14 wK64 0 ||| fL36 wK42 wK41 ||| fL37 wK41 wK40 ||| fL38 wK40 wK39 ||| fL39 wK39 wK38 ||| fL40 wK38 wK37 ||| fL41 wK37 wK36 ||| fL42 wK36 wK35 ||| fL43 wK35 wK34 ||| fL44 wK34 wK33 ||| fL45 wK33 wK32 ||| fL46 wK32 0 ||| fL69 wK9 wK8 ||| fL70 wK8 wK7 ||| fL71 wK7 wK6 ||| fL73 wK5 wK4 ||| fL74 wK4 wK3 ||| fL75 wK3 wK2 ||| fL77 wK1 wK0 ||| fL78 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL5,fL6,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL77,fL78,fL8,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL79 : Nat := (show Entry (keep (fL5 0 wK73 ||| fL6 wK73 wK72 ||| fL7 wK72 wK71 ||| fL8 wK71 wK70 ||| fL9 wK70 wK69 ||| fL10 wK69 wK68 ||| fL11 wK68 wK67 ||| fL12 wK67 wK66 ||| fL13 wK66 wK65 ||| fL14 wK65 wK64 ||| fL15 wK64 0 ||| fL37 wK42 wK41 ||| fL38 wK41 wK40 ||| fL39 wK40 wK39 ||| fL40 wK39 wK38 ||| fL41 wK38 wK37 ||| fL42 wK37 wK36 ||| fL43 wK36 wK35 ||| fL44 wK35 wK34 ||| fL45 wK34 wK33 ||| fL46 wK33 wK32 ||| fL47 wK32 0 ||| fL69 wK10 wK9 ||| fL70 wK9 wK8 ||| fL71 wK8 wK7 ||| fL73 wK6 wK5 ||| fL74 wK5 wK4 ||| fL75 wK4 wK3 ||| fL77 wK2 wK1 ||| fL78 wK1 wK0 ||| fL79 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL37,fL38,fL39,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL5,fL6,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL77,fL78,fL79,fL8,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL80 : Nat := (show Entry (keep (fL6 0 wK73 ||| fL7 wK73 wK72 ||| fL8 wK72 wK71 ||| fL9 wK71 wK70 ||| fL10 wK70 wK69 ||| fL11 wK69 wK68 ||| fL12 wK68 wK67 ||| fL13 wK67 wK66 ||| fL14 wK66 wK65 ||| fL15 wK65 wK64 ||| fL16 wK64 0 ||| fL38 wK42 wK41 ||| fL39 wK41 wK40 ||| fL40 wK40 wK39 ||| fL41 wK39 wK38 ||| fL42 wK38 wK37 ||| fL43 wK37 wK36 ||| fL44 wK36 wK35 ||| fL45 wK35 wK34 ||| fL46 wK34 wK33 ||| fL47 wK33 wK32 ||| fL48 wK32 0 ||| fL70 wK10 wK9 ||| fL71 wK9 wK8 ||| fL73 wK7 wK6 ||| fL74 wK6 wK5 ||| fL75 wK5 wK4 ||| fL77 wK3 wK2 ||| fL78 wK2 wK1 ||| fL79 wK1 wK0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL38,fL39,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL6,fL7,fL70,fL71,fL73,fL74,fL75,fL77,fL78,fL79,fL8,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL81 : Nat := (show Entry (keep (fL7 0 wK73 ||| fL8 wK73 wK72 ||| fL9 wK72 wK71 ||| fL10 wK71 wK70 ||| fL11 wK70 wK69 ||| fL12 wK69 wK68 ||| fL13 wK68 wK67 ||| fL14 wK67 wK66 ||| fL15 wK66 wK65 ||| fL16 wK65 wK64 ||| fL17 wK64 0 ||| fL39 wK42 wK41 ||| fL40 wK41 wK40 ||| fL41 wK40 wK39 ||| fL42 wK39 wK38 ||| fL43 wK38 wK37 ||| fL44 wK37 wK36 ||| fL45 wK36 wK35 ||| fL46 wK35 wK34 ||| fL47 wK34 wK33 ||| fL48 wK33 wK32 ||| fL49 wK32 0 ||| fL71 wK10 wK9 ||| fL73 wK8 wK7 ||| fL74 wK7 wK6 ||| fL75 wK6 wK5 ||| fL77 wK4 wK3 ||| fL78 wK3 wK2 ||| fL79 wK2 wK1 ||| fL81 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL39,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL7,fL71,fL73,fL74,fL75,fL77,fL78,fL79,fL8,fL81,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL82 : Nat := (show Entry (keep (fL8 0 wK73 ||| fL9 wK73 wK72 ||| fL10 wK72 wK71 ||| fL11 wK71 wK70 ||| fL12 wK70 wK69 ||| fL13 wK69 wK68 ||| fL14 wK68 wK67 ||| fL15 wK67 wK66 ||| fL16 wK66 wK65 ||| fL17 wK65 wK64 ||| fL18 wK64 0 ||| fL40 wK42 wK41 ||| fL41 wK41 wK40 ||| fL42 wK40 wK39 ||| fL43 wK39 wK38 ||| fL44 wK38 wK37 ||| fL45 wK37 wK36 ||| fL46 wK36 wK35 ||| fL47 wK35 wK34 ||| fL48 wK34 wK33 ||| fL49 wK33 wK32 ||| fL50 wK32 0 ||| fL73 wK9 wK8 ||| fL74 wK8 wK7 ||| fL75 wK7 wK6 ||| fL77 wK5 wK4 ||| fL78 wK4 wK3 ||| fL79 wK3 wK2 ||| fL81 wK1 wK0 ||| fL82 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL73,fL74,fL75,fL77,fL78,fL79,fL8,fL81,fL82,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL83 : Nat := (show Entry (keep (fL9 0 wK73 ||| fL10 wK73 wK72 ||| fL11 wK72 wK71 ||| fL12 wK71 wK70 ||| fL13 wK70 wK69 ||| fL14 wK69 wK68 ||| fL15 wK68 wK67 ||| fL16 wK67 wK66 ||| fL17 wK66 wK65 ||| fL18 wK65 wK64 ||| fL19 wK64 0 ||| fL41 wK42 wK41 ||| fL42 wK41 wK40 ||| fL43 wK40 wK39 ||| fL44 wK39 wK38 ||| fL45 wK38 wK37 ||| fL46 wK37 wK36 ||| fL47 wK36 wK35 ||| fL48 wK35 wK34 ||| fL49 wK34 wK33 ||| fL50 wK33 wK32 ||| fL51 wK32 0 ||| fL73 wK10 wK9 ||| fL74 wK9 wK8 ||| fL75 wK8 wK7 ||| fL77 wK6 wK5 ||| fL78 wK5 wK4 ||| fL79 wK4 wK3 ||| fL81 wK2 wK1 ||| fL82 wK1 wK0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL73,fL74,fL75,fL77,fL78,fL79,fL81,fL82,fL9,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL84 : Nat := (show Entry (keep (fL10 0 wK73 ||| fL11 wK73 wK72 ||| fL12 wK72 wK71 ||| fL13 wK71 wK70 ||| fL14 wK70 wK69 ||| fL15 wK69 wK68 ||| fL16 wK68 wK67 ||| fL17 wK67 wK66 ||| fL18 wK66 wK65 ||| fL19 wK65 wK64 ||| fL20 wK64 0 ||| fL42 wK42 wK41 ||| fL43 wK41 wK40 ||| fL44 wK40 wK39 ||| fL45 wK39 wK38 ||| fL46 wK38 wK37 ||| fL47 wK37 wK36 ||| fL48 wK36 wK35 ||| fL49 wK35 wK34 ||| fL50 wK34 wK33 ||| fL51 wK33 wK32 ||| fL52 wK32 0 ||| fL74 wK10 wK9 ||| fL75 wK9 wK8 ||| fL77 wK7 wK6 ||| fL78 wK6 wK5 ||| fL79 wK5 wK4 ||| fL81 wK3 wK2 ||| fL82 wK2 wK1 ||| fL84 wK0 0)) from by
  dsimp only [fL10,fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL74,fL75,fL77,fL78,fL79,fL81,fL82,fL84,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL85 : Nat := (show Entry (keep (fL11 0 wK73 ||| fL12 wK73 wK72 ||| fL13 wK72 wK71 ||| fL14 wK71 wK70 ||| fL15 wK70 wK69 ||| fL16 wK69 wK68 ||| fL17 wK68 wK67 ||| fL18 wK67 wK66 ||| fL19 wK66 wK65 ||| fL20 wK65 wK64 ||| fL21 wK64 0 ||| fL43 wK42 wK41 ||| fL44 wK41 wK40 ||| fL45 wK40 wK39 ||| fL46 wK39 wK38 ||| fL47 wK38 wK37 ||| fL48 wK37 wK36 ||| fL49 wK36 wK35 ||| fL50 wK35 wK34 ||| fL51 wK34 wK33 ||| fL52 wK33 wK32 ||| fL53 wK32 0 ||| fL75 wK10 wK9 ||| fL77 wK8 wK7 ||| fL78 wK7 wK6 ||| fL79 wK6 wK5 ||| fL81 wK4 wK3 ||| fL82 wK3 wK2 ||| fL84 wK1 wK0 ||| fL85 wK0 0)) from by
  dsimp only [fL11,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL75,fL77,fL78,fL79,fL81,fL82,fL84,fL85,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL86 : Nat := (show Entry (keep (fL12 0 wK73 ||| fL13 wK73 wK72 ||| fL14 wK72 wK71 ||| fL15 wK71 wK70 ||| fL16 wK70 wK69 ||| fL17 wK69 wK68 ||| fL18 wK68 wK67 ||| fL19 wK67 wK66 ||| fL20 wK66 wK65 ||| fL21 wK65 wK64 ||| fL22 wK64 0 ||| fL44 wK42 wK41 ||| fL45 wK41 wK40 ||| fL46 wK40 wK39 ||| fL47 wK39 wK38 ||| fL48 wK38 wK37 ||| fL49 wK37 wK36 ||| fL50 wK36 wK35 ||| fL51 wK35 wK34 ||| fL52 wK34 wK33 ||| fL53 wK33 wK32 ||| fL54 wK32 0 ||| fL77 wK9 wK8 ||| fL78 wK8 wK7 ||| fL79 wK7 wK6 ||| fL81 wK5 wK4 ||| fL82 wK4 wK3 ||| fL84 wK2 wK1 ||| fL85 wK1 wK0)) from by
  dsimp only [fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL77,fL78,fL79,fL81,fL82,fL84,fL85,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL87 : Nat := (show Entry (keep (fL13 0 wK73 ||| fL14 wK73 wK72 ||| fL15 wK72 wK71 ||| fL16 wK71 wK70 ||| fL17 wK70 wK69 ||| fL18 wK69 wK68 ||| fL19 wK68 wK67 ||| fL20 wK67 wK66 ||| fL21 wK66 wK65 ||| fL22 wK65 wK64 ||| fL23 wK64 0 ||| fL45 wK42 wK41 ||| fL46 wK41 wK40 ||| fL47 wK40 wK39 ||| fL48 wK39 wK38 ||| fL49 wK38 wK37 ||| fL50 wK37 wK36 ||| fL51 wK36 wK35 ||| fL52 wK35 wK34 ||| fL53 wK34 wK33 ||| fL54 wK33 wK32 ||| fL55 wK32 0 ||| fL77 wK10 wK9 ||| fL78 wK9 wK8 ||| fL79 wK8 wK7 ||| fL81 wK6 wK5 ||| fL82 wK5 wK4 ||| fL84 wK3 wK2 ||| fL85 wK2 wK1 ||| fL87 wK0 0)) from by
  dsimp only [fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL77,fL78,fL79,fL81,fL82,fL84,fL85,fL87,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL88 : Nat := (show Entry (keep (fL14 0 wK73 ||| fL15 wK73 wK72 ||| fL16 wK72 wK71 ||| fL17 wK71 wK70 ||| fL18 wK70 wK69 ||| fL19 wK69 wK68 ||| fL20 wK68 wK67 ||| fL21 wK67 wK66 ||| fL22 wK66 wK65 ||| fL23 wK65 wK64 ||| fL24 wK64 0 ||| fL46 wK42 wK41 ||| fL47 wK41 wK40 ||| fL48 wK40 wK39 ||| fL49 wK39 wK38 ||| fL50 wK38 wK37 ||| fL51 wK37 wK36 ||| fL52 wK36 wK35 ||| fL53 wK35 wK34 ||| fL54 wK34 wK33 ||| fL55 wK33 wK32 ||| fL56 wK32 0 ||| fL78 wK10 wK9 ||| fL79 wK9 wK8 ||| fL81 wK7 wK6 ||| fL82 wK6 wK5 ||| fL84 wK4 wK3 ||| fL85 wK3 wK2 ||| fL87 wK1 wK0 ||| fL88 wK0 0)) from by
  dsimp only [fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL78,fL79,fL81,fL82,fL84,fL85,fL87,fL88,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL89 : Nat := (show Entry (keep (fL15 0 wK73 ||| fL16 wK73 wK72 ||| fL17 wK72 wK71 ||| fL18 wK71 wK70 ||| fL19 wK70 wK69 ||| fL20 wK69 wK68 ||| fL21 wK68 wK67 ||| fL22 wK67 wK66 ||| fL23 wK66 wK65 ||| fL24 wK65 wK64 ||| fL25 wK64 0 ||| fL47 wK42 wK41 ||| fL48 wK41 wK40 ||| fL49 wK40 wK39 ||| fL50 wK39 wK38 ||| fL51 wK38 wK37 ||| fL52 wK37 wK36 ||| fL53 wK36 wK35 ||| fL54 wK35 wK34 ||| fL55 wK34 wK33 ||| fL56 wK33 wK32 ||| fL57 wK32 0 ||| fL79 wK10 wK9 ||| fL81 wK8 wK7 ||| fL82 wK7 wK6 ||| fL84 wK5 wK4 ||| fL85 wK4 wK3 ||| fL87 wK2 wK1 ||| fL88 wK1 wK0)) from by
  dsimp only [fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL79,fL81,fL82,fL84,fL85,fL87,fL88,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL90 : Nat := (show Entry (keep (fL16 0 wK73 ||| fL17 wK73 wK72 ||| fL18 wK72 wK71 ||| fL19 wK71 wK70 ||| fL20 wK70 wK69 ||| fL21 wK69 wK68 ||| fL22 wK68 wK67 ||| fL23 wK67 wK66 ||| fL24 wK66 wK65 ||| fL25 wK65 wK64 ||| fL26 wK64 0 ||| fL48 wK42 wK41 ||| fL49 wK41 wK40 ||| fL50 wK40 wK39 ||| fL51 wK39 wK38 ||| fL52 wK38 wK37 ||| fL53 wK37 wK36 ||| fL54 wK36 wK35 ||| fL55 wK35 wK34 ||| fL56 wK34 wK33 ||| fL57 wK33 wK32 ||| fL58 wK32 0 ||| fL81 wK9 wK8 ||| fL82 wK8 wK7 ||| fL84 wK6 wK5 ||| fL85 wK5 wK4 ||| fL87 wK3 wK2 ||| fL88 wK2 wK1 ||| fL90 wK0 0)) from by
  dsimp only [fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL81,fL82,fL84,fL85,fL87,fL88,fL90,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL91 : Nat := (show Entry (keep (fL17 0 wK73 ||| fL18 wK73 wK72 ||| fL19 wK72 wK71 ||| fL20 wK71 wK70 ||| fL21 wK70 wK69 ||| fL22 wK69 wK68 ||| fL23 wK68 wK67 ||| fL24 wK67 wK66 ||| fL25 wK66 wK65 ||| fL26 wK65 wK64 ||| fL27 wK64 0 ||| fL49 wK42 wK41 ||| fL50 wK41 wK40 ||| fL51 wK40 wK39 ||| fL52 wK39 wK38 ||| fL53 wK38 wK37 ||| fL54 wK37 wK36 ||| fL55 wK36 wK35 ||| fL56 wK35 wK34 ||| fL57 wK34 wK33 ||| fL58 wK33 wK32 ||| fL59 wK32 0 ||| fL81 wK10 wK9 ||| fL82 wK9 wK8 ||| fL84 wK7 wK6 ||| fL85 wK6 wK5 ||| fL87 wK4 wK3 ||| fL88 wK3 wK2 ||| fL90 wK1 wK0 ||| fL91 wK0 0)) from by
  dsimp only [fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL81,fL82,fL84,fL85,fL87,fL88,fL90,fL91,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL92 : Nat := (show Entry (keep (fL18 0 wK73 ||| fL19 wK73 wK72 ||| fL20 wK72 wK71 ||| fL21 wK71 wK70 ||| fL22 wK70 wK69 ||| fL23 wK69 wK68 ||| fL24 wK68 wK67 ||| fL25 wK67 wK66 ||| fL26 wK66 wK65 ||| fL27 wK65 wK64 ||| fL28 wK64 0 ||| fL50 wK42 wK41 ||| fL51 wK41 wK40 ||| fL52 wK40 wK39 ||| fL53 wK39 wK38 ||| fL54 wK38 wK37 ||| fL55 wK37 wK36 ||| fL56 wK36 wK35 ||| fL57 wK35 wK34 ||| fL58 wK34 wK33 ||| fL59 wK33 wK32 ||| fL60 wK32 0 ||| fL82 wK10 wK9 ||| fL84 wK8 wK7 ||| fL85 wK7 wK6 ||| fL87 wK5 wK4 ||| fL88 wK4 wK3 ||| fL90 wK2 wK1 ||| fL91 wK1 wK0)) from by
  dsimp only [fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL82,fL84,fL85,fL87,fL88,fL90,fL91,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL93 : Nat := (show Entry (keep (fL19 0 wK73 ||| fL20 wK73 wK72 ||| fL21 wK72 wK71 ||| fL22 wK71 wK70 ||| fL23 wK70 wK69 ||| fL24 wK69 wK68 ||| fL25 wK68 wK67 ||| fL26 wK67 wK66 ||| fL27 wK66 wK65 ||| fL28 wK65 wK64 ||| fL29 wK64 0 ||| fL51 wK42 wK41 ||| fL52 wK41 wK40 ||| fL53 wK40 wK39 ||| fL54 wK39 wK38 ||| fL55 wK38 wK37 ||| fL56 wK37 wK36 ||| fL57 wK36 wK35 ||| fL58 wK35 wK34 ||| fL59 wK34 wK33 ||| fL60 wK33 wK32 ||| fL61 wK32 0 ||| fL84 wK9 wK8 ||| fL85 wK8 wK7 ||| fL87 wK6 wK5 ||| fL88 wK5 wK4 ||| fL90 wK3 wK2 ||| fL91 wK2 wK1 ||| fL93 wK0 0)) from by
  dsimp only [fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL84,fL85,fL87,fL88,fL90,fL91,fL93,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL94 : Nat := (show Entry (keep (fL20 0 wK73 ||| fL21 wK73 wK72 ||| fL22 wK72 wK71 ||| fL23 wK71 wK70 ||| fL24 wK70 wK69 ||| fL25 wK69 wK68 ||| fL26 wK68 wK67 ||| fL27 wK67 wK66 ||| fL28 wK66 wK65 ||| fL29 wK65 wK64 ||| fL30 wK64 0 ||| fL52 wK42 wK41 ||| fL53 wK41 wK40 ||| fL54 wK40 wK39 ||| fL55 wK39 wK38 ||| fL56 wK38 wK37 ||| fL57 wK37 wK36 ||| fL58 wK36 wK35 ||| fL59 wK35 wK34 ||| fL60 wK34 wK33 ||| fL61 wK33 wK32 ||| fL84 wK10 wK9 ||| fL85 wK9 wK8 ||| fL87 wK7 wK6 ||| fL88 wK6 wK5 ||| fL90 wK4 wK3 ||| fL91 wK3 wK2 ||| fL93 wK1 wK0 ||| fL94 wK0 0)) from by
  dsimp only [fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL84,fL85,fL87,fL88,fL90,fL91,fL93,fL94,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL95 : Nat := (show Entry (keep (fL21 0 wK73 ||| fL22 wK73 wK72 ||| fL23 wK72 wK71 ||| fL24 wK71 wK70 ||| fL25 wK70 wK69 ||| fL26 wK69 wK68 ||| fL27 wK68 wK67 ||| fL28 wK67 wK66 ||| fL29 wK66 wK65 ||| fL30 wK65 wK64 ||| fL31 wK64 0 ||| fL53 wK42 wK41 ||| fL54 wK41 wK40 ||| fL55 wK40 wK39 ||| fL56 wK39 wK38 ||| fL57 wK38 wK37 ||| fL58 wK37 wK36 ||| fL59 wK36 wK35 ||| fL60 wK35 wK34 ||| fL61 wK34 wK33 ||| fL63 wK32 0 ||| fL85 wK10 wK9 ||| fL87 wK8 wK7 ||| fL88 wK7 wK6 ||| fL90 wK5 wK4 ||| fL91 wK4 wK3 ||| fL93 wK2 wK1 ||| fL94 wK1 wK0)) from by
  dsimp only [fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL63,fL85,fL87,fL88,fL90,fL91,fL93,fL94,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL96 : Nat := (show Entry (keep (fL0 wK96 0 ||| fL22 0 wK73 ||| fL23 wK73 wK72 ||| fL24 wK72 wK71 ||| fL25 wK71 wK70 ||| fL26 wK70 wK69 ||| fL27 wK69 wK68 ||| fL28 wK68 wK67 ||| fL29 wK67 wK66 ||| fL30 wK66 wK65 ||| fL31 wK65 wK64 ||| fL32 wK64 0 ||| fL54 wK42 wK41 ||| fL55 wK41 wK40 ||| fL56 wK40 wK39 ||| fL57 wK39 wK38 ||| fL58 wK38 wK37 ||| fL59 wK37 wK36 ||| fL60 wK36 wK35 ||| fL61 wK35 wK34 ||| fL63 wK33 wK32 ||| fL64 wK32 0 ||| fL87 wK9 wK8 ||| fL88 wK8 wK7 ||| fL90 wK6 wK5 ||| fL91 wK5 wK4 ||| fL93 wK3 wK2 ||| fL94 wK2 wK1 ||| fL96 wK0 0)) from by
  dsimp only [fL0,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL63,fL64,fL87,fL88,fL90,fL91,fL93,fL94,fL96,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL97 : Nat := (show Entry (keep (fL0 wK97 wK96 ||| fL1 wK96 0 ||| fL24 wK73 wK72 ||| fL25 wK72 wK71 ||| fL26 wK71 wK70 ||| fL27 wK70 wK69 ||| fL28 wK69 wK68 ||| fL29 wK68 wK67 ||| fL30 wK67 wK66 ||| fL31 wK66 wK65 ||| fL32 wK65 wK64 ||| fL33 wK64 0 ||| fL55 wK42 wK41 ||| fL56 wK41 wK40 ||| fL57 wK40 wK39 ||| fL58 wK39 wK38 ||| fL59 wK38 wK37 ||| fL60 wK37 wK36 ||| fL61 wK36 wK35 ||| fL63 wK34 wK33 ||| fL64 wK33 wK32 ||| fL65 wK32 0 ||| fL87 wK10 wK9 ||| fL88 wK9 wK8 ||| fL90 wK7 wK6 ||| fL91 wK6 wK5 ||| fL93 wK4 wK3 ||| fL94 wK3 wK2 ||| fL96 wK1 wK0)) from by
  dsimp only [fL0,fL1,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,fL33,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL63,fL64,fL65,fL87,fL88,fL90,fL91,fL93,fL94,fL96,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL98 : Nat := (show Entry (keep (fL0 wK98 wK97 ||| fL1 wK97 wK96 ||| fL2 wK96 0 ||| fL24 0 wK73 ||| fL25 wK73 wK72 ||| fL26 wK72 wK71 ||| fL27 wK71 wK70 ||| fL28 wK70 wK69 ||| fL29 wK69 wK68 ||| fL30 wK68 wK67 ||| fL31 wK67 wK66 ||| fL32 wK66 wK65 ||| fL33 wK65 wK64 ||| fL34 wK64 0 ||| fL56 wK42 wK41 ||| fL57 wK41 wK40 ||| fL58 wK40 wK39 ||| fL59 wK39 wK38 ||| fL60 wK38 wK37 ||| fL61 wK37 wK36 ||| fL63 wK35 wK34 ||| fL64 wK34 wK33 ||| fL65 wK33 wK32 ||| fL66 wK32 0 ||| fL88 wK10 wK9 ||| fL90 wK8 wK7 ||| fL91 wK7 wK6 ||| fL93 wK5 wK4 ||| fL94 wK4 wK3 ||| fL96 wK2 wK1 ||| fL98 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL32,fL33,fL34,fL56,fL57,fL58,fL59,fL60,fL61,fL63,fL64,fL65,fL66,fL88,fL90,fL91,fL93,fL94,fL96,fL98,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL99 : Nat := (show Entry (keep (fL0 wK99 wK98 ||| fL1 wK98 wK97 ||| fL2 wK97 wK96 ||| fL3 wK96 0 ||| fL25 0 wK73 ||| fL26 wK73 wK72 ||| fL27 wK72 wK71 ||| fL28 wK71 wK70 ||| fL29 wK70 wK69 ||| fL30 wK69 wK68 ||| fL31 wK68 wK67 ||| fL32 wK67 wK66 ||| fL33 wK66 wK65 ||| fL34 wK65 wK64 ||| fL35 wK64 0 ||| fL57 wK42 wK41 ||| fL58 wK41 wK40 ||| fL59 wK40 wK39 ||| fL60 wK39 wK38 ||| fL61 wK38 wK37 ||| fL63 wK36 wK35 ||| fL64 wK35 wK34 ||| fL65 wK34 wK33 ||| fL66 wK33 wK32 ||| fL67 wK32 0 ||| fL90 wK9 wK8 ||| fL91 wK8 wK7 ||| fL93 wK6 wK5 ||| fL94 wK5 wK4 ||| fL96 wK3 wK2 ||| fL98 wK1 wK0 ||| fL99 wK0 0)) from by
  dsimp only [fL0,fL1,fL2,fL25,fL26,fL27,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL57,fL58,fL59,fL60,fL61,fL63,fL64,fL65,fL66,fL67,fL90,fL91,fL93,fL94,fL96,fL98,fL99,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL100 : Nat := (show Entry (keep (fL0 wK100 wK99 ||| fL1 wK99 wK98 ||| fL2 wK98 wK97 ||| fL3 wK97 wK96 ||| fL4 wK96 0 ||| fL27 wK73 wK72 ||| fL28 wK72 wK71 ||| fL29 wK71 wK70 ||| fL30 wK70 wK69 ||| fL31 wK69 wK68 ||| fL32 wK68 wK67 ||| fL33 wK67 wK66 ||| fL34 wK66 wK65 ||| fL35 wK65 wK64 ||| fL36 wK64 0 ||| fL58 wK42 wK41 ||| fL59 wK41 wK40 ||| fL60 wK40 wK39 ||| fL61 wK39 wK38 ||| fL63 wK37 wK36 ||| fL64 wK36 wK35 ||| fL65 wK35 wK34 ||| fL66 wK34 wK33 ||| fL67 wK33 wK32 ||| fL90 wK10 wK9 ||| fL91 wK9 wK8 ||| fL93 wK7 wK6 ||| fL94 wK6 wK5 ||| fL96 wK4 wK3 ||| fL98 wK2 wK1 ||| fL99 wK1 wK0)) from by
  dsimp only [fL0,fL1,fL2,fL27,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL4,fL58,fL59,fL60,fL61,fL63,fL64,fL65,fL66,fL67,fL90,fL91,fL93,fL94,fL96,fL98,fL99,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL101 : Nat := (show Entry (keep (fL0 wK101 wK100 ||| fL1 wK100 wK99 ||| fL2 wK99 wK98 ||| fL3 wK98 wK97 ||| fL4 wK97 wK96 ||| fL5 wK96 0 ||| fL27 0 wK73 ||| fL28 wK73 wK72 ||| fL29 wK72 wK71 ||| fL30 wK71 wK70 ||| fL31 wK70 wK69 ||| fL32 wK69 wK68 ||| fL33 wK68 wK67 ||| fL34 wK67 wK66 ||| fL35 wK66 wK65 ||| fL36 wK65 wK64 ||| fL37 wK64 0 ||| fL59 wK42 wK41 ||| fL60 wK41 wK40 ||| fL61 wK40 wK39 ||| fL63 wK38 wK37 ||| fL64 wK37 wK36 ||| fL65 wK36 wK35 ||| fL66 wK35 wK34 ||| fL67 wK34 wK33 ||| fL69 wK32 0 ||| fL91 wK10 wK9 ||| fL93 wK8 wK7 ||| fL94 wK7 wK6 ||| fL96 wK5 wK4 ||| fL98 wK3 wK2 ||| fL99 wK2 wK1 ||| fL101 wK0 0)) from by
  dsimp only [fL0,fL1,fL101,fL2,fL27,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL4,fL5,fL59,fL60,fL61,fL63,fL64,fL65,fL66,fL67,fL69,fL91,fL93,fL94,fL96,fL98,fL99,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL102 : Nat := (show Entry (keep (fL0 wK102 wK101 ||| fL1 wK101 wK100 ||| fL2 wK100 wK99 ||| fL3 wK99 wK98 ||| fL4 wK98 wK97 ||| fL5 wK97 wK96 ||| fL6 wK96 0 ||| fL28 0 wK73 ||| fL29 wK73 wK72 ||| fL30 wK72 wK71 ||| fL31 wK71 wK70 ||| fL32 wK70 wK69 ||| fL33 wK69 wK68 ||| fL34 wK68 wK67 ||| fL35 wK67 wK66 ||| fL36 wK66 wK65 ||| fL37 wK65 wK64 ||| fL38 wK64 0 ||| fL60 wK42 wK41 ||| fL61 wK41 wK40 ||| fL63 wK39 wK38 ||| fL64 wK38 wK37 ||| fL65 wK37 wK36 ||| fL66 wK36 wK35 ||| fL67 wK35 wK34 ||| fL69 wK33 wK32 ||| fL70 wK32 0 ||| fL93 wK9 wK8 ||| fL94 wK8 wK7 ||| fL96 wK6 wK5 ||| fL98 wK4 wK3 ||| fL99 wK3 wK2 ||| fL101 wK1 wK0)) from by
  dsimp only [fL0,fL1,fL101,fL2,fL28,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL4,fL5,fL6,fL60,fL61,fL63,fL64,fL65,fL66,fL67,fL69,fL70,fL93,fL94,fL96,fL98,fL99,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL103 : Nat := (show Entry (keep (fL0 wK103 wK102 ||| fL1 wK102 wK101 ||| fL2 wK101 wK100 ||| fL3 wK100 wK99 ||| fL4 wK99 wK98 ||| fL5 wK98 wK97 ||| fL6 wK97 wK96 ||| fL7 wK96 0 ||| fL29 0 wK73 ||| fL30 wK73 wK72 ||| fL31 wK72 wK71 ||| fL32 wK71 wK70 ||| fL33 wK70 wK69 ||| fL34 wK69 wK68 ||| fL35 wK68 wK67 ||| fL36 wK67 wK66 ||| fL37 wK66 wK65 ||| fL38 wK65 wK64 ||| fL39 wK64 0 ||| fL61 wK42 wK41 ||| fL63 wK40 wK39 ||| fL64 wK39 wK38 ||| fL65 wK38 wK37 ||| fL66 wK37 wK36 ||| fL67 wK36 wK35 ||| fL69 wK34 wK33 ||| fL70 wK33 wK32 ||| fL71 wK32 0 ||| fL93 wK10 wK9 ||| fL94 wK9 wK8 ||| fL96 wK7 wK6 ||| fL98 wK5 wK4 ||| fL99 wK4 wK3 ||| fL101 wK2 wK1 ||| fL103 wK0 0)) from by
  dsimp only [fL0,fL1,fL101,fL103,fL2,fL29,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL5,fL6,fL61,fL63,fL64,fL65,fL66,fL67,fL69,fL7,fL70,fL71,fL93,fL94,fL96,fL98,fL99,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL104 : Nat := (show Entry (keep (fL0 wK104 wK103 ||| fL1 wK103 wK102 ||| fL2 wK102 wK101 ||| fL3 wK101 wK100 ||| fL4 wK100 wK99 ||| fL5 wK99 wK98 ||| fL6 wK98 wK97 ||| fL7 wK97 wK96 ||| fL8 wK96 0 ||| fL30 0 wK73 ||| fL31 wK73 wK72 ||| fL32 wK72 wK71 ||| fL33 wK71 wK70 ||| fL34 wK70 wK69 ||| fL35 wK69 wK68 ||| fL36 wK68 wK67 ||| fL37 wK67 wK66 ||| fL38 wK66 wK65 ||| fL39 wK65 wK64 ||| fL40 wK64 0 ||| fL63 wK41 wK40 ||| fL64 wK40 wK39 ||| fL65 wK39 wK38 ||| fL66 wK38 wK37 ||| fL67 wK37 wK36 ||| fL69 wK35 wK34 ||| fL70 wK34 wK33 ||| fL71 wK33 wK32 ||| fL94 wK10 wK9 ||| fL96 wK8 wK7 ||| fL98 wK6 wK5 ||| fL99 wK5 wK4 ||| fL101 wK3 wK2 ||| fL103 wK1 wK0 ||| fL104 wK0 0)) from by
  dsimp only [fL0,fL1,fL101,fL103,fL104,fL2,fL3,fL30,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL5,fL6,fL63,fL64,fL65,fL66,fL67,fL69,fL7,fL70,fL71,fL8,fL94,fL96,fL98,fL99,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL105 : Nat := (show Entry (keep (fL0 wK105 wK104 ||| fL1 wK104 wK103 ||| fL2 wK103 wK102 ||| fL3 wK102 wK101 ||| fL4 wK101 wK100 ||| fL5 wK100 wK99 ||| fL6 wK99 wK98 ||| fL7 wK98 wK97 ||| fL8 wK97 wK96 ||| fL9 wK96 0 ||| fL31 0 wK73 ||| fL32 wK73 wK72 ||| fL33 wK72 wK71 ||| fL34 wK71 wK70 ||| fL35 wK70 wK69 ||| fL36 wK69 wK68 ||| fL37 wK68 wK67 ||| fL38 wK67 wK66 ||| fL39 wK66 wK65 ||| fL40 wK65 wK64 ||| fL41 wK64 0 ||| fL63 wK42 wK41 ||| fL64 wK41 wK40 ||| fL65 wK40 wK39 ||| fL66 wK39 wK38 ||| fL67 wK38 wK37 ||| fL69 wK36 wK35 ||| fL70 wK35 wK34 ||| fL71 wK34 wK33 ||| fL73 wK32 0 ||| fL96 wK9 wK8 ||| fL98 wK7 wK6 ||| fL99 wK6 wK5 ||| fL101 wK4 wK3 ||| fL103 wK2 wK1 ||| fL104 wK1 wK0)) from by
  dsimp only [fL0,fL1,fL101,fL103,fL104,fL2,fL3,fL31,fL32,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL5,fL6,fL63,fL64,fL65,fL66,fL67,fL69,fL7,fL70,fL71,fL73,fL8,fL9,fL96,fL98,fL99,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL106 : Nat := (show Entry (keep (fL0 0 wK105 ||| fL1 wK105 wK104 ||| fL2 wK104 wK103 ||| fL3 wK103 wK102 ||| fL4 wK102 wK101 ||| fL5 wK101 wK100 ||| fL6 wK100 wK99 ||| fL7 wK99 wK98 ||| fL8 wK98 wK97 ||| fL9 wK97 wK96 ||| fL10 wK96 0 ||| fL33 wK73 wK72 ||| fL34 wK72 wK71 ||| fL35 wK71 wK70 ||| fL36 wK70 wK69 ||| fL37 wK69 wK68 ||| fL38 wK68 wK67 ||| fL39 wK67 wK66 ||| fL40 wK66 wK65 ||| fL41 wK65 wK64 ||| fL42 wK64 0 ||| fL64 wK42 wK41 ||| fL65 wK41 wK40 ||| fL66 wK40 wK39 ||| fL67 wK39 wK38 ||| fL69 wK37 wK36 ||| fL70 wK36 wK35 ||| fL71 wK35 wK34 ||| fL73 wK33 wK32 ||| fL74 wK32 0 ||| fL96 wK10 wK9 ||| fL98 wK8 wK7 ||| fL99 wK7 wK6 ||| fL101 wK5 wK4 ||| fL103 wK3 wK2 ||| fL104 wK2 wK1 ||| fL106 wK0 0)) from by
  dsimp only [fL0,fL1,fL10,fL101,fL103,fL104,fL106,fL2,fL3,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL5,fL6,fL64,fL65,fL66,fL67,fL69,fL7,fL70,fL71,fL73,fL74,fL8,fL9,fL96,fL98,fL99,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL107 : Nat := (show Entry (keep (fL1 0 wK105 ||| fL2 wK105 wK104 ||| fL3 wK104 wK103 ||| fL4 wK103 wK102 ||| fL5 wK102 wK101 ||| fL6 wK101 wK100 ||| fL7 wK100 wK99 ||| fL8 wK99 wK98 ||| fL9 wK98 wK97 ||| fL10 wK97 wK96 ||| fL11 wK96 0 ||| fL33 0 wK73 ||| fL34 wK73 wK72 ||| fL35 wK72 wK71 ||| fL36 wK71 wK70 ||| fL37 wK70 wK69 ||| fL38 wK69 wK68 ||| fL39 wK68 wK67 ||| fL40 wK67 wK66 ||| fL41 wK66 wK65 ||| fL42 wK65 wK64 ||| fL43 wK64 0 ||| fL65 wK42 wK41 ||| fL66 wK41 wK40 ||| fL67 wK40 wK39 ||| fL69 wK38 wK37 ||| fL70 wK37 wK36 ||| fL71 wK36 wK35 ||| fL73 wK34 wK33 ||| fL74 wK33 wK32 ||| fL75 wK32 0 ||| fL98 wK9 wK8 ||| fL99 wK8 wK7 ||| fL101 wK6 wK5 ||| fL103 wK4 wK3 ||| fL104 wK3 wK2 ||| fL106 wK1 wK0)) from by
  dsimp only [fL1,fL10,fL101,fL103,fL104,fL106,fL11,fL2,fL3,fL33,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL5,fL6,fL65,fL66,fL67,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL8,fL9,fL98,fL99,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL108 : Nat := (show Entry (keep (fL2 0 wK105 ||| fL3 wK105 wK104 ||| fL4 wK104 wK103 ||| fL5 wK103 wK102 ||| fL6 wK102 wK101 ||| fL7 wK101 wK100 ||| fL8 wK100 wK99 ||| fL9 wK99 wK98 ||| fL10 wK98 wK97 ||| fL11 wK97 wK96 ||| fL12 wK96 0 ||| fL34 0 wK73 ||| fL35 wK73 wK72 ||| fL36 wK72 wK71 ||| fL37 wK71 wK70 ||| fL38 wK70 wK69 ||| fL39 wK69 wK68 ||| fL40 wK68 wK67 ||| fL41 wK67 wK66 ||| fL42 wK66 wK65 ||| fL43 wK65 wK64 ||| fL44 wK64 0 ||| fL66 wK42 wK41 ||| fL67 wK41 wK40 ||| fL69 wK39 wK38 ||| fL70 wK38 wK37 ||| fL71 wK37 wK36 ||| fL73 wK35 wK34 ||| fL74 wK34 wK33 ||| fL75 wK33 wK32 ||| fL98 wK10 wK9 ||| fL99 wK9 wK8 ||| fL101 wK7 wK6 ||| fL103 wK5 wK4 ||| fL104 wK4 wK3 ||| fL106 wK2 wK1 ||| fL108 wK0 0)) from by
  dsimp only [fL10,fL101,fL103,fL104,fL106,fL108,fL11,fL12,fL2,fL3,fL34,fL35,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL44,fL5,fL6,fL66,fL67,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL8,fL9,fL98,fL99,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL109 : Nat := (show Entry (keep (fL3 0 wK105 ||| fL4 wK105 wK104 ||| fL5 wK104 wK103 ||| fL6 wK103 wK102 ||| fL7 wK102 wK101 ||| fL8 wK101 wK100 ||| fL9 wK100 wK99 ||| fL10 wK99 wK98 ||| fL11 wK98 wK97 ||| fL12 wK97 wK96 ||| fL13 wK96 0 ||| fL36 wK73 wK72 ||| fL37 wK72 wK71 ||| fL38 wK71 wK70 ||| fL39 wK70 wK69 ||| fL40 wK69 wK68 ||| fL41 wK68 wK67 ||| fL42 wK67 wK66 ||| fL43 wK66 wK65 ||| fL44 wK65 wK64 ||| fL45 wK64 0 ||| fL67 wK42 wK41 ||| fL69 wK40 wK39 ||| fL70 wK39 wK38 ||| fL71 wK38 wK37 ||| fL73 wK36 wK35 ||| fL74 wK35 wK34 ||| fL75 wK34 wK33 ||| fL77 wK32 0 ||| fL99 wK10 wK9 ||| fL101 wK8 wK7 ||| fL103 wK6 wK5 ||| fL104 wK5 wK4 ||| fL106 wK3 wK2 ||| fL108 wK1 wK0)) from by
  dsimp only [fL10,fL101,fL103,fL104,fL106,fL108,fL11,fL12,fL13,fL3,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL44,fL45,fL5,fL6,fL67,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL77,fL8,fL9,fL99,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL110 : Nat := (show Entry (keep (fL4 0 wK105 ||| fL5 wK105 wK104 ||| fL6 wK104 wK103 ||| fL7 wK103 wK102 ||| fL8 wK102 wK101 ||| fL9 wK101 wK100 ||| fL10 wK100 wK99 ||| fL11 wK99 wK98 ||| fL12 wK98 wK97 ||| fL13 wK97 wK96 ||| fL14 wK96 0 ||| fL36 0 wK73 ||| fL37 wK73 wK72 ||| fL38 wK72 wK71 ||| fL39 wK71 wK70 ||| fL40 wK70 wK69 ||| fL41 wK69 wK68 ||| fL42 wK68 wK67 ||| fL43 wK67 wK66 ||| fL44 wK66 wK65 ||| fL45 wK65 wK64 ||| fL46 wK64 0 ||| fL69 wK41 wK40 ||| fL70 wK40 wK39 ||| fL71 wK39 wK38 ||| fL73 wK37 wK36 ||| fL74 wK36 wK35 ||| fL75 wK35 wK34 ||| fL77 wK33 wK32 ||| fL78 wK32 0 ||| fL101 wK9 wK8 ||| fL103 wK7 wK6 ||| fL104 wK6 wK5 ||| fL106 wK4 wK3 ||| fL108 wK2 wK1 ||| fL110 wK0 0)) from by
  dsimp only [fL10,fL101,fL103,fL104,fL106,fL108,fL11,fL110,fL12,fL13,fL14,fL36,fL37,fL38,fL39,fL4,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL5,fL6,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL77,fL78,fL8,fL9,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL111 : Nat := (show Entry (keep (fL5 0 wK105 ||| fL6 wK105 wK104 ||| fL7 wK104 wK103 ||| fL8 wK103 wK102 ||| fL9 wK102 wK101 ||| fL10 wK101 wK100 ||| fL11 wK100 wK99 ||| fL12 wK99 wK98 ||| fL13 wK98 wK97 ||| fL14 wK97 wK96 ||| fL15 wK96 0 ||| fL37 0 wK73 ||| fL38 wK73 wK72 ||| fL39 wK72 wK71 ||| fL40 wK71 wK70 ||| fL41 wK70 wK69 ||| fL42 wK69 wK68 ||| fL43 wK68 wK67 ||| fL44 wK67 wK66 ||| fL45 wK66 wK65 ||| fL46 wK65 wK64 ||| fL47 wK64 0 ||| fL69 wK42 wK41 ||| fL70 wK41 wK40 ||| fL71 wK40 wK39 ||| fL73 wK38 wK37 ||| fL74 wK37 wK36 ||| fL75 wK36 wK35 ||| fL77 wK34 wK33 ||| fL78 wK33 wK32 ||| fL79 wK32 0 ||| fL101 wK10 wK9 ||| fL103 wK8 wK7 ||| fL104 wK7 wK6 ||| fL106 wK5 wK4 ||| fL108 wK3 wK2 ||| fL110 wK1 wK0 ||| fL111 wK0 0)) from by
  dsimp only [fL10,fL101,fL103,fL104,fL106,fL108,fL11,fL110,fL111,fL12,fL13,fL14,fL15,fL37,fL38,fL39,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL5,fL6,fL69,fL7,fL70,fL71,fL73,fL74,fL75,fL77,fL78,fL79,fL8,fL9,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL112 : Nat := (show Entry (keep (fL6 0 wK105 ||| fL7 wK105 wK104 ||| fL8 wK104 wK103 ||| fL9 wK103 wK102 ||| fL10 wK102 wK101 ||| fL11 wK101 wK100 ||| fL12 wK100 wK99 ||| fL13 wK99 wK98 ||| fL14 wK98 wK97 ||| fL15 wK97 wK96 ||| fL16 wK96 0 ||| fL39 wK73 wK72 ||| fL40 wK72 wK71 ||| fL41 wK71 wK70 ||| fL42 wK70 wK69 ||| fL43 wK69 wK68 ||| fL44 wK68 wK67 ||| fL45 wK67 wK66 ||| fL46 wK66 wK65 ||| fL47 wK65 wK64 ||| fL48 wK64 0 ||| fL70 wK42 wK41 ||| fL71 wK41 wK40 ||| fL73 wK39 wK38 ||| fL74 wK38 wK37 ||| fL75 wK37 wK36 ||| fL77 wK35 wK34 ||| fL78 wK34 wK33 ||| fL79 wK33 wK32 ||| fL103 wK9 wK8 ||| fL104 wK8 wK7 ||| fL106 wK6 wK5 ||| fL108 wK4 wK3 ||| fL110 wK2 wK1 ||| fL111 wK1 wK0)) from by
  dsimp only [fL10,fL103,fL104,fL106,fL108,fL11,fL110,fL111,fL12,fL13,fL14,fL15,fL16,fL39,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL6,fL7,fL70,fL71,fL73,fL74,fL75,fL77,fL78,fL79,fL8,fL9,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL113 : Nat := (show Entry (keep (fL7 0 wK105 ||| fL8 wK105 wK104 ||| fL9 wK104 wK103 ||| fL10 wK103 wK102 ||| fL11 wK102 wK101 ||| fL12 wK101 wK100 ||| fL13 wK100 wK99 ||| fL14 wK99 wK98 ||| fL15 wK98 wK97 ||| fL16 wK97 wK96 ||| fL17 wK96 0 ||| fL40 wK73 wK72 ||| fL41 wK72 wK71 ||| fL42 wK71 wK70 ||| fL43 wK70 wK69 ||| fL44 wK69 wK68 ||| fL45 wK68 wK67 ||| fL46 wK67 wK66 ||| fL47 wK66 wK65 ||| fL48 wK65 wK64 ||| fL49 wK64 0 ||| fL71 wK42 wK41 ||| fL73 wK40 wK39 ||| fL74 wK39 wK38 ||| fL75 wK38 wK37 ||| fL77 wK36 wK35 ||| fL78 wK35 wK34 ||| fL79 wK34 wK33 ||| fL81 wK32 0 ||| fL103 wK10 wK9 ||| fL104 wK9 wK8 ||| fL106 wK7 wK6 ||| fL108 wK5 wK4 ||| fL110 wK3 wK2 ||| fL111 wK2 wK1 ||| fL113 wK0 0)) from by
  dsimp only [fL10,fL103,fL104,fL106,fL108,fL11,fL110,fL111,fL113,fL12,fL13,fL14,fL15,fL16,fL17,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL7,fL71,fL73,fL74,fL75,fL77,fL78,fL79,fL8,fL81,fL9,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL114 : Nat := (show Entry (keep (fL8 0 wK105 ||| fL9 wK105 wK104 ||| fL10 wK104 wK103 ||| fL11 wK103 wK102 ||| fL12 wK102 wK101 ||| fL13 wK101 wK100 ||| fL14 wK100 wK99 ||| fL15 wK99 wK98 ||| fL16 wK98 wK97 ||| fL17 wK97 wK96 ||| fL18 wK96 0 ||| fL40 0 wK73 ||| fL41 wK73 wK72 ||| fL42 wK72 wK71 ||| fL43 wK71 wK70 ||| fL44 wK70 wK69 ||| fL45 wK69 wK68 ||| fL46 wK68 wK67 ||| fL47 wK67 wK66 ||| fL48 wK66 wK65 ||| fL49 wK65 wK64 ||| fL50 wK64 0 ||| fL73 wK41 wK40 ||| fL74 wK40 wK39 ||| fL75 wK39 wK38 ||| fL77 wK37 wK36 ||| fL78 wK36 wK35 ||| fL79 wK35 wK34 ||| fL81 wK33 wK32 ||| fL82 wK32 0 ||| fL104 wK10 wK9 ||| fL106 wK8 wK7 ||| fL108 wK6 wK5 ||| fL110 wK4 wK3 ||| fL111 wK3 wK2 ||| fL113 wK1 wK0)) from by
  dsimp only [fL10,fL104,fL106,fL108,fL11,fL110,fL111,fL113,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL40,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL73,fL74,fL75,fL77,fL78,fL79,fL8,fL81,fL82,fL9,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL115 : Nat := (show Entry (keep (fL9 0 wK105 ||| fL10 wK105 wK104 ||| fL11 wK104 wK103 ||| fL12 wK103 wK102 ||| fL13 wK102 wK101 ||| fL14 wK101 wK100 ||| fL15 wK100 wK99 ||| fL16 wK99 wK98 ||| fL17 wK98 wK97 ||| fL18 wK97 wK96 ||| fL19 wK96 0 ||| fL41 0 wK73 ||| fL42 wK73 wK72 ||| fL43 wK72 wK71 ||| fL44 wK71 wK70 ||| fL45 wK70 wK69 ||| fL46 wK69 wK68 ||| fL47 wK68 wK67 ||| fL48 wK67 wK66 ||| fL49 wK66 wK65 ||| fL50 wK65 wK64 ||| fL51 wK64 0 ||| fL73 wK42 wK41 ||| fL74 wK41 wK40 ||| fL75 wK40 wK39 ||| fL77 wK38 wK37 ||| fL78 wK37 wK36 ||| fL79 wK36 wK35 ||| fL81 wK34 wK33 ||| fL82 wK33 wK32 ||| fL106 wK9 wK8 ||| fL108 wK7 wK6 ||| fL110 wK5 wK4 ||| fL111 wK4 wK3 ||| fL113 wK2 wK1 ||| fL115 wK0 0)) from by
  dsimp only [fL10,fL106,fL108,fL11,fL110,fL111,fL113,fL115,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL41,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL73,fL74,fL75,fL77,fL78,fL79,fL81,fL82,fL9,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL116 : Nat := (show Entry (keep (fL10 0 wK105 ||| fL11 wK105 wK104 ||| fL12 wK104 wK103 ||| fL13 wK103 wK102 ||| fL14 wK102 wK101 ||| fL15 wK101 wK100 ||| fL16 wK100 wK99 ||| fL17 wK99 wK98 ||| fL18 wK98 wK97 ||| fL19 wK97 wK96 ||| fL20 wK96 0 ||| fL42 0 wK73 ||| fL43 wK73 wK72 ||| fL44 wK72 wK71 ||| fL45 wK71 wK70 ||| fL46 wK70 wK69 ||| fL47 wK69 wK68 ||| fL48 wK68 wK67 ||| fL49 wK67 wK66 ||| fL50 wK66 wK65 ||| fL51 wK65 wK64 ||| fL52 wK64 0 ||| fL74 wK42 wK41 ||| fL75 wK41 wK40 ||| fL77 wK39 wK38 ||| fL78 wK38 wK37 ||| fL79 wK37 wK36 ||| fL81 wK35 wK34 ||| fL82 wK34 wK33 ||| fL84 wK32 0 ||| fL106 wK10 wK9 ||| fL108 wK8 wK7 ||| fL110 wK6 wK5 ||| fL111 wK5 wK4 ||| fL113 wK3 wK2 ||| fL115 wK1 wK0)) from by
  dsimp only [fL10,fL106,fL108,fL11,fL110,fL111,fL113,fL115,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL42,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL74,fL75,fL77,fL78,fL79,fL81,fL82,fL84,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL117 : Nat := (show Entry (keep (fL11 0 wK105 ||| fL12 wK105 wK104 ||| fL13 wK104 wK103 ||| fL14 wK103 wK102 ||| fL15 wK102 wK101 ||| fL16 wK101 wK100 ||| fL17 wK100 wK99 ||| fL18 wK99 wK98 ||| fL19 wK98 wK97 ||| fL20 wK97 wK96 ||| fL21 wK96 0 ||| fL43 0 wK73 ||| fL44 wK73 wK72 ||| fL45 wK72 wK71 ||| fL46 wK71 wK70 ||| fL47 wK70 wK69 ||| fL48 wK69 wK68 ||| fL49 wK68 wK67 ||| fL50 wK67 wK66 ||| fL51 wK66 wK65 ||| fL52 wK65 wK64 ||| fL53 wK64 0 ||| fL75 wK42 wK41 ||| fL77 wK40 wK39 ||| fL78 wK39 wK38 ||| fL79 wK38 wK37 ||| fL81 wK36 wK35 ||| fL82 wK35 wK34 ||| fL84 wK33 wK32 ||| fL85 wK32 0 ||| fL108 wK9 wK8 ||| fL110 wK7 wK6 ||| fL111 wK6 wK5 ||| fL113 wK4 wK3 ||| fL115 wK2 wK1 ||| fL117 wK0 0)) from by
  dsimp only [fL108,fL11,fL110,fL111,fL113,fL115,fL117,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL43,fL44,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL75,fL77,fL78,fL79,fL81,fL82,fL84,fL85,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL118 : Nat := (show Entry (keep (fL12 0 wK105 ||| fL13 wK105 wK104 ||| fL14 wK104 wK103 ||| fL15 wK103 wK102 ||| fL16 wK102 wK101 ||| fL17 wK101 wK100 ||| fL18 wK100 wK99 ||| fL19 wK99 wK98 ||| fL20 wK98 wK97 ||| fL21 wK97 wK96 ||| fL22 wK96 0 ||| fL45 wK73 wK72 ||| fL46 wK72 wK71 ||| fL47 wK71 wK70 ||| fL48 wK70 wK69 ||| fL49 wK69 wK68 ||| fL50 wK68 wK67 ||| fL51 wK67 wK66 ||| fL52 wK66 wK65 ||| fL53 wK65 wK64 ||| fL54 wK64 0 ||| fL77 wK41 wK40 ||| fL78 wK40 wK39 ||| fL79 wK39 wK38 ||| fL81 wK37 wK36 ||| fL82 wK36 wK35 ||| fL84 wK34 wK33 ||| fL85 wK33 wK32 ||| fL108 wK10 wK9 ||| fL110 wK8 wK7 ||| fL111 wK7 wK6 ||| fL113 wK5 wK4 ||| fL115 wK3 wK2 ||| fL117 wK1 wK0)) from by
  dsimp only [fL108,fL110,fL111,fL113,fL115,fL117,fL12,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL45,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL77,fL78,fL79,fL81,fL82,fL84,fL85,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL119 : Nat := (show Entry (keep (fL13 0 wK105 ||| fL14 wK105 wK104 ||| fL15 wK104 wK103 ||| fL16 wK103 wK102 ||| fL17 wK102 wK101 ||| fL18 wK101 wK100 ||| fL19 wK100 wK99 ||| fL20 wK99 wK98 ||| fL21 wK98 wK97 ||| fL22 wK97 wK96 ||| fL23 wK96 0 ||| fL46 wK73 wK72 ||| fL47 wK72 wK71 ||| fL48 wK71 wK70 ||| fL49 wK70 wK69 ||| fL50 wK69 wK68 ||| fL51 wK68 wK67 ||| fL52 wK67 wK66 ||| fL53 wK66 wK65 ||| fL54 wK65 wK64 ||| fL55 wK64 0 ||| fL77 wK42 wK41 ||| fL78 wK41 wK40 ||| fL79 wK40 wK39 ||| fL81 wK38 wK37 ||| fL82 wK37 wK36 ||| fL84 wK35 wK34 ||| fL85 wK34 wK33 ||| fL87 wK32 0 ||| fL110 wK9 wK8 ||| fL111 wK8 wK7 ||| fL113 wK6 wK5 ||| fL115 wK4 wK3 ||| fL117 wK2 wK1 ||| fL119 wK0 0)) from by
  dsimp only [fL110,fL111,fL113,fL115,fL117,fL119,fL13,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL46,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL77,fL78,fL79,fL81,fL82,fL84,fL85,fL87,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL120 : Nat := (show Entry (keep (fL14 0 wK105 ||| fL15 wK105 wK104 ||| fL16 wK104 wK103 ||| fL17 wK103 wK102 ||| fL18 wK102 wK101 ||| fL19 wK101 wK100 ||| fL20 wK100 wK99 ||| fL21 wK99 wK98 ||| fL22 wK98 wK97 ||| fL23 wK97 wK96 ||| fL24 wK96 0 ||| fL47 wK73 wK72 ||| fL48 wK72 wK71 ||| fL49 wK71 wK70 ||| fL50 wK70 wK69 ||| fL51 wK69 wK68 ||| fL52 wK68 wK67 ||| fL53 wK67 wK66 ||| fL54 wK66 wK65 ||| fL55 wK65 wK64 ||| fL56 wK64 0 ||| fL78 wK42 wK41 ||| fL79 wK41 wK40 ||| fL81 wK39 wK38 ||| fL82 wK38 wK37 ||| fL84 wK36 wK35 ||| fL85 wK35 wK34 ||| fL87 wK33 wK32 ||| fL88 wK32 0 ||| fL110 wK10 wK9 ||| fL111 wK9 wK8 ||| fL113 wK7 wK6 ||| fL115 wK5 wK4 ||| fL117 wK3 wK2 ||| fL119 wK1 wK0)) from by
  dsimp only [fL110,fL111,fL113,fL115,fL117,fL119,fL14,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL47,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL78,fL79,fL81,fL82,fL84,fL85,fL87,fL88,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL121 : Nat := (show Entry (keep (fL15 0 wK105 ||| fL16 wK105 wK104 ||| fL17 wK104 wK103 ||| fL18 wK103 wK102 ||| fL19 wK102 wK101 ||| fL20 wK101 wK100 ||| fL21 wK100 wK99 ||| fL22 wK99 wK98 ||| fL23 wK98 wK97 ||| fL24 wK97 wK96 ||| fL25 wK96 0 ||| fL48 wK73 wK72 ||| fL49 wK72 wK71 ||| fL50 wK71 wK70 ||| fL51 wK70 wK69 ||| fL52 wK69 wK68 ||| fL53 wK68 wK67 ||| fL54 wK67 wK66 ||| fL55 wK66 wK65 ||| fL56 wK65 wK64 ||| fL57 wK64 0 ||| fL79 wK42 wK41 ||| fL81 wK40 wK39 ||| fL82 wK39 wK38 ||| fL84 wK37 wK36 ||| fL85 wK36 wK35 ||| fL87 wK34 wK33 ||| fL88 wK33 wK32 ||| fL111 wK10 wK9 ||| fL113 wK8 wK7 ||| fL115 wK6 wK5 ||| fL117 wK4 wK3 ||| fL119 wK2 wK1 ||| fL121 wK0 0)) from by
  dsimp only [fL111,fL113,fL115,fL117,fL119,fL121,fL15,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL48,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL79,fL81,fL82,fL84,fL85,fL87,fL88,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL122 : Nat := (show Entry (keep (fL16 0 wK105 ||| fL17 wK105 wK104 ||| fL18 wK104 wK103 ||| fL19 wK103 wK102 ||| fL20 wK102 wK101 ||| fL21 wK101 wK100 ||| fL22 wK100 wK99 ||| fL23 wK99 wK98 ||| fL24 wK98 wK97 ||| fL25 wK97 wK96 ||| fL26 wK96 0 ||| fL49 wK73 wK72 ||| fL50 wK72 wK71 ||| fL51 wK71 wK70 ||| fL52 wK70 wK69 ||| fL53 wK69 wK68 ||| fL54 wK68 wK67 ||| fL55 wK67 wK66 ||| fL56 wK66 wK65 ||| fL57 wK65 wK64 ||| fL58 wK64 0 ||| fL81 wK41 wK40 ||| fL82 wK40 wK39 ||| fL84 wK38 wK37 ||| fL85 wK37 wK36 ||| fL87 wK35 wK34 ||| fL88 wK34 wK33 ||| fL90 wK32 0 ||| fL113 wK9 wK8 ||| fL115 wK7 wK6 ||| fL117 wK5 wK4 ||| fL119 wK3 wK2 ||| fL121 wK1 wK0)) from by
  dsimp only [fL113,fL115,fL117,fL119,fL121,fL16,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL49,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL81,fL82,fL84,fL85,fL87,fL88,fL90,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL123 : Nat := (show Entry (keep (fL17 0 wK105 ||| fL18 wK105 wK104 ||| fL19 wK104 wK103 ||| fL20 wK103 wK102 ||| fL21 wK102 wK101 ||| fL22 wK101 wK100 ||| fL23 wK100 wK99 ||| fL24 wK99 wK98 ||| fL25 wK98 wK97 ||| fL26 wK97 wK96 ||| fL27 wK96 0 ||| fL50 wK73 wK72 ||| fL51 wK72 wK71 ||| fL52 wK71 wK70 ||| fL53 wK70 wK69 ||| fL54 wK69 wK68 ||| fL55 wK68 wK67 ||| fL56 wK67 wK66 ||| fL57 wK66 wK65 ||| fL58 wK65 wK64 ||| fL59 wK64 0 ||| fL81 wK42 wK41 ||| fL82 wK41 wK40 ||| fL84 wK39 wK38 ||| fL85 wK38 wK37 ||| fL87 wK36 wK35 ||| fL88 wK35 wK34 ||| fL90 wK33 wK32 ||| fL91 wK32 0 ||| fL113 wK10 wK9 ||| fL115 wK8 wK7 ||| fL117 wK6 wK5 ||| fL119 wK4 wK3 ||| fL121 wK2 wK1 ||| fL123 wK0 0)) from by
  dsimp only [fL113,fL115,fL117,fL119,fL121,fL123,fL17,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL50,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL81,fL82,fL84,fL85,fL87,fL88,fL90,fL91,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL124 : Nat := (show Entry (keep (fL18 0 wK105 ||| fL19 wK105 wK104 ||| fL20 wK104 wK103 ||| fL21 wK103 wK102 ||| fL22 wK102 wK101 ||| fL23 wK101 wK100 ||| fL24 wK100 wK99 ||| fL25 wK99 wK98 ||| fL26 wK98 wK97 ||| fL27 wK97 wK96 ||| fL28 wK96 0 ||| fL51 wK73 wK72 ||| fL52 wK72 wK71 ||| fL53 wK71 wK70 ||| fL54 wK70 wK69 ||| fL55 wK69 wK68 ||| fL56 wK68 wK67 ||| fL57 wK67 wK66 ||| fL58 wK66 wK65 ||| fL59 wK65 wK64 ||| fL60 wK64 0 ||| fL82 wK42 wK41 ||| fL84 wK40 wK39 ||| fL85 wK39 wK38 ||| fL87 wK37 wK36 ||| fL88 wK36 wK35 ||| fL90 wK34 wK33 ||| fL91 wK33 wK32 ||| fL115 wK9 wK8 ||| fL117 wK7 wK6 ||| fL119 wK5 wK4 ||| fL121 wK3 wK2 ||| fL123 wK1 wK0)) from by
  dsimp only [fL115,fL117,fL119,fL121,fL123,fL18,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL51,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL82,fL84,fL85,fL87,fL88,fL90,fL91,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL125 : Nat := (show Entry (keep (fL19 0 wK105 ||| fL20 wK105 wK104 ||| fL21 wK104 wK103 ||| fL22 wK103 wK102 ||| fL23 wK102 wK101 ||| fL24 wK101 wK100 ||| fL25 wK100 wK99 ||| fL26 wK99 wK98 ||| fL27 wK98 wK97 ||| fL28 wK97 wK96 ||| fL29 wK96 0 ||| fL52 wK73 wK72 ||| fL53 wK72 wK71 ||| fL54 wK71 wK70 ||| fL55 wK70 wK69 ||| fL56 wK69 wK68 ||| fL57 wK68 wK67 ||| fL58 wK67 wK66 ||| fL59 wK66 wK65 ||| fL60 wK65 wK64 ||| fL61 wK64 0 ||| fL84 wK41 wK40 ||| fL85 wK40 wK39 ||| fL87 wK38 wK37 ||| fL88 wK37 wK36 ||| fL90 wK35 wK34 ||| fL91 wK34 wK33 ||| fL93 wK32 0 ||| fL115 wK10 wK9 ||| fL117 wK8 wK7 ||| fL119 wK6 wK5 ||| fL121 wK4 wK3 ||| fL123 wK2 wK1 ||| fL125 wK0 0)) from by
  dsimp only [fL115,fL117,fL119,fL121,fL123,fL125,fL19,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL52,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL84,fL85,fL87,fL88,fL90,fL91,fL93,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL126 : Nat := (show Entry (keep (fL20 0 wK105 ||| fL21 wK105 wK104 ||| fL22 wK104 wK103 ||| fL23 wK103 wK102 ||| fL24 wK102 wK101 ||| fL25 wK101 wK100 ||| fL26 wK100 wK99 ||| fL27 wK99 wK98 ||| fL28 wK98 wK97 ||| fL29 wK97 wK96 ||| fL30 wK96 0 ||| fL53 wK73 wK72 ||| fL54 wK72 wK71 ||| fL55 wK71 wK70 ||| fL56 wK70 wK69 ||| fL57 wK69 wK68 ||| fL58 wK68 wK67 ||| fL59 wK67 wK66 ||| fL60 wK66 wK65 ||| fL61 wK65 wK64 ||| fL84 wK42 wK41 ||| fL85 wK41 wK40 ||| fL87 wK39 wK38 ||| fL88 wK38 wK37 ||| fL90 wK36 wK35 ||| fL91 wK35 wK34 ||| fL93 wK33 wK32 ||| fL94 wK32 0 ||| fL117 wK9 wK8 ||| fL119 wK7 wK6 ||| fL121 wK5 wK4 ||| fL123 wK3 wK2 ||| fL125 wK1 wK0)) from by
  dsimp only [fL117,fL119,fL121,fL123,fL125,fL20,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL53,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL84,fL85,fL87,fL88,fL90,fL91,fL93,fL94,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
def wL127 : Nat := (show Entry (keep (fL21 0 wK105 ||| fL22 wK105 wK104 ||| fL23 wK104 wK103 ||| fL24 wK103 wK102 ||| fL25 wK102 wK101 ||| fL26 wK101 wK100 ||| fL27 wK100 wK99 ||| fL28 wK99 wK98 ||| fL29 wK98 wK97 ||| fL30 wK97 wK96 ||| fL31 wK96 0 ||| fL54 wK73 wK72 ||| fL55 wK72 wK71 ||| fL56 wK71 wK70 ||| fL57 wK70 wK69 ||| fL58 wK69 wK68 ||| fL59 wK68 wK67 ||| fL60 wK67 wK66 ||| fL61 wK66 wK65 ||| fL63 wK64 0 ||| fL85 wK42 wK41 ||| fL87 wK40 wK39 ||| fL88 wK39 wK38 ||| fL90 wK37 wK36 ||| fL91 wK36 wK35 ||| fL93 wK34 wK33 ||| fL94 wK33 wK32 ||| fL117 wK10 wK9 ||| fL119 wK8 wK7 ||| fL121 wK6 wK5 ||| fL123 wK4 wK3 ||| fL125 wK2 wK1 ||| fL127 wK0 0)) from by
  dsimp only [fL117,fL119,fL121,fL123,fL125,fL127,fL21,fL22,fL23,fL24,fL25,fL26,fL27,fL28,fL29,fL30,fL31,fL54,fL55,fL56,fL57,fL58,fL59,fL60,fL61,fL63,fL85,fL87,fL88,fL90,fL91,fL93,fL94,wK105,wK104,wK103,wK102,wK101,wK100,wK99,wK98,wK97,wK96,wK73,wK72,wK71,wK70,wK69,wK68,wK67,wK66,wK65,wK64,wK42,wK41,wK40,wK39,wK38,wK37,wK36,wK35,wK34,wK33,wK32,wK10,wK9,wK8,wK7,wK6,wK5,wK4,wK3,wK2,wK1,wK0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def rL : List Nat := [wL0,wL1,wL2,wL3,wL4,wL5,wL6,wL7,wL8,wL9,wL10,wL11,wL12,wL13,wL14,wL15,wL16,wL17,wL18,wL19,wL20,wL21,wL22,wL23,wL24,wL25,wL26,wL27,wL28,wL29,wL30,wL31,wL32,wL33,wL34,wL35,wL36,wL37,wL38,wL39,wL40,wL41,wL42,wL43,wL44,wL45,wL46,wL47,wL48,wL49,wL50,wL51,wL52,wL53,wL54,wL55,wL56,wL57,wL58,wL59,wL60,wL61,wL62,wL63,wL64,wL65,wL66,wL67,wL68,wL69,wL70,wL71,wL72,wL73,wL74,wL75,wL76,wL77,wL78,wL79,wL80,wL81,wL82,wL83,wL84,wL85,wL86,wL87,wL88,wL89,wL90,wL91,wL92,wL93,wL94,wL95,wL96,wL97,wL98,wL99,wL100,wL101,wL102,wL103,wL104,wL105,wL106,wL107,wL108,wL109,wL110,wL111,wL112,wL113,wL114,wL115,wL116,wL117,wL118,wL119,wL120,wL121,wL122,wL123,wL124,wL125,wL126,wL127]
abbrev GL := Segment 33554432 rK m0 rL
theorem tL128 : GL 128 0 := empty _ _ _ _ _
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL127 : GL 127 1 := grow _ _ _ _ 127 0 (by decide +kernel) tL128
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL126 : GL 126 2 := grow _ _ _ _ 126 1 (by decide +kernel) tL127
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL125 : GL 125 3 := grow _ _ _ _ 125 2 (by decide +kernel) tL126
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL124 : GL 124 4 := grow _ _ _ _ 124 3 (by decide +kernel) tL125
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL123 : GL 123 5 := grow _ _ _ _ 123 4 (by decide +kernel) tL124
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL122 : GL 122 6 := grow _ _ _ _ 122 5 (by decide +kernel) tL123
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL121 : GL 121 7 := grow _ _ _ _ 121 6 (by decide +kernel) tL122
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL120 : GL 120 8 := grow _ _ _ _ 120 7 (by decide +kernel) tL121
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL119 : GL 119 9 := grow _ _ _ _ 119 8 (by decide +kernel) tL120
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL118 : GL 118 10 := grow _ _ _ _ 118 9 (by decide +kernel) tL119
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL117 : GL 117 11 := grow _ _ _ _ 117 10 (by decide +kernel) tL118
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL116 : GL 116 12 := grow _ _ _ _ 116 11 (by decide +kernel) tL117
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL115 : GL 115 13 := grow _ _ _ _ 115 12 (by decide +kernel) tL116
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL114 : GL 114 14 := grow _ _ _ _ 114 13 (by decide +kernel) tL115
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL113 : GL 113 15 := grow _ _ _ _ 113 14 (by decide +kernel) tL114
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL112 : GL 112 16 := grow _ _ _ _ 112 15 (by decide +kernel) tL113
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL111 : GL 111 17 := grow _ _ _ _ 111 16 (by decide +kernel) tL112
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL110 : GL 110 18 := grow _ _ _ _ 110 17 (by decide +kernel) tL111
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL109 : GL 109 19 := grow _ _ _ _ 109 18 (by decide +kernel) tL110
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL108 : GL 108 20 := grow _ _ _ _ 108 19 (by decide +kernel) tL109
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL107 : GL 107 21 := grow _ _ _ _ 107 20 (by decide +kernel) tL108
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL106 : GL 106 22 := grow _ _ _ _ 106 21 (by decide +kernel) tL107
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL105 : GL 105 23 := grow _ _ _ _ 105 22 (by decide +kernel) tL106
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL104 : GL 104 24 := grow _ _ _ _ 104 23 (by decide +kernel) tL105
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL103 : GL 103 25 := grow _ _ _ _ 103 24 (by decide +kernel) tL104
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL102 : GL 102 26 := grow _ _ _ _ 102 25 (by decide +kernel) tL103
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL101 : GL 101 27 := grow _ _ _ _ 101 26 (by decide +kernel) tL102
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL100 : GL 100 28 := grow _ _ _ _ 100 27 (by decide +kernel) tL101
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL99 : GL 99 29 := grow _ _ _ _ 99 28 (by decide +kernel) tL100
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL98 : GL 98 30 := grow _ _ _ _ 98 29 (by decide +kernel) tL99
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL97 : GL 97 31 := grow _ _ _ _ 97 30 (by decide +kernel) tL98
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL96 : GL 96 32 := grow _ _ _ _ 96 31 (by decide +kernel) tL97
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL95 : GL 95 33 := grow _ _ _ _ 95 32 (by decide +kernel) tL96
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL94 : GL 94 34 := grow _ _ _ _ 94 33 (by decide +kernel) tL95
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL93 : GL 93 35 := grow _ _ _ _ 93 34 (by decide +kernel) tL94
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL92 : GL 92 36 := grow _ _ _ _ 92 35 (by decide +kernel) tL93
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL91 : GL 91 37 := grow _ _ _ _ 91 36 (by decide +kernel) tL92
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL90 : GL 90 38 := grow _ _ _ _ 90 37 (by decide +kernel) tL91
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL89 : GL 89 39 := grow _ _ _ _ 89 38 (by decide +kernel) tL90
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL88 : GL 88 40 := grow _ _ _ _ 88 39 (by decide +kernel) tL89
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL87 : GL 87 41 := grow _ _ _ _ 87 40 (by decide +kernel) tL88
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL86 : GL 86 42 := grow _ _ _ _ 86 41 (by decide +kernel) tL87
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL85 : GL 85 43 := grow _ _ _ _ 85 42 (by decide +kernel) tL86
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL84 : GL 84 44 := grow _ _ _ _ 84 43 (by decide +kernel) tL85
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL83 : GL 83 45 := grow _ _ _ _ 83 44 (by decide +kernel) tL84
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL82 : GL 82 46 := grow _ _ _ _ 82 45 (by decide +kernel) tL83
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL81 : GL 81 47 := grow _ _ _ _ 81 46 (by decide +kernel) tL82
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL80 : GL 80 48 := grow _ _ _ _ 80 47 (by decide +kernel) tL81
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL79 : GL 79 49 := grow _ _ _ _ 79 48 (by decide +kernel) tL80
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL78 : GL 78 50 := grow _ _ _ _ 78 49 (by decide +kernel) tL79
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL77 : GL 77 51 := grow _ _ _ _ 77 50 (by decide +kernel) tL78
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL76 : GL 76 52 := grow _ _ _ _ 76 51 (by decide +kernel) tL77
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL75 : GL 75 53 := grow _ _ _ _ 75 52 (by decide +kernel) tL76
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL74 : GL 74 54 := grow _ _ _ _ 74 53 (by decide +kernel) tL75
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL73 : GL 73 55 := grow _ _ _ _ 73 54 (by decide +kernel) tL74
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL72 : GL 72 56 := grow _ _ _ _ 72 55 (by decide +kernel) tL73
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL71 : GL 71 57 := grow _ _ _ _ 71 56 (by decide +kernel) tL72
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL70 : GL 70 58 := grow _ _ _ _ 70 57 (by decide +kernel) tL71
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL69 : GL 69 59 := grow _ _ _ _ 69 58 (by decide +kernel) tL70
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL68 : GL 68 60 := grow _ _ _ _ 68 59 (by decide +kernel) tL69
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL67 : GL 67 61 := grow _ _ _ _ 67 60 (by decide +kernel) tL68
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL66 : GL 66 62 := grow _ _ _ _ 66 61 (by decide +kernel) tL67
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL65 : GL 65 63 := grow _ _ _ _ 65 62 (by decide +kernel) tL66
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL64 : GL 64 64 := grow _ _ _ _ 64 63 (by decide +kernel) tL65
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL63 : GL 63 65 := grow _ _ _ _ 63 64 (by decide +kernel) tL64
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL62 : GL 62 66 := grow _ _ _ _ 62 65 (by decide +kernel) tL63
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL61 : GL 61 67 := grow _ _ _ _ 61 66 (by decide +kernel) tL62
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL60 : GL 60 68 := grow _ _ _ _ 60 67 (by decide +kernel) tL61
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL59 : GL 59 69 := grow _ _ _ _ 59 68 (by decide +kernel) tL60
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL58 : GL 58 70 := grow _ _ _ _ 58 69 (by decide +kernel) tL59
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL57 : GL 57 71 := grow _ _ _ _ 57 70 (by decide +kernel) tL58
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL56 : GL 56 72 := grow _ _ _ _ 56 71 (by decide +kernel) tL57
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL55 : GL 55 73 := grow _ _ _ _ 55 72 (by decide +kernel) tL56
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL54 : GL 54 74 := grow _ _ _ _ 54 73 (by decide +kernel) tL55
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL53 : GL 53 75 := grow _ _ _ _ 53 74 (by decide +kernel) tL54
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL52 : GL 52 76 := grow _ _ _ _ 52 75 (by decide +kernel) tL53
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL51 : GL 51 77 := grow _ _ _ _ 51 76 (by decide +kernel) tL52
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL50 : GL 50 78 := grow _ _ _ _ 50 77 (by decide +kernel) tL51
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL49 : GL 49 79 := grow _ _ _ _ 49 78 (by decide +kernel) tL50
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL48 : GL 48 80 := grow _ _ _ _ 48 79 (by decide +kernel) tL49
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL47 : GL 47 81 := grow _ _ _ _ 47 80 (by decide +kernel) tL48
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL46 : GL 46 82 := grow _ _ _ _ 46 81 (by decide +kernel) tL47
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL45 : GL 45 83 := grow _ _ _ _ 45 82 (by decide +kernel) tL46
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL44 : GL 44 84 := grow _ _ _ _ 44 83 (by decide +kernel) tL45
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL43 : GL 43 85 := grow _ _ _ _ 43 84 (by decide +kernel) tL44
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL42 : GL 42 86 := grow _ _ _ _ 42 85 (by decide +kernel) tL43
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL41 : GL 41 87 := grow _ _ _ _ 41 86 (by decide +kernel) tL42
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL40 : GL 40 88 := grow _ _ _ _ 40 87 (by decide +kernel) tL41
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL39 : GL 39 89 := grow _ _ _ _ 39 88 (by decide +kernel) tL40
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL38 : GL 38 90 := grow _ _ _ _ 38 89 (by decide +kernel) tL39
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL37 : GL 37 91 := grow _ _ _ _ 37 90 (by decide +kernel) tL38
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL36 : GL 36 92 := grow _ _ _ _ 36 91 (by decide +kernel) tL37
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL35 : GL 35 93 := grow _ _ _ _ 35 92 (by decide +kernel) tL36
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL34 : GL 34 94 := grow _ _ _ _ 34 93 (by decide +kernel) tL35
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL33 : GL 33 95 := grow _ _ _ _ 33 94 (by decide +kernel) tL34
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL32 : GL 32 96 := grow _ _ _ _ 32 95 (by decide +kernel) tL33
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL31 : GL 31 97 := grow _ _ _ _ 31 96 (by decide +kernel) tL32
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL30 : GL 30 98 := grow _ _ _ _ 30 97 (by decide +kernel) tL31
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL29 : GL 29 99 := grow _ _ _ _ 29 98 (by decide +kernel) tL30
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL28 : GL 28 100 := grow _ _ _ _ 28 99 (by decide +kernel) tL29
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL27 : GL 27 101 := grow _ _ _ _ 27 100 (by decide +kernel) tL28
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL26 : GL 26 102 := grow _ _ _ _ 26 101 (by decide +kernel) tL27
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL25 : GL 25 103 := grow _ _ _ _ 25 102 (by decide +kernel) tL26
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL24 : GL 24 104 := grow _ _ _ _ 24 103 (by decide +kernel) tL25
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL23 : GL 23 105 := grow _ _ _ _ 23 104 (by decide +kernel) tL24
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL22 : GL 22 106 := grow _ _ _ _ 22 105 (by decide +kernel) tL23
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL21 : GL 21 107 := grow _ _ _ _ 21 106 (by decide +kernel) tL22
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL20 : GL 20 108 := grow _ _ _ _ 20 107 (by decide +kernel) tL21
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL19 : GL 19 109 := grow _ _ _ _ 19 108 (by decide +kernel) tL20
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL18 : GL 18 110 := grow _ _ _ _ 18 109 (by decide +kernel) tL19
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL17 : GL 17 111 := grow _ _ _ _ 17 110 (by decide +kernel) tL18
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL16 : GL 16 112 := grow _ _ _ _ 16 111 (by decide +kernel) tL17
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL15 : GL 15 113 := grow _ _ _ _ 15 112 (by decide +kernel) tL16
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL14 : GL 14 114 := grow _ _ _ _ 14 113 (by decide +kernel) tL15
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL13 : GL 13 115 := grow _ _ _ _ 13 114 (by decide +kernel) tL14
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL12 : GL 12 116 := grow _ _ _ _ 12 115 (by decide +kernel) tL13
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL11 : GL 11 117 := grow _ _ _ _ 11 116 (by decide +kernel) tL12
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL10 : GL 10 118 := grow _ _ _ _ 10 117 (by decide +kernel) tL11
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL9 : GL 9 119 := grow _ _ _ _ 9 118 (by decide +kernel) tL10
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL8 : GL 8 120 := grow _ _ _ _ 8 119 (by decide +kernel) tL9
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL7 : GL 7 121 := grow _ _ _ _ 7 120 (by decide +kernel) tL8
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL6 : GL 6 122 := grow _ _ _ _ 6 121 (by decide +kernel) tL7
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL5 : GL 5 123 := grow _ _ _ _ 5 122 (by decide +kernel) tL6
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL4 : GL 4 124 := grow _ _ _ _ 4 123 (by decide +kernel) tL5
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL3 : GL 3 125 := grow _ _ _ _ 3 124 (by decide +kernel) tL4
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL2 : GL 2 126 := grow _ _ _ _ 2 125 (by decide +kernel) tL3
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL1 : GL 1 127 := grow _ _ _ _ 1 126 (by decide +kernel) tL2
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem tL0 : GL 0 128 := grow _ _ _ _ 0 127 (by decide +kernel) tL1
theorem hL : Holds 33554432 128 [m0,m13,m11,m5,m7,m6,m10,m14,m9,m12,m8] rL := stage _ _ (by decide) _ _ _ _ hK tL0
#print axioms hL
def fM0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 16) ||| (a <<< 256) ||| (a <<< 4096) ||| (a <<< 65536) ||| (a <<< 1048576) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554416) ||| (b >>> 33554176) ||| (b >>> 33550336) ||| (b >>> 33488896) ||| (b >>> 32505856) ||| (b >>> 16777216)
def wM0 : Nat := (show Entry (keep (fM0 wL0 0)) from by
  dsimp only [fM0,wL0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM1 : Nat := (show Entry (keep (fM0 wL1 wL0)) from by
  dsimp only [fM0,wL1,wL0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM2 : Nat := (show Entry (keep (fM0 wL2 wL1)) from by
  dsimp only [fM0,wL2,wL1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM3 : Nat := (show Entry (keep (fM0 wL3 wL2)) from by
  dsimp only [fM0,wL3,wL2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM4 : Nat := (show Entry (keep (fM0 wL4 wL3)) from by
  dsimp only [fM0,wL4,wL3,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM5 : Nat := (show Entry (keep (fM0 wL5 wL4)) from by
  dsimp only [fM0,wL5,wL4,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM6 : Nat := (show Entry (keep (fM0 wL6 wL5)) from by
  dsimp only [fM0,wL6,wL5,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM7 : Nat := (show Entry (keep (fM0 wL7 wL6)) from by
  dsimp only [fM0,wL7,wL6,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM8 : Nat := (show Entry (keep (fM0 wL8 wL7 ||| wL0)) from by
  dsimp only [fM0,wL8,wL7,wL0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM9 : Nat := (show Entry (keep (fM0 wL9 wL8 ||| wL1)) from by
  dsimp only [fM0,wL9,wL8,wL1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM10 : Nat := (show Entry (keep (fM0 wL10 wL9 ||| wL2)) from by
  dsimp only [fM0,wL10,wL9,wL2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM11 : Nat := (show Entry (keep (fM0 wL11 wL10 ||| wL3)) from by
  dsimp only [fM0,wL11,wL10,wL3,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM12 : Nat := (show Entry (keep (fM0 wL12 wL11 ||| wL4)) from by
  dsimp only [fM0,wL12,wL11,wL4,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM13 : Nat := (show Entry (keep (fM0 wL13 wL12 ||| wL5)) from by
  dsimp only [fM0,wL13,wL12,wL5,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM14 : Nat := (show Entry (keep (fM0 wL14 wL13 ||| wL6)) from by
  dsimp only [fM0,wL14,wL13,wL6,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM15 : Nat := (show Entry (keep (fM0 wL15 wL14 ||| wL7)) from by
  dsimp only [fM0,wL15,wL14,wL7,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM16 : Nat := (show Entry (keep (fM0 wL16 wL15 ||| wL8)) from by
  dsimp only [fM0,wL16,wL15,wL8,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM17 : Nat := (show Entry (keep (fM0 wL17 wL16 ||| wL9)) from by
  dsimp only [fM0,wL17,wL16,wL9,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM18 : Nat := (show Entry (keep (fM0 wL18 wL17 ||| wL10)) from by
  dsimp only [fM0,wL18,wL17,wL10,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM19 : Nat := (show Entry (keep (fM0 wL19 wL18 ||| wL11)) from by
  dsimp only [fM0,wL19,wL18,wL11,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM20 : Nat := (show Entry (keep (fM0 wL20 wL19 ||| wL12)) from by
  dsimp only [fM0,wL20,wL19,wL12,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM21 : Nat := (show Entry (keep (fM0 wL21 wL20 ||| wL13)) from by
  dsimp only [fM0,wL21,wL20,wL13,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM22 : Nat := (show Entry (keep (fM0 wL22 wL21 ||| wL14)) from by
  dsimp only [fM0,wL22,wL21,wL14,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM23 : Nat := (show Entry (keep (fM0 wL23 wL22 ||| wL15)) from by
  dsimp only [fM0,wL23,wL22,wL15,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM24 : Nat := (show Entry (keep (fM0 wL24 wL23 ||| wL16)) from by
  dsimp only [fM0,wL24,wL23,wL16,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM25 : Nat := (show Entry (keep (fM0 wL25 wL24 ||| wL17)) from by
  dsimp only [fM0,wL25,wL24,wL17,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM26 : Nat := (show Entry (keep (fM0 wL26 wL25 ||| wL18)) from by
  dsimp only [fM0,wL26,wL25,wL18,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM27 : Nat := (show Entry (keep (fM0 wL27 wL26 ||| wL19)) from by
  dsimp only [fM0,wL27,wL26,wL19,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM28 : Nat := (show Entry (keep (fM0 wL28 wL27 ||| wL20)) from by
  dsimp only [fM0,wL28,wL27,wL20,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM29 : Nat := (show Entry (keep (fM0 wL29 wL28 ||| wL21)) from by
  dsimp only [fM0,wL29,wL28,wL21,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM30 : Nat := (show Entry (keep (fM0 wL30 wL29 ||| wL22)) from by
  dsimp only [fM0,wL30,wL29,wL22,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM31 : Nat := (show Entry (keep (fM0 wL31 wL30 ||| wL23)) from by
  dsimp only [fM0,wL31,wL30,wL23,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM32 : Nat := (show Entry (keep (fM0 wL32 wL31 ||| wL24)) from by
  dsimp only [fM0,wL32,wL31,wL24,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM33 : Nat := (show Entry (keep (fM0 wL33 wL32 ||| wL25)) from by
  dsimp only [fM0,wL33,wL32,wL25,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM34 : Nat := (show Entry (keep (fM0 wL34 wL33 ||| wL26)) from by
  dsimp only [fM0,wL34,wL33,wL26,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM35 : Nat := (show Entry (keep (fM0 wL35 wL34 ||| wL27)) from by
  dsimp only [fM0,wL35,wL34,wL27,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM36 : Nat := (show Entry (keep (fM0 wL36 wL35 ||| wL28)) from by
  dsimp only [fM0,wL36,wL35,wL28,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM37 : Nat := (show Entry (keep (fM0 wL37 wL36 ||| wL29)) from by
  dsimp only [fM0,wL37,wL36,wL29,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM38 : Nat := (show Entry (keep (fM0 wL38 wL37 ||| wL30)) from by
  dsimp only [fM0,wL38,wL37,wL30,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM39 : Nat := (show Entry (keep (fM0 wL39 wL38 ||| wL31)) from by
  dsimp only [fM0,wL39,wL38,wL31,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM40 : Nat := (show Entry (keep (fM0 wL40 wL39 ||| wL32)) from by
  dsimp only [fM0,wL40,wL39,wL32,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM41 : Nat := (show Entry (keep (fM0 wL41 wL40 ||| wL33)) from by
  dsimp only [fM0,wL41,wL40,wL33,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM42 : Nat := (show Entry (keep (fM0 wL42 wL41 ||| wL34)) from by
  dsimp only [fM0,wL42,wL41,wL34,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM43 : Nat := (show Entry (keep (fM0 wL43 wL42 ||| wL35)) from by
  dsimp only [fM0,wL43,wL42,wL35,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM44 : Nat := (show Entry (keep (fM0 wL44 wL43 ||| wL36)) from by
  dsimp only [fM0,wL44,wL43,wL36,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM45 : Nat := (show Entry (keep (fM0 wL45 wL44 ||| wL37)) from by
  dsimp only [fM0,wL45,wL44,wL37,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM46 : Nat := (show Entry (keep (fM0 wL46 wL45 ||| wL38)) from by
  dsimp only [fM0,wL46,wL45,wL38,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM47 : Nat := (show Entry (keep (fM0 wL47 wL46 ||| wL39)) from by
  dsimp only [fM0,wL47,wL46,wL39,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM48 : Nat := (show Entry (keep (fM0 wL48 wL47 ||| wL40)) from by
  dsimp only [fM0,wL48,wL47,wL40,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM49 : Nat := (show Entry (keep (fM0 wL49 wL48 ||| wL41)) from by
  dsimp only [fM0,wL49,wL48,wL41,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM50 : Nat := (show Entry (keep (fM0 wL50 wL49 ||| wL42)) from by
  dsimp only [fM0,wL50,wL49,wL42,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM51 : Nat := (show Entry (keep (fM0 wL51 wL50 ||| wL43)) from by
  dsimp only [fM0,wL51,wL50,wL43,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM52 : Nat := (show Entry (keep (fM0 wL52 wL51 ||| wL44)) from by
  dsimp only [fM0,wL52,wL51,wL44,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM53 : Nat := (show Entry (keep (fM0 wL53 wL52 ||| wL45)) from by
  dsimp only [fM0,wL53,wL52,wL45,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM54 : Nat := (show Entry (keep (fM0 wL54 wL53 ||| wL46)) from by
  dsimp only [fM0,wL54,wL53,wL46,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM55 : Nat := (show Entry (keep (fM0 wL55 wL54 ||| wL47)) from by
  dsimp only [fM0,wL55,wL54,wL47,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM56 : Nat := (show Entry (keep (fM0 wL56 wL55 ||| wL48)) from by
  dsimp only [fM0,wL56,wL55,wL48,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM57 : Nat := (show Entry (keep (fM0 wL57 wL56 ||| wL49)) from by
  dsimp only [fM0,wL57,wL56,wL49,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM58 : Nat := (show Entry (keep (fM0 wL58 wL57 ||| wL50)) from by
  dsimp only [fM0,wL58,wL57,wL50,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM59 : Nat := (show Entry (keep (fM0 wL59 wL58 ||| wL51)) from by
  dsimp only [fM0,wL59,wL58,wL51,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM60 : Nat := (show Entry (keep (fM0 wL60 wL59 ||| wL52)) from by
  dsimp only [fM0,wL60,wL59,wL52,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM61 : Nat := (show Entry (keep (fM0 wL61 wL60 ||| wL53)) from by
  dsimp only [fM0,wL61,wL60,wL53,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM62 : Nat := (show Entry (keep (fM0 wL62 wL61 ||| wL54)) from by
  dsimp only [fM0,wL62,wL61,wL54,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM63 : Nat := (show Entry (keep (fM0 wL63 wL62 ||| wL55)) from by
  dsimp only [fM0,wL63,wL62,wL55,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM64 : Nat := (show Entry (keep (fM0 wL64 wL63 ||| wL56)) from by
  dsimp only [fM0,wL64,wL63,wL56,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM65 : Nat := (show Entry (keep (fM0 wL65 wL64 ||| wL57)) from by
  dsimp only [fM0,wL65,wL64,wL57,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM66 : Nat := (show Entry (keep (fM0 wL66 wL65 ||| wL58)) from by
  dsimp only [fM0,wL66,wL65,wL58,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM67 : Nat := (show Entry (keep (fM0 wL67 wL66 ||| wL59)) from by
  dsimp only [fM0,wL67,wL66,wL59,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM68 : Nat := (show Entry (keep (fM0 wL68 wL67 ||| wL60)) from by
  dsimp only [fM0,wL68,wL67,wL60,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM69 : Nat := (show Entry (keep (fM0 wL69 wL68 ||| wL61)) from by
  dsimp only [fM0,wL69,wL68,wL61,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM70 : Nat := (show Entry (keep (fM0 wL70 wL69 ||| wL62)) from by
  dsimp only [fM0,wL70,wL69,wL62,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM71 : Nat := (show Entry (keep (fM0 wL71 wL70 ||| wL63)) from by
  dsimp only [fM0,wL71,wL70,wL63,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM72 : Nat := (show Entry (keep (fM0 wL72 wL71 ||| wL64)) from by
  dsimp only [fM0,wL72,wL71,wL64,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM73 : Nat := (show Entry (keep (fM0 wL73 wL72 ||| wL65)) from by
  dsimp only [fM0,wL73,wL72,wL65,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM74 : Nat := (show Entry (keep (fM0 wL74 wL73 ||| wL66)) from by
  dsimp only [fM0,wL74,wL73,wL66,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM75 : Nat := (show Entry (keep (fM0 wL75 wL74 ||| wL67)) from by
  dsimp only [fM0,wL75,wL74,wL67,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM76 : Nat := (show Entry (keep (fM0 wL76 wL75 ||| wL68)) from by
  dsimp only [fM0,wL76,wL75,wL68,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM77 : Nat := (show Entry (keep (fM0 wL77 wL76 ||| wL69)) from by
  dsimp only [fM0,wL77,wL76,wL69,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM78 : Nat := (show Entry (keep (fM0 wL78 wL77 ||| wL70)) from by
  dsimp only [fM0,wL78,wL77,wL70,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM79 : Nat := (show Entry (keep (fM0 wL79 wL78 ||| wL71)) from by
  dsimp only [fM0,wL79,wL78,wL71,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM80 : Nat := (show Entry (keep (fM0 wL80 wL79 ||| wL72)) from by
  dsimp only [fM0,wL80,wL79,wL72,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM81 : Nat := (show Entry (keep (fM0 wL81 wL80 ||| wL73)) from by
  dsimp only [fM0,wL81,wL80,wL73,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM82 : Nat := (show Entry (keep (fM0 wL82 wL81 ||| wL74)) from by
  dsimp only [fM0,wL82,wL81,wL74,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM83 : Nat := (show Entry (keep (fM0 wL83 wL82 ||| wL75)) from by
  dsimp only [fM0,wL83,wL82,wL75,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM84 : Nat := (show Entry (keep (fM0 wL84 wL83 ||| wL76)) from by
  dsimp only [fM0,wL84,wL83,wL76,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM85 : Nat := (show Entry (keep (fM0 wL85 wL84 ||| wL77)) from by
  dsimp only [fM0,wL85,wL84,wL77,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM86 : Nat := (show Entry (keep (fM0 wL86 wL85 ||| wL78)) from by
  dsimp only [fM0,wL86,wL85,wL78,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM87 : Nat := (show Entry (keep (fM0 wL87 wL86 ||| wL79)) from by
  dsimp only [fM0,wL87,wL86,wL79,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM88 : Nat := (show Entry (keep (fM0 wL88 wL87 ||| wL80)) from by
  dsimp only [fM0,wL88,wL87,wL80,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM89 : Nat := (show Entry (keep (fM0 wL89 wL88 ||| wL81)) from by
  dsimp only [fM0,wL89,wL88,wL81,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM90 : Nat := (show Entry (keep (fM0 wL90 wL89 ||| wL82)) from by
  dsimp only [fM0,wL90,wL89,wL82,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM91 : Nat := (show Entry (keep (fM0 wL91 wL90 ||| wL83)) from by
  dsimp only [fM0,wL91,wL90,wL83,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM92 : Nat := (show Entry (keep (fM0 wL92 wL91 ||| wL84)) from by
  dsimp only [fM0,wL92,wL91,wL84,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM93 : Nat := (show Entry (keep (fM0 wL93 wL92 ||| wL85)) from by
  dsimp only [fM0,wL93,wL92,wL85,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM94 : Nat := (show Entry (keep (fM0 wL94 wL93 ||| wL86)) from by
  dsimp only [fM0,wL94,wL93,wL86,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM95 : Nat := (show Entry (keep (fM0 wL95 wL94 ||| wL87)) from by
  dsimp only [fM0,wL95,wL94,wL87,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM96 : Nat := (show Entry (keep (fM0 wL96 wL95 ||| wL88)) from by
  dsimp only [fM0,wL96,wL95,wL88,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM97 : Nat := (show Entry (keep (fM0 wL97 wL96 ||| wL89)) from by
  dsimp only [fM0,wL97,wL96,wL89,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM98 : Nat := (show Entry (keep (fM0 wL98 wL97 ||| wL90)) from by
  dsimp only [fM0,wL98,wL97,wL90,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM99 : Nat := (show Entry (keep (fM0 wL99 wL98 ||| wL91)) from by
  dsimp only [fM0,wL99,wL98,wL91,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM100 : Nat := (show Entry (keep (fM0 wL100 wL99 ||| wL92)) from by
  dsimp only [fM0,wL100,wL99,wL92,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM101 : Nat := (show Entry (keep (fM0 wL101 wL100 ||| wL93)) from by
  dsimp only [fM0,wL101,wL100,wL93,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM102 : Nat := (show Entry (keep (fM0 wL102 wL101 ||| wL94)) from by
  dsimp only [fM0,wL102,wL101,wL94,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM103 : Nat := (show Entry (keep (fM0 wL103 wL102 ||| wL95)) from by
  dsimp only [fM0,wL103,wL102,wL95,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM104 : Nat := (show Entry (keep (fM0 wL104 wL103 ||| wL96)) from by
  dsimp only [fM0,wL104,wL103,wL96,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM105 : Nat := (show Entry (keep (fM0 wL105 wL104 ||| wL97)) from by
  dsimp only [fM0,wL105,wL104,wL97,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM106 : Nat := (show Entry (keep (fM0 wL106 wL105 ||| wL98)) from by
  dsimp only [fM0,wL106,wL105,wL98,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM107 : Nat := (show Entry (keep (fM0 wL107 wL106 ||| wL99)) from by
  dsimp only [fM0,wL107,wL106,wL99,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM108 : Nat := (show Entry (keep (fM0 wL108 wL107 ||| wL100)) from by
  dsimp only [fM0,wL108,wL107,wL100,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM109 : Nat := (show Entry (keep (fM0 wL109 wL108 ||| wL101)) from by
  dsimp only [fM0,wL109,wL108,wL101,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM110 : Nat := (show Entry (keep (fM0 wL110 wL109 ||| wL102)) from by
  dsimp only [fM0,wL110,wL109,wL102,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM111 : Nat := (show Entry (keep (fM0 wL111 wL110 ||| wL103)) from by
  dsimp only [fM0,wL111,wL110,wL103,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM112 : Nat := (show Entry (keep (fM0 wL112 wL111 ||| wL104)) from by
  dsimp only [fM0,wL112,wL111,wL104,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM113 : Nat := (show Entry (keep (fM0 wL113 wL112 ||| wL105)) from by
  dsimp only [fM0,wL113,wL112,wL105,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM114 : Nat := (show Entry (keep (fM0 wL114 wL113 ||| wL106)) from by
  dsimp only [fM0,wL114,wL113,wL106,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM115 : Nat := (show Entry (keep (fM0 wL115 wL114 ||| wL107)) from by
  dsimp only [fM0,wL115,wL114,wL107,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM116 : Nat := (show Entry (keep (fM0 wL116 wL115 ||| wL108)) from by
  dsimp only [fM0,wL116,wL115,wL108,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM117 : Nat := (show Entry (keep (fM0 wL117 wL116 ||| wL109)) from by
  dsimp only [fM0,wL117,wL116,wL109,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM118 : Nat := (show Entry (keep (fM0 wL118 wL117 ||| wL110)) from by
  dsimp only [fM0,wL118,wL117,wL110,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM119 : Nat := (show Entry (keep (fM0 wL119 wL118 ||| wL111)) from by
  dsimp only [fM0,wL119,wL118,wL111,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM120 : Nat := (show Entry (keep (fM0 wL120 wL119 ||| wL112)) from by
  dsimp only [fM0,wL120,wL119,wL112,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM121 : Nat := (show Entry (keep (fM0 wL121 wL120 ||| wL113)) from by
  dsimp only [fM0,wL121,wL120,wL113,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM122 : Nat := (show Entry (keep (fM0 wL122 wL121 ||| wL114)) from by
  dsimp only [fM0,wL122,wL121,wL114,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM123 : Nat := (show Entry (keep (fM0 wL123 wL122 ||| wL115)) from by
  dsimp only [fM0,wL123,wL122,wL115,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM124 : Nat := (show Entry (keep (fM0 wL124 wL123 ||| wL116)) from by
  dsimp only [fM0,wL124,wL123,wL116,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM125 : Nat := (show Entry (keep (fM0 wL125 wL124 ||| wL117)) from by
  dsimp only [fM0,wL125,wL124,wL117,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM126 : Nat := (show Entry (keep (fM0 wL126 wL125 ||| wL118)) from by
  dsimp only [fM0,wL126,wL125,wL118,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wM127 : Nat := (show Entry (keep (fM0 wL127 wL126 ||| wL119)) from by
  dsimp only [fM0,wL127,wL126,wL119,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def rM : List Nat := [wM0,wM1,wM2,wM3,wM4,wM5,wM6,wM7,wM8,wM9,wM10,wM11,wM12,wM13,wM14,wM15,wM16,wM17,wM18,wM19,wM20,wM21,wM22,wM23,wM24,wM25,wM26,wM27,wM28,wM29,wM30,wM31,wM32,wM33,wM34,wM35,wM36,wM37,wM38,wM39,wM40,wM41,wM42,wM43,wM44,wM45,wM46,wM47,wM48,wM49,wM50,wM51,wM52,wM53,wM54,wM55,wM56,wM57,wM58,wM59,wM60,wM61,wM62,wM63,wM64,wM65,wM66,wM67,wM68,wM69,wM70,wM71,wM72,wM73,wM74,wM75,wM76,wM77,wM78,wM79,wM80,wM81,wM82,wM83,wM84,wM85,wM86,wM87,wM88,wM89,wM90,wM91,wM92,wM93,wM94,wM95,wM96,wM97,wM98,wM99,wM100,wM101,wM102,wM103,wM104,wM105,wM106,wM107,wM108,wM109,wM110,wM111,wM112,wM113,wM114,wM115,wM116,wM117,wM118,wM119,wM120,wM121,wM122,wM123,wM124,wM125,wM126,wM127]
abbrev GM := Segment 33554432 rL m4 rM
theorem tM128 : GM 128 0 := empty _ _ _ _ _
theorem tM127 : GM 127 1 := grow _ _ _ _ 127 0 (by decide +kernel) tM128
theorem tM126 : GM 126 2 := grow _ _ _ _ 126 1 (by decide +kernel) tM127
theorem tM125 : GM 125 3 := grow _ _ _ _ 125 2 (by decide +kernel) tM126
theorem tM124 : GM 124 4 := grow _ _ _ _ 124 3 (by decide +kernel) tM125
theorem tM123 : GM 123 5 := grow _ _ _ _ 123 4 (by decide +kernel) tM124
theorem tM122 : GM 122 6 := grow _ _ _ _ 122 5 (by decide +kernel) tM123
theorem tM121 : GM 121 7 := grow _ _ _ _ 121 6 (by decide +kernel) tM122
theorem tM120 : GM 120 8 := grow _ _ _ _ 120 7 (by decide +kernel) tM121
theorem tM119 : GM 119 9 := grow _ _ _ _ 119 8 (by decide +kernel) tM120
theorem tM118 : GM 118 10 := grow _ _ _ _ 118 9 (by decide +kernel) tM119
theorem tM117 : GM 117 11 := grow _ _ _ _ 117 10 (by decide +kernel) tM118
theorem tM116 : GM 116 12 := grow _ _ _ _ 116 11 (by decide +kernel) tM117
theorem tM115 : GM 115 13 := grow _ _ _ _ 115 12 (by decide +kernel) tM116
theorem tM114 : GM 114 14 := grow _ _ _ _ 114 13 (by decide +kernel) tM115
theorem tM113 : GM 113 15 := grow _ _ _ _ 113 14 (by decide +kernel) tM114
theorem tM112 : GM 112 16 := grow _ _ _ _ 112 15 (by decide +kernel) tM113
theorem tM111 : GM 111 17 := grow _ _ _ _ 111 16 (by decide +kernel) tM112
theorem tM110 : GM 110 18 := grow _ _ _ _ 110 17 (by decide +kernel) tM111
theorem tM109 : GM 109 19 := grow _ _ _ _ 109 18 (by decide +kernel) tM110
theorem tM108 : GM 108 20 := grow _ _ _ _ 108 19 (by decide +kernel) tM109
theorem tM107 : GM 107 21 := grow _ _ _ _ 107 20 (by decide +kernel) tM108
theorem tM106 : GM 106 22 := grow _ _ _ _ 106 21 (by decide +kernel) tM107
theorem tM105 : GM 105 23 := grow _ _ _ _ 105 22 (by decide +kernel) tM106
theorem tM104 : GM 104 24 := grow _ _ _ _ 104 23 (by decide +kernel) tM105
theorem tM103 : GM 103 25 := grow _ _ _ _ 103 24 (by decide +kernel) tM104
theorem tM102 : GM 102 26 := grow _ _ _ _ 102 25 (by decide +kernel) tM103
theorem tM101 : GM 101 27 := grow _ _ _ _ 101 26 (by decide +kernel) tM102
theorem tM100 : GM 100 28 := grow _ _ _ _ 100 27 (by decide +kernel) tM101
theorem tM99 : GM 99 29 := grow _ _ _ _ 99 28 (by decide +kernel) tM100
theorem tM98 : GM 98 30 := grow _ _ _ _ 98 29 (by decide +kernel) tM99
theorem tM97 : GM 97 31 := grow _ _ _ _ 97 30 (by decide +kernel) tM98
theorem tM96 : GM 96 32 := grow _ _ _ _ 96 31 (by decide +kernel) tM97
theorem tM95 : GM 95 33 := grow _ _ _ _ 95 32 (by decide +kernel) tM96
theorem tM94 : GM 94 34 := grow _ _ _ _ 94 33 (by decide +kernel) tM95
theorem tM93 : GM 93 35 := grow _ _ _ _ 93 34 (by decide +kernel) tM94
theorem tM92 : GM 92 36 := grow _ _ _ _ 92 35 (by decide +kernel) tM93
theorem tM91 : GM 91 37 := grow _ _ _ _ 91 36 (by decide +kernel) tM92
theorem tM90 : GM 90 38 := grow _ _ _ _ 90 37 (by decide +kernel) tM91
theorem tM89 : GM 89 39 := grow _ _ _ _ 89 38 (by decide +kernel) tM90
theorem tM88 : GM 88 40 := grow _ _ _ _ 88 39 (by decide +kernel) tM89
theorem tM87 : GM 87 41 := grow _ _ _ _ 87 40 (by decide +kernel) tM88
theorem tM86 : GM 86 42 := grow _ _ _ _ 86 41 (by decide +kernel) tM87
theorem tM85 : GM 85 43 := grow _ _ _ _ 85 42 (by decide +kernel) tM86
theorem tM84 : GM 84 44 := grow _ _ _ _ 84 43 (by decide +kernel) tM85
theorem tM83 : GM 83 45 := grow _ _ _ _ 83 44 (by decide +kernel) tM84
theorem tM82 : GM 82 46 := grow _ _ _ _ 82 45 (by decide +kernel) tM83
theorem tM81 : GM 81 47 := grow _ _ _ _ 81 46 (by decide +kernel) tM82
theorem tM80 : GM 80 48 := grow _ _ _ _ 80 47 (by decide +kernel) tM81
theorem tM79 : GM 79 49 := grow _ _ _ _ 79 48 (by decide +kernel) tM80
theorem tM78 : GM 78 50 := grow _ _ _ _ 78 49 (by decide +kernel) tM79
theorem tM77 : GM 77 51 := grow _ _ _ _ 77 50 (by decide +kernel) tM78
theorem tM76 : GM 76 52 := grow _ _ _ _ 76 51 (by decide +kernel) tM77
theorem tM75 : GM 75 53 := grow _ _ _ _ 75 52 (by decide +kernel) tM76
theorem tM74 : GM 74 54 := grow _ _ _ _ 74 53 (by decide +kernel) tM75
theorem tM73 : GM 73 55 := grow _ _ _ _ 73 54 (by decide +kernel) tM74
theorem tM72 : GM 72 56 := grow _ _ _ _ 72 55 (by decide +kernel) tM73
theorem tM71 : GM 71 57 := grow _ _ _ _ 71 56 (by decide +kernel) tM72
theorem tM70 : GM 70 58 := grow _ _ _ _ 70 57 (by decide +kernel) tM71
theorem tM69 : GM 69 59 := grow _ _ _ _ 69 58 (by decide +kernel) tM70
theorem tM68 : GM 68 60 := grow _ _ _ _ 68 59 (by decide +kernel) tM69
theorem tM67 : GM 67 61 := grow _ _ _ _ 67 60 (by decide +kernel) tM68
theorem tM66 : GM 66 62 := grow _ _ _ _ 66 61 (by decide +kernel) tM67
theorem tM65 : GM 65 63 := grow _ _ _ _ 65 62 (by decide +kernel) tM66
theorem tM64 : GM 64 64 := grow _ _ _ _ 64 63 (by decide +kernel) tM65
theorem tM63 : GM 63 65 := grow _ _ _ _ 63 64 (by decide +kernel) tM64
theorem tM62 : GM 62 66 := grow _ _ _ _ 62 65 (by decide +kernel) tM63
theorem tM61 : GM 61 67 := grow _ _ _ _ 61 66 (by decide +kernel) tM62
theorem tM60 : GM 60 68 := grow _ _ _ _ 60 67 (by decide +kernel) tM61
theorem tM59 : GM 59 69 := grow _ _ _ _ 59 68 (by decide +kernel) tM60
theorem tM58 : GM 58 70 := grow _ _ _ _ 58 69 (by decide +kernel) tM59
theorem tM57 : GM 57 71 := grow _ _ _ _ 57 70 (by decide +kernel) tM58
theorem tM56 : GM 56 72 := grow _ _ _ _ 56 71 (by decide +kernel) tM57
theorem tM55 : GM 55 73 := grow _ _ _ _ 55 72 (by decide +kernel) tM56
theorem tM54 : GM 54 74 := grow _ _ _ _ 54 73 (by decide +kernel) tM55
theorem tM53 : GM 53 75 := grow _ _ _ _ 53 74 (by decide +kernel) tM54
theorem tM52 : GM 52 76 := grow _ _ _ _ 52 75 (by decide +kernel) tM53
theorem tM51 : GM 51 77 := grow _ _ _ _ 51 76 (by decide +kernel) tM52
theorem tM50 : GM 50 78 := grow _ _ _ _ 50 77 (by decide +kernel) tM51
theorem tM49 : GM 49 79 := grow _ _ _ _ 49 78 (by decide +kernel) tM50
theorem tM48 : GM 48 80 := grow _ _ _ _ 48 79 (by decide +kernel) tM49
theorem tM47 : GM 47 81 := grow _ _ _ _ 47 80 (by decide +kernel) tM48
theorem tM46 : GM 46 82 := grow _ _ _ _ 46 81 (by decide +kernel) tM47
theorem tM45 : GM 45 83 := grow _ _ _ _ 45 82 (by decide +kernel) tM46
theorem tM44 : GM 44 84 := grow _ _ _ _ 44 83 (by decide +kernel) tM45
theorem tM43 : GM 43 85 := grow _ _ _ _ 43 84 (by decide +kernel) tM44
theorem tM42 : GM 42 86 := grow _ _ _ _ 42 85 (by decide +kernel) tM43
theorem tM41 : GM 41 87 := grow _ _ _ _ 41 86 (by decide +kernel) tM42
theorem tM40 : GM 40 88 := grow _ _ _ _ 40 87 (by decide +kernel) tM41
theorem tM39 : GM 39 89 := grow _ _ _ _ 39 88 (by decide +kernel) tM40
theorem tM38 : GM 38 90 := grow _ _ _ _ 38 89 (by decide +kernel) tM39
theorem tM37 : GM 37 91 := grow _ _ _ _ 37 90 (by decide +kernel) tM38
theorem tM36 : GM 36 92 := grow _ _ _ _ 36 91 (by decide +kernel) tM37
theorem tM35 : GM 35 93 := grow _ _ _ _ 35 92 (by decide +kernel) tM36
theorem tM34 : GM 34 94 := grow _ _ _ _ 34 93 (by decide +kernel) tM35
theorem tM33 : GM 33 95 := grow _ _ _ _ 33 94 (by decide +kernel) tM34
theorem tM32 : GM 32 96 := grow _ _ _ _ 32 95 (by decide +kernel) tM33
theorem tM31 : GM 31 97 := grow _ _ _ _ 31 96 (by decide +kernel) tM32
theorem tM30 : GM 30 98 := grow _ _ _ _ 30 97 (by decide +kernel) tM31
theorem tM29 : GM 29 99 := grow _ _ _ _ 29 98 (by decide +kernel) tM30
theorem tM28 : GM 28 100 := grow _ _ _ _ 28 99 (by decide +kernel) tM29
theorem tM27 : GM 27 101 := grow _ _ _ _ 27 100 (by decide +kernel) tM28
theorem tM26 : GM 26 102 := grow _ _ _ _ 26 101 (by decide +kernel) tM27
theorem tM25 : GM 25 103 := grow _ _ _ _ 25 102 (by decide +kernel) tM26
theorem tM24 : GM 24 104 := grow _ _ _ _ 24 103 (by decide +kernel) tM25
theorem tM23 : GM 23 105 := grow _ _ _ _ 23 104 (by decide +kernel) tM24
theorem tM22 : GM 22 106 := grow _ _ _ _ 22 105 (by decide +kernel) tM23
theorem tM21 : GM 21 107 := grow _ _ _ _ 21 106 (by decide +kernel) tM22
theorem tM20 : GM 20 108 := grow _ _ _ _ 20 107 (by decide +kernel) tM21
theorem tM19 : GM 19 109 := grow _ _ _ _ 19 108 (by decide +kernel) tM20
theorem tM18 : GM 18 110 := grow _ _ _ _ 18 109 (by decide +kernel) tM19
theorem tM17 : GM 17 111 := grow _ _ _ _ 17 110 (by decide +kernel) tM18
theorem tM16 : GM 16 112 := grow _ _ _ _ 16 111 (by decide +kernel) tM17
theorem tM15 : GM 15 113 := grow _ _ _ _ 15 112 (by decide +kernel) tM16
theorem tM14 : GM 14 114 := grow _ _ _ _ 14 113 (by decide +kernel) tM15
theorem tM13 : GM 13 115 := grow _ _ _ _ 13 114 (by decide +kernel) tM14
theorem tM12 : GM 12 116 := grow _ _ _ _ 12 115 (by decide +kernel) tM13
theorem tM11 : GM 11 117 := grow _ _ _ _ 11 116 (by decide +kernel) tM12
theorem tM10 : GM 10 118 := grow _ _ _ _ 10 117 (by decide +kernel) tM11
theorem tM9 : GM 9 119 := grow _ _ _ _ 9 118 (by decide +kernel) tM10
theorem tM8 : GM 8 120 := grow _ _ _ _ 8 119 (by decide +kernel) tM9
theorem tM7 : GM 7 121 := grow _ _ _ _ 7 120 (by decide +kernel) tM8
theorem tM6 : GM 6 122 := grow _ _ _ _ 6 121 (by decide +kernel) tM7
theorem tM5 : GM 5 123 := grow _ _ _ _ 5 122 (by decide +kernel) tM6
theorem tM4 : GM 4 124 := grow _ _ _ _ 4 123 (by decide +kernel) tM5
theorem tM3 : GM 3 125 := grow _ _ _ _ 3 124 (by decide +kernel) tM4
theorem tM2 : GM 2 126 := grow _ _ _ _ 2 125 (by decide +kernel) tM3
theorem tM1 : GM 1 127 := grow _ _ _ _ 1 126 (by decide +kernel) tM2
theorem tM0 : GM 0 128 := grow _ _ _ _ 0 127 (by decide +kernel) tM1
theorem hM : Holds 33554432 128 [m4,m0,m13,m11,m5,m7,m6,m10,m14,m9,m12,m8] rM := stage _ _ (by decide) _ _ _ _ hL tM0
#print axioms hM
def fN0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 8) ||| (a <<< 64) ||| (a <<< 512) ||| (a <<< 4096) ||| (a <<< 32768) ||| (a <<< 262144) ||| (a <<< 2097152) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554424) ||| (b >>> 33554368) ||| (b >>> 33553920) ||| (b >>> 33550336) ||| (b >>> 33521664) ||| (b >>> 33292288) ||| (b >>> 31457280) ||| (b >>> 16777216)
def wN0 : Nat := (show Entry (keep (fN0 wM0 0)) from by
  dsimp only [fN0,wM0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN1 : Nat := (show Entry (keep (fN0 wM1 wM0)) from by
  dsimp only [fN0,wM1,wM0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN2 : Nat := (show Entry (keep (fN0 wM2 wM1)) from by
  dsimp only [fN0,wM2,wM1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN3 : Nat := (show Entry (keep (fN0 wM3 wM2)) from by
  dsimp only [fN0,wM3,wM2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN4 : Nat := (show Entry (keep (fN0 wM4 wM3 ||| wM0)) from by
  dsimp only [fN0,wM4,wM3,wM0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN5 : Nat := (show Entry (keep (fN0 wM5 wM4 ||| wM1)) from by
  dsimp only [fN0,wM5,wM4,wM1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN6 : Nat := (show Entry (keep (fN0 wM6 wM5 ||| wM2)) from by
  dsimp only [fN0,wM6,wM5,wM2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN7 : Nat := (show Entry (keep (fN0 wM7 wM6 ||| wM3)) from by
  dsimp only [fN0,wM7,wM6,wM3,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN8 : Nat := (show Entry (keep (fN0 wM8 wM7 ||| wM4)) from by
  dsimp only [fN0,wM8,wM7,wM4,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN9 : Nat := (show Entry (keep (fN0 wM9 wM8 ||| wM5)) from by
  dsimp only [fN0,wM9,wM8,wM5,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN10 : Nat := (show Entry (keep (fN0 wM10 wM9 ||| wM6)) from by
  dsimp only [fN0,wM10,wM9,wM6,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN11 : Nat := (show Entry (keep (fN0 wM11 wM10 ||| wM7)) from by
  dsimp only [fN0,wM11,wM10,wM7,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN12 : Nat := (show Entry (keep (fN0 wM12 wM11 ||| wM8)) from by
  dsimp only [fN0,wM12,wM11,wM8,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN13 : Nat := (show Entry (keep (fN0 wM13 wM12 ||| wM9)) from by
  dsimp only [fN0,wM13,wM12,wM9,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN14 : Nat := (show Entry (keep (fN0 wM14 wM13 ||| wM10)) from by
  dsimp only [fN0,wM14,wM13,wM10,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN15 : Nat := (show Entry (keep (fN0 wM15 wM14 ||| wM11)) from by
  dsimp only [fN0,wM15,wM14,wM11,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN16 : Nat := (show Entry (keep (fN0 wM16 wM15 ||| wM12)) from by
  dsimp only [fN0,wM16,wM15,wM12,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN17 : Nat := (show Entry (keep (fN0 wM17 wM16 ||| wM13)) from by
  dsimp only [fN0,wM17,wM16,wM13,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN18 : Nat := (show Entry (keep (fN0 wM18 wM17 ||| wM14)) from by
  dsimp only [fN0,wM18,wM17,wM14,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN19 : Nat := (show Entry (keep (fN0 wM19 wM18 ||| wM15)) from by
  dsimp only [fN0,wM19,wM18,wM15,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN20 : Nat := (show Entry (keep (fN0 wM20 wM19 ||| wM16)) from by
  dsimp only [fN0,wM20,wM19,wM16,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN21 : Nat := (show Entry (keep (fN0 wM21 wM20 ||| wM17)) from by
  dsimp only [fN0,wM21,wM20,wM17,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN22 : Nat := (show Entry (keep (fN0 wM22 wM21 ||| wM18)) from by
  dsimp only [fN0,wM22,wM21,wM18,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN23 : Nat := (show Entry (keep (fN0 wM23 wM22 ||| wM19)) from by
  dsimp only [fN0,wM23,wM22,wM19,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN24 : Nat := (show Entry (keep (fN0 wM24 wM23 ||| wM20)) from by
  dsimp only [fN0,wM24,wM23,wM20,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN25 : Nat := (show Entry (keep (fN0 wM25 wM24 ||| wM21)) from by
  dsimp only [fN0,wM25,wM24,wM21,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN26 : Nat := (show Entry (keep (fN0 wM26 wM25 ||| wM22)) from by
  dsimp only [fN0,wM26,wM25,wM22,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN27 : Nat := (show Entry (keep (fN0 wM27 wM26 ||| wM23)) from by
  dsimp only [fN0,wM27,wM26,wM23,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN28 : Nat := (show Entry (keep (fN0 wM28 wM27 ||| wM24)) from by
  dsimp only [fN0,wM28,wM27,wM24,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN29 : Nat := (show Entry (keep (fN0 wM29 wM28 ||| wM25)) from by
  dsimp only [fN0,wM29,wM28,wM25,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN30 : Nat := (show Entry (keep (fN0 wM30 wM29 ||| wM26)) from by
  dsimp only [fN0,wM30,wM29,wM26,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN31 : Nat := (show Entry (keep (fN0 wM31 wM30 ||| wM27)) from by
  dsimp only [fN0,wM31,wM30,wM27,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN32 : Nat := (show Entry (keep (fN0 wM32 wM31 ||| wM28 ||| wM0)) from by
  dsimp only [fN0,wM32,wM31,wM28,wM0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN33 : Nat := (show Entry (keep (fN0 wM33 wM32 ||| wM29 ||| wM1)) from by
  dsimp only [fN0,wM33,wM32,wM29,wM1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN34 : Nat := (show Entry (keep (fN0 wM34 wM33 ||| wM30 ||| wM2)) from by
  dsimp only [fN0,wM34,wM33,wM30,wM2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN35 : Nat := (show Entry (keep (fN0 wM35 wM34 ||| wM31 ||| wM3)) from by
  dsimp only [fN0,wM35,wM34,wM31,wM3,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN36 : Nat := (show Entry (keep (fN0 wM36 wM35 ||| wM32 ||| wM4)) from by
  dsimp only [fN0,wM36,wM35,wM32,wM4,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN37 : Nat := (show Entry (keep (fN0 wM37 wM36 ||| wM33 ||| wM5)) from by
  dsimp only [fN0,wM37,wM36,wM33,wM5,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN38 : Nat := (show Entry (keep (fN0 wM38 wM37 ||| wM34 ||| wM6)) from by
  dsimp only [fN0,wM38,wM37,wM34,wM6,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN39 : Nat := (show Entry (keep (fN0 wM39 wM38 ||| wM35 ||| wM7)) from by
  dsimp only [fN0,wM39,wM38,wM35,wM7,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN40 : Nat := (show Entry (keep (fN0 wM40 wM39 ||| wM36 ||| wM8)) from by
  dsimp only [fN0,wM40,wM39,wM36,wM8,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN41 : Nat := (show Entry (keep (fN0 wM41 wM40 ||| wM37 ||| wM9)) from by
  dsimp only [fN0,wM41,wM40,wM37,wM9,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN42 : Nat := (show Entry (keep (fN0 wM42 wM41 ||| wM38 ||| wM10)) from by
  dsimp only [fN0,wM42,wM41,wM38,wM10,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN43 : Nat := (show Entry (keep (fN0 wM43 wM42 ||| wM39 ||| wM11)) from by
  dsimp only [fN0,wM43,wM42,wM39,wM11,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN44 : Nat := (show Entry (keep (fN0 wM44 wM43 ||| wM40 ||| wM12)) from by
  dsimp only [fN0,wM44,wM43,wM40,wM12,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN45 : Nat := (show Entry (keep (fN0 wM45 wM44 ||| wM41 ||| wM13)) from by
  dsimp only [fN0,wM45,wM44,wM41,wM13,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN46 : Nat := (show Entry (keep (fN0 wM46 wM45 ||| wM42 ||| wM14)) from by
  dsimp only [fN0,wM46,wM45,wM42,wM14,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN47 : Nat := (show Entry (keep (fN0 wM47 wM46 ||| wM43 ||| wM15)) from by
  dsimp only [fN0,wM47,wM46,wM43,wM15,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN48 : Nat := (show Entry (keep (fN0 wM48 wM47 ||| wM44 ||| wM16)) from by
  dsimp only [fN0,wM48,wM47,wM44,wM16,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN49 : Nat := (show Entry (keep (fN0 wM49 wM48 ||| wM45 ||| wM17)) from by
  dsimp only [fN0,wM49,wM48,wM45,wM17,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN50 : Nat := (show Entry (keep (fN0 wM50 wM49 ||| wM46 ||| wM18)) from by
  dsimp only [fN0,wM50,wM49,wM46,wM18,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN51 : Nat := (show Entry (keep (fN0 wM51 wM50 ||| wM47 ||| wM19)) from by
  dsimp only [fN0,wM51,wM50,wM47,wM19,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN52 : Nat := (show Entry (keep (fN0 wM52 wM51 ||| wM48 ||| wM20)) from by
  dsimp only [fN0,wM52,wM51,wM48,wM20,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN53 : Nat := (show Entry (keep (fN0 wM53 wM52 ||| wM49 ||| wM21)) from by
  dsimp only [fN0,wM53,wM52,wM49,wM21,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN54 : Nat := (show Entry (keep (fN0 wM54 wM53 ||| wM50 ||| wM22)) from by
  dsimp only [fN0,wM54,wM53,wM50,wM22,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN55 : Nat := (show Entry (keep (fN0 wM55 wM54 ||| wM51 ||| wM23)) from by
  dsimp only [fN0,wM55,wM54,wM51,wM23,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN56 : Nat := (show Entry (keep (fN0 wM56 wM55 ||| wM52 ||| wM24)) from by
  dsimp only [fN0,wM56,wM55,wM52,wM24,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN57 : Nat := (show Entry (keep (fN0 wM57 wM56 ||| wM53 ||| wM25)) from by
  dsimp only [fN0,wM57,wM56,wM53,wM25,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN58 : Nat := (show Entry (keep (fN0 wM58 wM57 ||| wM54 ||| wM26)) from by
  dsimp only [fN0,wM58,wM57,wM54,wM26,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN59 : Nat := (show Entry (keep (fN0 wM59 wM58 ||| wM55 ||| wM27)) from by
  dsimp only [fN0,wM59,wM58,wM55,wM27,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN60 : Nat := (show Entry (keep (fN0 wM60 wM59 ||| wM56 ||| wM28)) from by
  dsimp only [fN0,wM60,wM59,wM56,wM28,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN61 : Nat := (show Entry (keep (fN0 wM61 wM60 ||| wM57 ||| wM29)) from by
  dsimp only [fN0,wM61,wM60,wM57,wM29,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN62 : Nat := (show Entry (keep (fN0 wM62 wM61 ||| wM58 ||| wM30)) from by
  dsimp only [fN0,wM62,wM61,wM58,wM30,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN63 : Nat := (show Entry (keep (fN0 wM63 wM62 ||| wM59 ||| wM31)) from by
  dsimp only [fN0,wM63,wM62,wM59,wM31,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN64 : Nat := (show Entry (keep (fN0 wM64 wM63 ||| wM60 ||| wM32)) from by
  dsimp only [fN0,wM64,wM63,wM60,wM32,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN65 : Nat := (show Entry (keep (fN0 wM65 wM64 ||| wM61 ||| wM33)) from by
  dsimp only [fN0,wM65,wM64,wM61,wM33,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN66 : Nat := (show Entry (keep (fN0 wM66 wM65 ||| wM62 ||| wM34)) from by
  dsimp only [fN0,wM66,wM65,wM62,wM34,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN67 : Nat := (show Entry (keep (fN0 wM67 wM66 ||| wM63 ||| wM35)) from by
  dsimp only [fN0,wM67,wM66,wM63,wM35,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN68 : Nat := (show Entry (keep (fN0 wM68 wM67 ||| wM64 ||| wM36)) from by
  dsimp only [fN0,wM68,wM67,wM64,wM36,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN69 : Nat := (show Entry (keep (fN0 wM69 wM68 ||| wM65 ||| wM37)) from by
  dsimp only [fN0,wM69,wM68,wM65,wM37,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN70 : Nat := (show Entry (keep (fN0 wM70 wM69 ||| wM66 ||| wM38)) from by
  dsimp only [fN0,wM70,wM69,wM66,wM38,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN71 : Nat := (show Entry (keep (fN0 wM71 wM70 ||| wM67 ||| wM39)) from by
  dsimp only [fN0,wM71,wM70,wM67,wM39,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN72 : Nat := (show Entry (keep (fN0 wM72 wM71 ||| wM68 ||| wM40)) from by
  dsimp only [fN0,wM72,wM71,wM68,wM40,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN73 : Nat := (show Entry (keep (fN0 wM73 wM72 ||| wM69 ||| wM41)) from by
  dsimp only [fN0,wM73,wM72,wM69,wM41,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN74 : Nat := (show Entry (keep (fN0 wM74 wM73 ||| wM70 ||| wM42)) from by
  dsimp only [fN0,wM74,wM73,wM70,wM42,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN75 : Nat := (show Entry (keep (fN0 wM75 wM74 ||| wM71 ||| wM43)) from by
  dsimp only [fN0,wM75,wM74,wM71,wM43,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN76 : Nat := (show Entry (keep (fN0 wM76 wM75 ||| wM72 ||| wM44)) from by
  dsimp only [fN0,wM76,wM75,wM72,wM44,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN77 : Nat := (show Entry (keep (fN0 wM77 wM76 ||| wM73 ||| wM45)) from by
  dsimp only [fN0,wM77,wM76,wM73,wM45,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN78 : Nat := (show Entry (keep (fN0 wM78 wM77 ||| wM74 ||| wM46)) from by
  dsimp only [fN0,wM78,wM77,wM74,wM46,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN79 : Nat := (show Entry (keep (fN0 wM79 wM78 ||| wM75 ||| wM47)) from by
  dsimp only [fN0,wM79,wM78,wM75,wM47,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN80 : Nat := (show Entry (keep (fN0 wM80 wM79 ||| wM76 ||| wM48)) from by
  dsimp only [fN0,wM80,wM79,wM76,wM48,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN81 : Nat := (show Entry (keep (fN0 wM81 wM80 ||| wM77 ||| wM49)) from by
  dsimp only [fN0,wM81,wM80,wM77,wM49,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN82 : Nat := (show Entry (keep (fN0 wM82 wM81 ||| wM78 ||| wM50)) from by
  dsimp only [fN0,wM82,wM81,wM78,wM50,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN83 : Nat := (show Entry (keep (fN0 wM83 wM82 ||| wM79 ||| wM51)) from by
  dsimp only [fN0,wM83,wM82,wM79,wM51,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN84 : Nat := (show Entry (keep (fN0 wM84 wM83 ||| wM80 ||| wM52)) from by
  dsimp only [fN0,wM84,wM83,wM80,wM52,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN85 : Nat := (show Entry (keep (fN0 wM85 wM84 ||| wM81 ||| wM53)) from by
  dsimp only [fN0,wM85,wM84,wM81,wM53,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN86 : Nat := (show Entry (keep (fN0 wM86 wM85 ||| wM82 ||| wM54)) from by
  dsimp only [fN0,wM86,wM85,wM82,wM54,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN87 : Nat := (show Entry (keep (fN0 wM87 wM86 ||| wM83 ||| wM55)) from by
  dsimp only [fN0,wM87,wM86,wM83,wM55,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN88 : Nat := (show Entry (keep (fN0 wM88 wM87 ||| wM84 ||| wM56)) from by
  dsimp only [fN0,wM88,wM87,wM84,wM56,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN89 : Nat := (show Entry (keep (fN0 wM89 wM88 ||| wM85 ||| wM57)) from by
  dsimp only [fN0,wM89,wM88,wM85,wM57,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN90 : Nat := (show Entry (keep (fN0 wM90 wM89 ||| wM86 ||| wM58)) from by
  dsimp only [fN0,wM90,wM89,wM86,wM58,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN91 : Nat := (show Entry (keep (fN0 wM91 wM90 ||| wM87 ||| wM59)) from by
  dsimp only [fN0,wM91,wM90,wM87,wM59,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN92 : Nat := (show Entry (keep (fN0 wM92 wM91 ||| wM88 ||| wM60)) from by
  dsimp only [fN0,wM92,wM91,wM88,wM60,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN93 : Nat := (show Entry (keep (fN0 wM93 wM92 ||| wM89 ||| wM61)) from by
  dsimp only [fN0,wM93,wM92,wM89,wM61,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN94 : Nat := (show Entry (keep (fN0 wM94 wM93 ||| wM90 ||| wM62)) from by
  dsimp only [fN0,wM94,wM93,wM90,wM62,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN95 : Nat := (show Entry (keep (fN0 wM95 wM94 ||| wM91 ||| wM63)) from by
  dsimp only [fN0,wM95,wM94,wM91,wM63,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN96 : Nat := (show Entry (keep (fN0 wM96 wM95 ||| wM92 ||| wM64)) from by
  dsimp only [fN0,wM96,wM95,wM92,wM64,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN97 : Nat := (show Entry (keep (fN0 wM97 wM96 ||| wM93 ||| wM65)) from by
  dsimp only [fN0,wM97,wM96,wM93,wM65,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN98 : Nat := (show Entry (keep (fN0 wM98 wM97 ||| wM94 ||| wM66)) from by
  dsimp only [fN0,wM98,wM97,wM94,wM66,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN99 : Nat := (show Entry (keep (fN0 wM99 wM98 ||| wM95 ||| wM67)) from by
  dsimp only [fN0,wM99,wM98,wM95,wM67,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN100 : Nat := (show Entry (keep (fN0 wM100 wM99 ||| wM96 ||| wM68)) from by
  dsimp only [fN0,wM100,wM99,wM96,wM68,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN101 : Nat := (show Entry (keep (fN0 wM101 wM100 ||| wM97 ||| wM69)) from by
  dsimp only [fN0,wM101,wM100,wM97,wM69,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN102 : Nat := (show Entry (keep (fN0 wM102 wM101 ||| wM98 ||| wM70)) from by
  dsimp only [fN0,wM102,wM101,wM98,wM70,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN103 : Nat := (show Entry (keep (fN0 wM103 wM102 ||| wM99 ||| wM71)) from by
  dsimp only [fN0,wM103,wM102,wM99,wM71,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN104 : Nat := (show Entry (keep (fN0 wM104 wM103 ||| wM100 ||| wM72)) from by
  dsimp only [fN0,wM104,wM103,wM100,wM72,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN105 : Nat := (show Entry (keep (fN0 wM105 wM104 ||| wM101 ||| wM73)) from by
  dsimp only [fN0,wM105,wM104,wM101,wM73,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN106 : Nat := (show Entry (keep (fN0 wM106 wM105 ||| wM102 ||| wM74)) from by
  dsimp only [fN0,wM106,wM105,wM102,wM74,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN107 : Nat := (show Entry (keep (fN0 wM107 wM106 ||| wM103 ||| wM75)) from by
  dsimp only [fN0,wM107,wM106,wM103,wM75,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN108 : Nat := (show Entry (keep (fN0 wM108 wM107 ||| wM104 ||| wM76)) from by
  dsimp only [fN0,wM108,wM107,wM104,wM76,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN109 : Nat := (show Entry (keep (fN0 wM109 wM108 ||| wM105 ||| wM77)) from by
  dsimp only [fN0,wM109,wM108,wM105,wM77,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN110 : Nat := (show Entry (keep (fN0 wM110 wM109 ||| wM106 ||| wM78)) from by
  dsimp only [fN0,wM110,wM109,wM106,wM78,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN111 : Nat := (show Entry (keep (fN0 wM111 wM110 ||| wM107 ||| wM79)) from by
  dsimp only [fN0,wM111,wM110,wM107,wM79,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN112 : Nat := (show Entry (keep (fN0 wM112 wM111 ||| wM108 ||| wM80)) from by
  dsimp only [fN0,wM112,wM111,wM108,wM80,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN113 : Nat := (show Entry (keep (fN0 wM113 wM112 ||| wM109 ||| wM81)) from by
  dsimp only [fN0,wM113,wM112,wM109,wM81,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN114 : Nat := (show Entry (keep (fN0 wM114 wM113 ||| wM110 ||| wM82)) from by
  dsimp only [fN0,wM114,wM113,wM110,wM82,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN115 : Nat := (show Entry (keep (fN0 wM115 wM114 ||| wM111 ||| wM83)) from by
  dsimp only [fN0,wM115,wM114,wM111,wM83,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN116 : Nat := (show Entry (keep (fN0 wM116 wM115 ||| wM112 ||| wM84)) from by
  dsimp only [fN0,wM116,wM115,wM112,wM84,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN117 : Nat := (show Entry (keep (fN0 wM117 wM116 ||| wM113 ||| wM85)) from by
  dsimp only [fN0,wM117,wM116,wM113,wM85,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN118 : Nat := (show Entry (keep (fN0 wM118 wM117 ||| wM114 ||| wM86)) from by
  dsimp only [fN0,wM118,wM117,wM114,wM86,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN119 : Nat := (show Entry (keep (fN0 wM119 wM118 ||| wM115 ||| wM87)) from by
  dsimp only [fN0,wM119,wM118,wM115,wM87,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN120 : Nat := (show Entry (keep (fN0 wM120 wM119 ||| wM116 ||| wM88)) from by
  dsimp only [fN0,wM120,wM119,wM116,wM88,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN121 : Nat := (show Entry (keep (fN0 wM121 wM120 ||| wM117 ||| wM89)) from by
  dsimp only [fN0,wM121,wM120,wM117,wM89,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN122 : Nat := (show Entry (keep (fN0 wM122 wM121 ||| wM118 ||| wM90)) from by
  dsimp only [fN0,wM122,wM121,wM118,wM90,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN123 : Nat := (show Entry (keep (fN0 wM123 wM122 ||| wM119 ||| wM91)) from by
  dsimp only [fN0,wM123,wM122,wM119,wM91,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN124 : Nat := (show Entry (keep (fN0 wM124 wM123 ||| wM120 ||| wM92)) from by
  dsimp only [fN0,wM124,wM123,wM120,wM92,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN125 : Nat := (show Entry (keep (fN0 wM125 wM124 ||| wM121 ||| wM93)) from by
  dsimp only [fN0,wM125,wM124,wM121,wM93,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN126 : Nat := (show Entry (keep (fN0 wM126 wM125 ||| wM122 ||| wM94)) from by
  dsimp only [fN0,wM126,wM125,wM122,wM94,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wN127 : Nat := (show Entry (keep (fN0 wM127 wM126 ||| wM123 ||| wM95)) from by
  dsimp only [fN0,wM127,wM126,wM123,wM95,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def rN : List Nat := [wN0,wN1,wN2,wN3,wN4,wN5,wN6,wN7,wN8,wN9,wN10,wN11,wN12,wN13,wN14,wN15,wN16,wN17,wN18,wN19,wN20,wN21,wN22,wN23,wN24,wN25,wN26,wN27,wN28,wN29,wN30,wN31,wN32,wN33,wN34,wN35,wN36,wN37,wN38,wN39,wN40,wN41,wN42,wN43,wN44,wN45,wN46,wN47,wN48,wN49,wN50,wN51,wN52,wN53,wN54,wN55,wN56,wN57,wN58,wN59,wN60,wN61,wN62,wN63,wN64,wN65,wN66,wN67,wN68,wN69,wN70,wN71,wN72,wN73,wN74,wN75,wN76,wN77,wN78,wN79,wN80,wN81,wN82,wN83,wN84,wN85,wN86,wN87,wN88,wN89,wN90,wN91,wN92,wN93,wN94,wN95,wN96,wN97,wN98,wN99,wN100,wN101,wN102,wN103,wN104,wN105,wN106,wN107,wN108,wN109,wN110,wN111,wN112,wN113,wN114,wN115,wN116,wN117,wN118,wN119,wN120,wN121,wN122,wN123,wN124,wN125,wN126,wN127]
abbrev GN := Segment 33554432 rM m3 rN
theorem tN128 : GN 128 0 := empty _ _ _ _ _
theorem tN127 : GN 127 1 := grow _ _ _ _ 127 0 (by decide +kernel) tN128
theorem tN126 : GN 126 2 := grow _ _ _ _ 126 1 (by decide +kernel) tN127
theorem tN125 : GN 125 3 := grow _ _ _ _ 125 2 (by decide +kernel) tN126
theorem tN124 : GN 124 4 := grow _ _ _ _ 124 3 (by decide +kernel) tN125
theorem tN123 : GN 123 5 := grow _ _ _ _ 123 4 (by decide +kernel) tN124
theorem tN122 : GN 122 6 := grow _ _ _ _ 122 5 (by decide +kernel) tN123
theorem tN121 : GN 121 7 := grow _ _ _ _ 121 6 (by decide +kernel) tN122
theorem tN120 : GN 120 8 := grow _ _ _ _ 120 7 (by decide +kernel) tN121
theorem tN119 : GN 119 9 := grow _ _ _ _ 119 8 (by decide +kernel) tN120
theorem tN118 : GN 118 10 := grow _ _ _ _ 118 9 (by decide +kernel) tN119
theorem tN117 : GN 117 11 := grow _ _ _ _ 117 10 (by decide +kernel) tN118
theorem tN116 : GN 116 12 := grow _ _ _ _ 116 11 (by decide +kernel) tN117
theorem tN115 : GN 115 13 := grow _ _ _ _ 115 12 (by decide +kernel) tN116
theorem tN114 : GN 114 14 := grow _ _ _ _ 114 13 (by decide +kernel) tN115
theorem tN113 : GN 113 15 := grow _ _ _ _ 113 14 (by decide +kernel) tN114
theorem tN112 : GN 112 16 := grow _ _ _ _ 112 15 (by decide +kernel) tN113
theorem tN111 : GN 111 17 := grow _ _ _ _ 111 16 (by decide +kernel) tN112
theorem tN110 : GN 110 18 := grow _ _ _ _ 110 17 (by decide +kernel) tN111
theorem tN109 : GN 109 19 := grow _ _ _ _ 109 18 (by decide +kernel) tN110
theorem tN108 : GN 108 20 := grow _ _ _ _ 108 19 (by decide +kernel) tN109
theorem tN107 : GN 107 21 := grow _ _ _ _ 107 20 (by decide +kernel) tN108
theorem tN106 : GN 106 22 := grow _ _ _ _ 106 21 (by decide +kernel) tN107
theorem tN105 : GN 105 23 := grow _ _ _ _ 105 22 (by decide +kernel) tN106
theorem tN104 : GN 104 24 := grow _ _ _ _ 104 23 (by decide +kernel) tN105
theorem tN103 : GN 103 25 := grow _ _ _ _ 103 24 (by decide +kernel) tN104
theorem tN102 : GN 102 26 := grow _ _ _ _ 102 25 (by decide +kernel) tN103
theorem tN101 : GN 101 27 := grow _ _ _ _ 101 26 (by decide +kernel) tN102
theorem tN100 : GN 100 28 := grow _ _ _ _ 100 27 (by decide +kernel) tN101
theorem tN99 : GN 99 29 := grow _ _ _ _ 99 28 (by decide +kernel) tN100
theorem tN98 : GN 98 30 := grow _ _ _ _ 98 29 (by decide +kernel) tN99
theorem tN97 : GN 97 31 := grow _ _ _ _ 97 30 (by decide +kernel) tN98
theorem tN96 : GN 96 32 := grow _ _ _ _ 96 31 (by decide +kernel) tN97
theorem tN95 : GN 95 33 := grow _ _ _ _ 95 32 (by decide +kernel) tN96
theorem tN94 : GN 94 34 := grow _ _ _ _ 94 33 (by decide +kernel) tN95
theorem tN93 : GN 93 35 := grow _ _ _ _ 93 34 (by decide +kernel) tN94
theorem tN92 : GN 92 36 := grow _ _ _ _ 92 35 (by decide +kernel) tN93
theorem tN91 : GN 91 37 := grow _ _ _ _ 91 36 (by decide +kernel) tN92
theorem tN90 : GN 90 38 := grow _ _ _ _ 90 37 (by decide +kernel) tN91
theorem tN89 : GN 89 39 := grow _ _ _ _ 89 38 (by decide +kernel) tN90
theorem tN88 : GN 88 40 := grow _ _ _ _ 88 39 (by decide +kernel) tN89
theorem tN87 : GN 87 41 := grow _ _ _ _ 87 40 (by decide +kernel) tN88
theorem tN86 : GN 86 42 := grow _ _ _ _ 86 41 (by decide +kernel) tN87
theorem tN85 : GN 85 43 := grow _ _ _ _ 85 42 (by decide +kernel) tN86
theorem tN84 : GN 84 44 := grow _ _ _ _ 84 43 (by decide +kernel) tN85
theorem tN83 : GN 83 45 := grow _ _ _ _ 83 44 (by decide +kernel) tN84
theorem tN82 : GN 82 46 := grow _ _ _ _ 82 45 (by decide +kernel) tN83
theorem tN81 : GN 81 47 := grow _ _ _ _ 81 46 (by decide +kernel) tN82
theorem tN80 : GN 80 48 := grow _ _ _ _ 80 47 (by decide +kernel) tN81
theorem tN79 : GN 79 49 := grow _ _ _ _ 79 48 (by decide +kernel) tN80
theorem tN78 : GN 78 50 := grow _ _ _ _ 78 49 (by decide +kernel) tN79
theorem tN77 : GN 77 51 := grow _ _ _ _ 77 50 (by decide +kernel) tN78
theorem tN76 : GN 76 52 := grow _ _ _ _ 76 51 (by decide +kernel) tN77
theorem tN75 : GN 75 53 := grow _ _ _ _ 75 52 (by decide +kernel) tN76
theorem tN74 : GN 74 54 := grow _ _ _ _ 74 53 (by decide +kernel) tN75
theorem tN73 : GN 73 55 := grow _ _ _ _ 73 54 (by decide +kernel) tN74
theorem tN72 : GN 72 56 := grow _ _ _ _ 72 55 (by decide +kernel) tN73
theorem tN71 : GN 71 57 := grow _ _ _ _ 71 56 (by decide +kernel) tN72
theorem tN70 : GN 70 58 := grow _ _ _ _ 70 57 (by decide +kernel) tN71
theorem tN69 : GN 69 59 := grow _ _ _ _ 69 58 (by decide +kernel) tN70
theorem tN68 : GN 68 60 := grow _ _ _ _ 68 59 (by decide +kernel) tN69
theorem tN67 : GN 67 61 := grow _ _ _ _ 67 60 (by decide +kernel) tN68
theorem tN66 : GN 66 62 := grow _ _ _ _ 66 61 (by decide +kernel) tN67
theorem tN65 : GN 65 63 := grow _ _ _ _ 65 62 (by decide +kernel) tN66
theorem tN64 : GN 64 64 := grow _ _ _ _ 64 63 (by decide +kernel) tN65
theorem tN63 : GN 63 65 := grow _ _ _ _ 63 64 (by decide +kernel) tN64
theorem tN62 : GN 62 66 := grow _ _ _ _ 62 65 (by decide +kernel) tN63
theorem tN61 : GN 61 67 := grow _ _ _ _ 61 66 (by decide +kernel) tN62
theorem tN60 : GN 60 68 := grow _ _ _ _ 60 67 (by decide +kernel) tN61
theorem tN59 : GN 59 69 := grow _ _ _ _ 59 68 (by decide +kernel) tN60
theorem tN58 : GN 58 70 := grow _ _ _ _ 58 69 (by decide +kernel) tN59
theorem tN57 : GN 57 71 := grow _ _ _ _ 57 70 (by decide +kernel) tN58
theorem tN56 : GN 56 72 := grow _ _ _ _ 56 71 (by decide +kernel) tN57
theorem tN55 : GN 55 73 := grow _ _ _ _ 55 72 (by decide +kernel) tN56
theorem tN54 : GN 54 74 := grow _ _ _ _ 54 73 (by decide +kernel) tN55
theorem tN53 : GN 53 75 := grow _ _ _ _ 53 74 (by decide +kernel) tN54
theorem tN52 : GN 52 76 := grow _ _ _ _ 52 75 (by decide +kernel) tN53
theorem tN51 : GN 51 77 := grow _ _ _ _ 51 76 (by decide +kernel) tN52
theorem tN50 : GN 50 78 := grow _ _ _ _ 50 77 (by decide +kernel) tN51
theorem tN49 : GN 49 79 := grow _ _ _ _ 49 78 (by decide +kernel) tN50
theorem tN48 : GN 48 80 := grow _ _ _ _ 48 79 (by decide +kernel) tN49
theorem tN47 : GN 47 81 := grow _ _ _ _ 47 80 (by decide +kernel) tN48
theorem tN46 : GN 46 82 := grow _ _ _ _ 46 81 (by decide +kernel) tN47
theorem tN45 : GN 45 83 := grow _ _ _ _ 45 82 (by decide +kernel) tN46
theorem tN44 : GN 44 84 := grow _ _ _ _ 44 83 (by decide +kernel) tN45
theorem tN43 : GN 43 85 := grow _ _ _ _ 43 84 (by decide +kernel) tN44
theorem tN42 : GN 42 86 := grow _ _ _ _ 42 85 (by decide +kernel) tN43
theorem tN41 : GN 41 87 := grow _ _ _ _ 41 86 (by decide +kernel) tN42
theorem tN40 : GN 40 88 := grow _ _ _ _ 40 87 (by decide +kernel) tN41
theorem tN39 : GN 39 89 := grow _ _ _ _ 39 88 (by decide +kernel) tN40
theorem tN38 : GN 38 90 := grow _ _ _ _ 38 89 (by decide +kernel) tN39
theorem tN37 : GN 37 91 := grow _ _ _ _ 37 90 (by decide +kernel) tN38
theorem tN36 : GN 36 92 := grow _ _ _ _ 36 91 (by decide +kernel) tN37
theorem tN35 : GN 35 93 := grow _ _ _ _ 35 92 (by decide +kernel) tN36
theorem tN34 : GN 34 94 := grow _ _ _ _ 34 93 (by decide +kernel) tN35
theorem tN33 : GN 33 95 := grow _ _ _ _ 33 94 (by decide +kernel) tN34
theorem tN32 : GN 32 96 := grow _ _ _ _ 32 95 (by decide +kernel) tN33
theorem tN31 : GN 31 97 := grow _ _ _ _ 31 96 (by decide +kernel) tN32
theorem tN30 : GN 30 98 := grow _ _ _ _ 30 97 (by decide +kernel) tN31
theorem tN29 : GN 29 99 := grow _ _ _ _ 29 98 (by decide +kernel) tN30
theorem tN28 : GN 28 100 := grow _ _ _ _ 28 99 (by decide +kernel) tN29
theorem tN27 : GN 27 101 := grow _ _ _ _ 27 100 (by decide +kernel) tN28
theorem tN26 : GN 26 102 := grow _ _ _ _ 26 101 (by decide +kernel) tN27
theorem tN25 : GN 25 103 := grow _ _ _ _ 25 102 (by decide +kernel) tN26
theorem tN24 : GN 24 104 := grow _ _ _ _ 24 103 (by decide +kernel) tN25
theorem tN23 : GN 23 105 := grow _ _ _ _ 23 104 (by decide +kernel) tN24
theorem tN22 : GN 22 106 := grow _ _ _ _ 22 105 (by decide +kernel) tN23
theorem tN21 : GN 21 107 := grow _ _ _ _ 21 106 (by decide +kernel) tN22
theorem tN20 : GN 20 108 := grow _ _ _ _ 20 107 (by decide +kernel) tN21
theorem tN19 : GN 19 109 := grow _ _ _ _ 19 108 (by decide +kernel) tN20
theorem tN18 : GN 18 110 := grow _ _ _ _ 18 109 (by decide +kernel) tN19
theorem tN17 : GN 17 111 := grow _ _ _ _ 17 110 (by decide +kernel) tN18
theorem tN16 : GN 16 112 := grow _ _ _ _ 16 111 (by decide +kernel) tN17
theorem tN15 : GN 15 113 := grow _ _ _ _ 15 112 (by decide +kernel) tN16
theorem tN14 : GN 14 114 := grow _ _ _ _ 14 113 (by decide +kernel) tN15
theorem tN13 : GN 13 115 := grow _ _ _ _ 13 114 (by decide +kernel) tN14
theorem tN12 : GN 12 116 := grow _ _ _ _ 12 115 (by decide +kernel) tN13
theorem tN11 : GN 11 117 := grow _ _ _ _ 11 116 (by decide +kernel) tN12
theorem tN10 : GN 10 118 := grow _ _ _ _ 10 117 (by decide +kernel) tN11
theorem tN9 : GN 9 119 := grow _ _ _ _ 9 118 (by decide +kernel) tN10
theorem tN8 : GN 8 120 := grow _ _ _ _ 8 119 (by decide +kernel) tN9
theorem tN7 : GN 7 121 := grow _ _ _ _ 7 120 (by decide +kernel) tN8
theorem tN6 : GN 6 122 := grow _ _ _ _ 6 121 (by decide +kernel) tN7
theorem tN5 : GN 5 123 := grow _ _ _ _ 5 122 (by decide +kernel) tN6
theorem tN4 : GN 4 124 := grow _ _ _ _ 4 123 (by decide +kernel) tN5
theorem tN3 : GN 3 125 := grow _ _ _ _ 3 124 (by decide +kernel) tN4
theorem tN2 : GN 2 126 := grow _ _ _ _ 2 125 (by decide +kernel) tN3
theorem tN1 : GN 1 127 := grow _ _ _ _ 1 126 (by decide +kernel) tN2
theorem tN0 : GN 0 128 := grow _ _ _ _ 0 127 (by decide +kernel) tN1
theorem hN : Holds 33554432 128 [m3,m4,m0,m13,m11,m5,m7,m6,m10,m14,m9,m12,m8] rN := stage _ _ (by decide) _ _ _ _ hM tN0
#print axioms hN
def fO0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 4) ||| (a <<< 16) ||| (a <<< 64) ||| (a <<< 256) ||| (a <<< 1024) ||| (a <<< 4096) ||| (a <<< 16384) ||| (a <<< 65536) ||| (a <<< 262144) ||| (a <<< 1048576) ||| (a <<< 4194304) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554428) ||| (b >>> 33554416) ||| (b >>> 33554368) ||| (b >>> 33554176) ||| (b >>> 33553408) ||| (b >>> 33550336) ||| (b >>> 33538048) ||| (b >>> 33488896) ||| (b >>> 33292288) ||| (b >>> 32505856) ||| (b >>> 29360128) ||| (b >>> 16777216)
def wO0 : Nat := (show Entry (keep (fO0 wN0 0)) from by
  dsimp only [fO0,wN0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO1 : Nat := (show Entry (keep (fO0 wN1 wN0)) from by
  dsimp only [fO0,wN1,wN0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO2 : Nat := (show Entry (keep (fO0 wN2 wN1 ||| wN0)) from by
  dsimp only [fO0,wN2,wN1,wN0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO3 : Nat := (show Entry (keep (fO0 wN3 wN2 ||| wN1)) from by
  dsimp only [fO0,wN3,wN2,wN1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO4 : Nat := (show Entry (keep (fO0 wN4 wN3 ||| wN2)) from by
  dsimp only [fO0,wN4,wN3,wN2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO5 : Nat := (show Entry (keep (fO0 wN5 wN4 ||| wN3)) from by
  dsimp only [fO0,wN5,wN4,wN3,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO6 : Nat := (show Entry (keep (fO0 wN6 wN5 ||| wN4)) from by
  dsimp only [fO0,wN6,wN5,wN4,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO7 : Nat := (show Entry (keep (fO0 wN7 wN6 ||| wN5)) from by
  dsimp only [fO0,wN7,wN6,wN5,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO8 : Nat := (show Entry (keep (fO0 wN8 wN7 ||| wN6 ||| wN0)) from by
  dsimp only [fO0,wN8,wN7,wN6,wN0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO9 : Nat := (show Entry (keep (fO0 wN9 wN8 ||| wN7 ||| wN1)) from by
  dsimp only [fO0,wN9,wN8,wN7,wN1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO10 : Nat := (show Entry (keep (fO0 wN10 wN9 ||| wN8 ||| wN2)) from by
  dsimp only [fO0,wN10,wN9,wN8,wN2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO11 : Nat := (show Entry (keep (fO0 wN11 wN10 ||| wN9 ||| wN3)) from by
  dsimp only [fO0,wN11,wN10,wN9,wN3,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO12 : Nat := (show Entry (keep (fO0 wN12 wN11 ||| wN10 ||| wN4)) from by
  dsimp only [fO0,wN12,wN11,wN10,wN4,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO13 : Nat := (show Entry (keep (fO0 wN13 wN12 ||| wN11 ||| wN5)) from by
  dsimp only [fO0,wN13,wN12,wN11,wN5,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO14 : Nat := (show Entry (keep (fO0 wN14 wN13 ||| wN12 ||| wN6)) from by
  dsimp only [fO0,wN14,wN13,wN12,wN6,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO15 : Nat := (show Entry (keep (fO0 wN15 wN14 ||| wN13 ||| wN7)) from by
  dsimp only [fO0,wN15,wN14,wN13,wN7,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO16 : Nat := (show Entry (keep (fO0 wN16 wN15 ||| wN14 ||| wN8)) from by
  dsimp only [fO0,wN16,wN15,wN14,wN8,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO17 : Nat := (show Entry (keep (fO0 wN17 wN16 ||| wN15 ||| wN9)) from by
  dsimp only [fO0,wN17,wN16,wN15,wN9,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO18 : Nat := (show Entry (keep (fO0 wN18 wN17 ||| wN16 ||| wN10)) from by
  dsimp only [fO0,wN18,wN17,wN16,wN10,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO19 : Nat := (show Entry (keep (fO0 wN19 wN18 ||| wN17 ||| wN11)) from by
  dsimp only [fO0,wN19,wN18,wN17,wN11,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO20 : Nat := (show Entry (keep (fO0 wN20 wN19 ||| wN18 ||| wN12)) from by
  dsimp only [fO0,wN20,wN19,wN18,wN12,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO21 : Nat := (show Entry (keep (fO0 wN21 wN20 ||| wN19 ||| wN13)) from by
  dsimp only [fO0,wN21,wN20,wN19,wN13,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO22 : Nat := (show Entry (keep (fO0 wN22 wN21 ||| wN20 ||| wN14)) from by
  dsimp only [fO0,wN22,wN21,wN20,wN14,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO23 : Nat := (show Entry (keep (fO0 wN23 wN22 ||| wN21 ||| wN15)) from by
  dsimp only [fO0,wN23,wN22,wN21,wN15,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO24 : Nat := (show Entry (keep (fO0 wN24 wN23 ||| wN22 ||| wN16)) from by
  dsimp only [fO0,wN24,wN23,wN22,wN16,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO25 : Nat := (show Entry (keep (fO0 wN25 wN24 ||| wN23 ||| wN17)) from by
  dsimp only [fO0,wN25,wN24,wN23,wN17,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO26 : Nat := (show Entry (keep (fO0 wN26 wN25 ||| wN24 ||| wN18)) from by
  dsimp only [fO0,wN26,wN25,wN24,wN18,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO27 : Nat := (show Entry (keep (fO0 wN27 wN26 ||| wN25 ||| wN19)) from by
  dsimp only [fO0,wN27,wN26,wN25,wN19,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO28 : Nat := (show Entry (keep (fO0 wN28 wN27 ||| wN26 ||| wN20)) from by
  dsimp only [fO0,wN28,wN27,wN26,wN20,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO29 : Nat := (show Entry (keep (fO0 wN29 wN28 ||| wN27 ||| wN21)) from by
  dsimp only [fO0,wN29,wN28,wN27,wN21,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO30 : Nat := (show Entry (keep (fO0 wN30 wN29 ||| wN28 ||| wN22)) from by
  dsimp only [fO0,wN30,wN29,wN28,wN22,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO31 : Nat := (show Entry (keep (fO0 wN31 wN30 ||| wN29 ||| wN23)) from by
  dsimp only [fO0,wN31,wN30,wN29,wN23,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO32 : Nat := (show Entry (keep (fO0 wN32 wN31 ||| wN30 ||| wN24 ||| wN0)) from by
  dsimp only [fO0,wN32,wN31,wN30,wN24,wN0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO33 : Nat := (show Entry (keep (fO0 wN33 wN32 ||| wN31 ||| wN25 ||| wN1)) from by
  dsimp only [fO0,wN33,wN32,wN31,wN25,wN1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO34 : Nat := (show Entry (keep (fO0 wN34 wN33 ||| wN32 ||| wN26 ||| wN2)) from by
  dsimp only [fO0,wN34,wN33,wN32,wN26,wN2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO35 : Nat := (show Entry (keep (fO0 wN35 wN34 ||| wN33 ||| wN27 ||| wN3)) from by
  dsimp only [fO0,wN35,wN34,wN33,wN27,wN3,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO36 : Nat := (show Entry (keep (fO0 wN36 wN35 ||| wN34 ||| wN28 ||| wN4)) from by
  dsimp only [fO0,wN36,wN35,wN34,wN28,wN4,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO37 : Nat := (show Entry (keep (fO0 wN37 wN36 ||| wN35 ||| wN29 ||| wN5)) from by
  dsimp only [fO0,wN37,wN36,wN35,wN29,wN5,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO38 : Nat := (show Entry (keep (fO0 wN38 wN37 ||| wN36 ||| wN30 ||| wN6)) from by
  dsimp only [fO0,wN38,wN37,wN36,wN30,wN6,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO39 : Nat := (show Entry (keep (fO0 wN39 wN38 ||| wN37 ||| wN31 ||| wN7)) from by
  dsimp only [fO0,wN39,wN38,wN37,wN31,wN7,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO40 : Nat := (show Entry (keep (fO0 wN40 wN39 ||| wN38 ||| wN32 ||| wN8)) from by
  dsimp only [fO0,wN40,wN39,wN38,wN32,wN8,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO41 : Nat := (show Entry (keep (fO0 wN41 wN40 ||| wN39 ||| wN33 ||| wN9)) from by
  dsimp only [fO0,wN41,wN40,wN39,wN33,wN9,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO42 : Nat := (show Entry (keep (fO0 wN42 wN41 ||| wN40 ||| wN34 ||| wN10)) from by
  dsimp only [fO0,wN42,wN41,wN40,wN34,wN10,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO43 : Nat := (show Entry (keep (fO0 wN43 wN42 ||| wN41 ||| wN35 ||| wN11)) from by
  dsimp only [fO0,wN43,wN42,wN41,wN35,wN11,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO44 : Nat := (show Entry (keep (fO0 wN44 wN43 ||| wN42 ||| wN36 ||| wN12)) from by
  dsimp only [fO0,wN44,wN43,wN42,wN36,wN12,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO45 : Nat := (show Entry (keep (fO0 wN45 wN44 ||| wN43 ||| wN37 ||| wN13)) from by
  dsimp only [fO0,wN45,wN44,wN43,wN37,wN13,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO46 : Nat := (show Entry (keep (fO0 wN46 wN45 ||| wN44 ||| wN38 ||| wN14)) from by
  dsimp only [fO0,wN46,wN45,wN44,wN38,wN14,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO47 : Nat := (show Entry (keep (fO0 wN47 wN46 ||| wN45 ||| wN39 ||| wN15)) from by
  dsimp only [fO0,wN47,wN46,wN45,wN39,wN15,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO48 : Nat := (show Entry (keep (fO0 wN48 wN47 ||| wN46 ||| wN40 ||| wN16)) from by
  dsimp only [fO0,wN48,wN47,wN46,wN40,wN16,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO49 : Nat := (show Entry (keep (fO0 wN49 wN48 ||| wN47 ||| wN41 ||| wN17)) from by
  dsimp only [fO0,wN49,wN48,wN47,wN41,wN17,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO50 : Nat := (show Entry (keep (fO0 wN50 wN49 ||| wN48 ||| wN42 ||| wN18)) from by
  dsimp only [fO0,wN50,wN49,wN48,wN42,wN18,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO51 : Nat := (show Entry (keep (fO0 wN51 wN50 ||| wN49 ||| wN43 ||| wN19)) from by
  dsimp only [fO0,wN51,wN50,wN49,wN43,wN19,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO52 : Nat := (show Entry (keep (fO0 wN52 wN51 ||| wN50 ||| wN44 ||| wN20)) from by
  dsimp only [fO0,wN52,wN51,wN50,wN44,wN20,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO53 : Nat := (show Entry (keep (fO0 wN53 wN52 ||| wN51 ||| wN45 ||| wN21)) from by
  dsimp only [fO0,wN53,wN52,wN51,wN45,wN21,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO54 : Nat := (show Entry (keep (fO0 wN54 wN53 ||| wN52 ||| wN46 ||| wN22)) from by
  dsimp only [fO0,wN54,wN53,wN52,wN46,wN22,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO55 : Nat := (show Entry (keep (fO0 wN55 wN54 ||| wN53 ||| wN47 ||| wN23)) from by
  dsimp only [fO0,wN55,wN54,wN53,wN47,wN23,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO56 : Nat := (show Entry (keep (fO0 wN56 wN55 ||| wN54 ||| wN48 ||| wN24)) from by
  dsimp only [fO0,wN56,wN55,wN54,wN48,wN24,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO57 : Nat := (show Entry (keep (fO0 wN57 wN56 ||| wN55 ||| wN49 ||| wN25)) from by
  dsimp only [fO0,wN57,wN56,wN55,wN49,wN25,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO58 : Nat := (show Entry (keep (fO0 wN58 wN57 ||| wN56 ||| wN50 ||| wN26)) from by
  dsimp only [fO0,wN58,wN57,wN56,wN50,wN26,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO59 : Nat := (show Entry (keep (fO0 wN59 wN58 ||| wN57 ||| wN51 ||| wN27)) from by
  dsimp only [fO0,wN59,wN58,wN57,wN51,wN27,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO60 : Nat := (show Entry (keep (fO0 wN60 wN59 ||| wN58 ||| wN52 ||| wN28)) from by
  dsimp only [fO0,wN60,wN59,wN58,wN52,wN28,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO61 : Nat := (show Entry (keep (fO0 wN61 wN60 ||| wN59 ||| wN53 ||| wN29)) from by
  dsimp only [fO0,wN61,wN60,wN59,wN53,wN29,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO62 : Nat := (show Entry (keep (fO0 wN62 wN61 ||| wN60 ||| wN54 ||| wN30)) from by
  dsimp only [fO0,wN62,wN61,wN60,wN54,wN30,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO63 : Nat := (show Entry (keep (fO0 wN63 wN62 ||| wN61 ||| wN55 ||| wN31)) from by
  dsimp only [fO0,wN63,wN62,wN61,wN55,wN31,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO64 : Nat := (show Entry (keep (fO0 wN64 wN63 ||| wN62 ||| wN56 ||| wN32)) from by
  dsimp only [fO0,wN64,wN63,wN62,wN56,wN32,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO65 : Nat := (show Entry (keep (fO0 wN65 wN64 ||| wN63 ||| wN57 ||| wN33)) from by
  dsimp only [fO0,wN65,wN64,wN63,wN57,wN33,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO66 : Nat := (show Entry (keep (fO0 wN66 wN65 ||| wN64 ||| wN58 ||| wN34)) from by
  dsimp only [fO0,wN66,wN65,wN64,wN58,wN34,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO67 : Nat := (show Entry (keep (fO0 wN67 wN66 ||| wN65 ||| wN59 ||| wN35)) from by
  dsimp only [fO0,wN67,wN66,wN65,wN59,wN35,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO68 : Nat := (show Entry (keep (fO0 wN68 wN67 ||| wN66 ||| wN60 ||| wN36)) from by
  dsimp only [fO0,wN68,wN67,wN66,wN60,wN36,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO69 : Nat := (show Entry (keep (fO0 wN69 wN68 ||| wN67 ||| wN61 ||| wN37)) from by
  dsimp only [fO0,wN69,wN68,wN67,wN61,wN37,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO70 : Nat := (show Entry (keep (fO0 wN70 wN69 ||| wN68 ||| wN62 ||| wN38)) from by
  dsimp only [fO0,wN70,wN69,wN68,wN62,wN38,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO71 : Nat := (show Entry (keep (fO0 wN71 wN70 ||| wN69 ||| wN63 ||| wN39)) from by
  dsimp only [fO0,wN71,wN70,wN69,wN63,wN39,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO72 : Nat := (show Entry (keep (fO0 wN72 wN71 ||| wN70 ||| wN64 ||| wN40)) from by
  dsimp only [fO0,wN72,wN71,wN70,wN64,wN40,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO73 : Nat := (show Entry (keep (fO0 wN73 wN72 ||| wN71 ||| wN65 ||| wN41)) from by
  dsimp only [fO0,wN73,wN72,wN71,wN65,wN41,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO74 : Nat := (show Entry (keep (fO0 wN74 wN73 ||| wN72 ||| wN66 ||| wN42)) from by
  dsimp only [fO0,wN74,wN73,wN72,wN66,wN42,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO75 : Nat := (show Entry (keep (fO0 wN75 wN74 ||| wN73 ||| wN67 ||| wN43)) from by
  dsimp only [fO0,wN75,wN74,wN73,wN67,wN43,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO76 : Nat := (show Entry (keep (fO0 wN76 wN75 ||| wN74 ||| wN68 ||| wN44)) from by
  dsimp only [fO0,wN76,wN75,wN74,wN68,wN44,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO77 : Nat := (show Entry (keep (fO0 wN77 wN76 ||| wN75 ||| wN69 ||| wN45)) from by
  dsimp only [fO0,wN77,wN76,wN75,wN69,wN45,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO78 : Nat := (show Entry (keep (fO0 wN78 wN77 ||| wN76 ||| wN70 ||| wN46)) from by
  dsimp only [fO0,wN78,wN77,wN76,wN70,wN46,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO79 : Nat := (show Entry (keep (fO0 wN79 wN78 ||| wN77 ||| wN71 ||| wN47)) from by
  dsimp only [fO0,wN79,wN78,wN77,wN71,wN47,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO80 : Nat := (show Entry (keep (fO0 wN80 wN79 ||| wN78 ||| wN72 ||| wN48)) from by
  dsimp only [fO0,wN80,wN79,wN78,wN72,wN48,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO81 : Nat := (show Entry (keep (fO0 wN81 wN80 ||| wN79 ||| wN73 ||| wN49)) from by
  dsimp only [fO0,wN81,wN80,wN79,wN73,wN49,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO82 : Nat := (show Entry (keep (fO0 wN82 wN81 ||| wN80 ||| wN74 ||| wN50)) from by
  dsimp only [fO0,wN82,wN81,wN80,wN74,wN50,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO83 : Nat := (show Entry (keep (fO0 wN83 wN82 ||| wN81 ||| wN75 ||| wN51)) from by
  dsimp only [fO0,wN83,wN82,wN81,wN75,wN51,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO84 : Nat := (show Entry (keep (fO0 wN84 wN83 ||| wN82 ||| wN76 ||| wN52)) from by
  dsimp only [fO0,wN84,wN83,wN82,wN76,wN52,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO85 : Nat := (show Entry (keep (fO0 wN85 wN84 ||| wN83 ||| wN77 ||| wN53)) from by
  dsimp only [fO0,wN85,wN84,wN83,wN77,wN53,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO86 : Nat := (show Entry (keep (fO0 wN86 wN85 ||| wN84 ||| wN78 ||| wN54)) from by
  dsimp only [fO0,wN86,wN85,wN84,wN78,wN54,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO87 : Nat := (show Entry (keep (fO0 wN87 wN86 ||| wN85 ||| wN79 ||| wN55)) from by
  dsimp only [fO0,wN87,wN86,wN85,wN79,wN55,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO88 : Nat := (show Entry (keep (fO0 wN88 wN87 ||| wN86 ||| wN80 ||| wN56)) from by
  dsimp only [fO0,wN88,wN87,wN86,wN80,wN56,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO89 : Nat := (show Entry (keep (fO0 wN89 wN88 ||| wN87 ||| wN81 ||| wN57)) from by
  dsimp only [fO0,wN89,wN88,wN87,wN81,wN57,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO90 : Nat := (show Entry (keep (fO0 wN90 wN89 ||| wN88 ||| wN82 ||| wN58)) from by
  dsimp only [fO0,wN90,wN89,wN88,wN82,wN58,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO91 : Nat := (show Entry (keep (fO0 wN91 wN90 ||| wN89 ||| wN83 ||| wN59)) from by
  dsimp only [fO0,wN91,wN90,wN89,wN83,wN59,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO92 : Nat := (show Entry (keep (fO0 wN92 wN91 ||| wN90 ||| wN84 ||| wN60)) from by
  dsimp only [fO0,wN92,wN91,wN90,wN84,wN60,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO93 : Nat := (show Entry (keep (fO0 wN93 wN92 ||| wN91 ||| wN85 ||| wN61)) from by
  dsimp only [fO0,wN93,wN92,wN91,wN85,wN61,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO94 : Nat := (show Entry (keep (fO0 wN94 wN93 ||| wN92 ||| wN86 ||| wN62)) from by
  dsimp only [fO0,wN94,wN93,wN92,wN86,wN62,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO95 : Nat := (show Entry (keep (fO0 wN95 wN94 ||| wN93 ||| wN87 ||| wN63)) from by
  dsimp only [fO0,wN95,wN94,wN93,wN87,wN63,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO96 : Nat := (show Entry (keep (fO0 wN96 wN95 ||| wN94 ||| wN88 ||| wN64)) from by
  dsimp only [fO0,wN96,wN95,wN94,wN88,wN64,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO97 : Nat := (show Entry (keep (fO0 wN97 wN96 ||| wN95 ||| wN89 ||| wN65)) from by
  dsimp only [fO0,wN97,wN96,wN95,wN89,wN65,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO98 : Nat := (show Entry (keep (fO0 wN98 wN97 ||| wN96 ||| wN90 ||| wN66)) from by
  dsimp only [fO0,wN98,wN97,wN96,wN90,wN66,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO99 : Nat := (show Entry (keep (fO0 wN99 wN98 ||| wN97 ||| wN91 ||| wN67)) from by
  dsimp only [fO0,wN99,wN98,wN97,wN91,wN67,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO100 : Nat := (show Entry (keep (fO0 wN100 wN99 ||| wN98 ||| wN92 ||| wN68)) from by
  dsimp only [fO0,wN100,wN99,wN98,wN92,wN68,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO101 : Nat := (show Entry (keep (fO0 wN101 wN100 ||| wN99 ||| wN93 ||| wN69)) from by
  dsimp only [fO0,wN101,wN100,wN99,wN93,wN69,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO102 : Nat := (show Entry (keep (fO0 wN102 wN101 ||| wN100 ||| wN94 ||| wN70)) from by
  dsimp only [fO0,wN102,wN101,wN100,wN94,wN70,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO103 : Nat := (show Entry (keep (fO0 wN103 wN102 ||| wN101 ||| wN95 ||| wN71)) from by
  dsimp only [fO0,wN103,wN102,wN101,wN95,wN71,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO104 : Nat := (show Entry (keep (fO0 wN104 wN103 ||| wN102 ||| wN96 ||| wN72)) from by
  dsimp only [fO0,wN104,wN103,wN102,wN96,wN72,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO105 : Nat := (show Entry (keep (fO0 wN105 wN104 ||| wN103 ||| wN97 ||| wN73)) from by
  dsimp only [fO0,wN105,wN104,wN103,wN97,wN73,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO106 : Nat := (show Entry (keep (fO0 wN106 wN105 ||| wN104 ||| wN98 ||| wN74)) from by
  dsimp only [fO0,wN106,wN105,wN104,wN98,wN74,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO107 : Nat := (show Entry (keep (fO0 wN107 wN106 ||| wN105 ||| wN99 ||| wN75)) from by
  dsimp only [fO0,wN107,wN106,wN105,wN99,wN75,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO108 : Nat := (show Entry (keep (fO0 wN108 wN107 ||| wN106 ||| wN100 ||| wN76)) from by
  dsimp only [fO0,wN108,wN107,wN106,wN100,wN76,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO109 : Nat := (show Entry (keep (fO0 wN109 wN108 ||| wN107 ||| wN101 ||| wN77)) from by
  dsimp only [fO0,wN109,wN108,wN107,wN101,wN77,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO110 : Nat := (show Entry (keep (fO0 wN110 wN109 ||| wN108 ||| wN102 ||| wN78)) from by
  dsimp only [fO0,wN110,wN109,wN108,wN102,wN78,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO111 : Nat := (show Entry (keep (fO0 wN111 wN110 ||| wN109 ||| wN103 ||| wN79)) from by
  dsimp only [fO0,wN111,wN110,wN109,wN103,wN79,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO112 : Nat := (show Entry (keep (fO0 wN112 wN111 ||| wN110 ||| wN104 ||| wN80)) from by
  dsimp only [fO0,wN112,wN111,wN110,wN104,wN80,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO113 : Nat := (show Entry (keep (fO0 wN113 wN112 ||| wN111 ||| wN105 ||| wN81)) from by
  dsimp only [fO0,wN113,wN112,wN111,wN105,wN81,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO114 : Nat := (show Entry (keep (fO0 wN114 wN113 ||| wN112 ||| wN106 ||| wN82)) from by
  dsimp only [fO0,wN114,wN113,wN112,wN106,wN82,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO115 : Nat := (show Entry (keep (fO0 wN115 wN114 ||| wN113 ||| wN107 ||| wN83)) from by
  dsimp only [fO0,wN115,wN114,wN113,wN107,wN83,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO116 : Nat := (show Entry (keep (fO0 wN116 wN115 ||| wN114 ||| wN108 ||| wN84)) from by
  dsimp only [fO0,wN116,wN115,wN114,wN108,wN84,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO117 : Nat := (show Entry (keep (fO0 wN117 wN116 ||| wN115 ||| wN109 ||| wN85)) from by
  dsimp only [fO0,wN117,wN116,wN115,wN109,wN85,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO118 : Nat := (show Entry (keep (fO0 wN118 wN117 ||| wN116 ||| wN110 ||| wN86)) from by
  dsimp only [fO0,wN118,wN117,wN116,wN110,wN86,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO119 : Nat := (show Entry (keep (fO0 wN119 wN118 ||| wN117 ||| wN111 ||| wN87)) from by
  dsimp only [fO0,wN119,wN118,wN117,wN111,wN87,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO120 : Nat := (show Entry (keep (fO0 wN120 wN119 ||| wN118 ||| wN112 ||| wN88)) from by
  dsimp only [fO0,wN120,wN119,wN118,wN112,wN88,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO121 : Nat := (show Entry (keep (fO0 wN121 wN120 ||| wN119 ||| wN113 ||| wN89)) from by
  dsimp only [fO0,wN121,wN120,wN119,wN113,wN89,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO122 : Nat := (show Entry (keep (fO0 wN122 wN121 ||| wN120 ||| wN114 ||| wN90)) from by
  dsimp only [fO0,wN122,wN121,wN120,wN114,wN90,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO123 : Nat := (show Entry (keep (fO0 wN123 wN122 ||| wN121 ||| wN115 ||| wN91)) from by
  dsimp only [fO0,wN123,wN122,wN121,wN115,wN91,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO124 : Nat := (show Entry (keep (fO0 wN124 wN123 ||| wN122 ||| wN116 ||| wN92)) from by
  dsimp only [fO0,wN124,wN123,wN122,wN116,wN92,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO125 : Nat := (show Entry (keep (fO0 wN125 wN124 ||| wN123 ||| wN117 ||| wN93)) from by
  dsimp only [fO0,wN125,wN124,wN123,wN117,wN93,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO126 : Nat := (show Entry (keep (fO0 wN126 wN125 ||| wN124 ||| wN118 ||| wN94)) from by
  dsimp only [fO0,wN126,wN125,wN124,wN118,wN94,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wO127 : Nat := (show Entry (keep (fO0 wN127 wN126 ||| wN125 ||| wN119 ||| wN95)) from by
  dsimp only [fO0,wN127,wN126,wN125,wN119,wN95,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def rO : List Nat := [wO0,wO1,wO2,wO3,wO4,wO5,wO6,wO7,wO8,wO9,wO10,wO11,wO12,wO13,wO14,wO15,wO16,wO17,wO18,wO19,wO20,wO21,wO22,wO23,wO24,wO25,wO26,wO27,wO28,wO29,wO30,wO31,wO32,wO33,wO34,wO35,wO36,wO37,wO38,wO39,wO40,wO41,wO42,wO43,wO44,wO45,wO46,wO47,wO48,wO49,wO50,wO51,wO52,wO53,wO54,wO55,wO56,wO57,wO58,wO59,wO60,wO61,wO62,wO63,wO64,wO65,wO66,wO67,wO68,wO69,wO70,wO71,wO72,wO73,wO74,wO75,wO76,wO77,wO78,wO79,wO80,wO81,wO82,wO83,wO84,wO85,wO86,wO87,wO88,wO89,wO90,wO91,wO92,wO93,wO94,wO95,wO96,wO97,wO98,wO99,wO100,wO101,wO102,wO103,wO104,wO105,wO106,wO107,wO108,wO109,wO110,wO111,wO112,wO113,wO114,wO115,wO116,wO117,wO118,wO119,wO120,wO121,wO122,wO123,wO124,wO125,wO126,wO127]
abbrev GO := Segment 33554432 rN m2 rO
theorem tO128 : GO 128 0 := empty _ _ _ _ _
theorem tO127 : GO 127 1 := grow _ _ _ _ 127 0 (by decide +kernel) tO128
theorem tO126 : GO 126 2 := grow _ _ _ _ 126 1 (by decide +kernel) tO127
theorem tO125 : GO 125 3 := grow _ _ _ _ 125 2 (by decide +kernel) tO126
theorem tO124 : GO 124 4 := grow _ _ _ _ 124 3 (by decide +kernel) tO125
theorem tO123 : GO 123 5 := grow _ _ _ _ 123 4 (by decide +kernel) tO124
theorem tO122 : GO 122 6 := grow _ _ _ _ 122 5 (by decide +kernel) tO123
theorem tO121 : GO 121 7 := grow _ _ _ _ 121 6 (by decide +kernel) tO122
theorem tO120 : GO 120 8 := grow _ _ _ _ 120 7 (by decide +kernel) tO121
theorem tO119 : GO 119 9 := grow _ _ _ _ 119 8 (by decide +kernel) tO120
theorem tO118 : GO 118 10 := grow _ _ _ _ 118 9 (by decide +kernel) tO119
theorem tO117 : GO 117 11 := grow _ _ _ _ 117 10 (by decide +kernel) tO118
theorem tO116 : GO 116 12 := grow _ _ _ _ 116 11 (by decide +kernel) tO117
theorem tO115 : GO 115 13 := grow _ _ _ _ 115 12 (by decide +kernel) tO116
theorem tO114 : GO 114 14 := grow _ _ _ _ 114 13 (by decide +kernel) tO115
theorem tO113 : GO 113 15 := grow _ _ _ _ 113 14 (by decide +kernel) tO114
theorem tO112 : GO 112 16 := grow _ _ _ _ 112 15 (by decide +kernel) tO113
theorem tO111 : GO 111 17 := grow _ _ _ _ 111 16 (by decide +kernel) tO112
theorem tO110 : GO 110 18 := grow _ _ _ _ 110 17 (by decide +kernel) tO111
theorem tO109 : GO 109 19 := grow _ _ _ _ 109 18 (by decide +kernel) tO110
theorem tO108 : GO 108 20 := grow _ _ _ _ 108 19 (by decide +kernel) tO109
theorem tO107 : GO 107 21 := grow _ _ _ _ 107 20 (by decide +kernel) tO108
theorem tO106 : GO 106 22 := grow _ _ _ _ 106 21 (by decide +kernel) tO107
theorem tO105 : GO 105 23 := grow _ _ _ _ 105 22 (by decide +kernel) tO106
theorem tO104 : GO 104 24 := grow _ _ _ _ 104 23 (by decide +kernel) tO105
theorem tO103 : GO 103 25 := grow _ _ _ _ 103 24 (by decide +kernel) tO104
theorem tO102 : GO 102 26 := grow _ _ _ _ 102 25 (by decide +kernel) tO103
theorem tO101 : GO 101 27 := grow _ _ _ _ 101 26 (by decide +kernel) tO102
theorem tO100 : GO 100 28 := grow _ _ _ _ 100 27 (by decide +kernel) tO101
theorem tO99 : GO 99 29 := grow _ _ _ _ 99 28 (by decide +kernel) tO100
theorem tO98 : GO 98 30 := grow _ _ _ _ 98 29 (by decide +kernel) tO99
theorem tO97 : GO 97 31 := grow _ _ _ _ 97 30 (by decide +kernel) tO98
theorem tO96 : GO 96 32 := grow _ _ _ _ 96 31 (by decide +kernel) tO97
theorem tO95 : GO 95 33 := grow _ _ _ _ 95 32 (by decide +kernel) tO96
theorem tO94 : GO 94 34 := grow _ _ _ _ 94 33 (by decide +kernel) tO95
theorem tO93 : GO 93 35 := grow _ _ _ _ 93 34 (by decide +kernel) tO94
theorem tO92 : GO 92 36 := grow _ _ _ _ 92 35 (by decide +kernel) tO93
theorem tO91 : GO 91 37 := grow _ _ _ _ 91 36 (by decide +kernel) tO92
theorem tO90 : GO 90 38 := grow _ _ _ _ 90 37 (by decide +kernel) tO91
theorem tO89 : GO 89 39 := grow _ _ _ _ 89 38 (by decide +kernel) tO90
theorem tO88 : GO 88 40 := grow _ _ _ _ 88 39 (by decide +kernel) tO89
theorem tO87 : GO 87 41 := grow _ _ _ _ 87 40 (by decide +kernel) tO88
theorem tO86 : GO 86 42 := grow _ _ _ _ 86 41 (by decide +kernel) tO87
theorem tO85 : GO 85 43 := grow _ _ _ _ 85 42 (by decide +kernel) tO86
theorem tO84 : GO 84 44 := grow _ _ _ _ 84 43 (by decide +kernel) tO85
theorem tO83 : GO 83 45 := grow _ _ _ _ 83 44 (by decide +kernel) tO84
theorem tO82 : GO 82 46 := grow _ _ _ _ 82 45 (by decide +kernel) tO83
theorem tO81 : GO 81 47 := grow _ _ _ _ 81 46 (by decide +kernel) tO82
theorem tO80 : GO 80 48 := grow _ _ _ _ 80 47 (by decide +kernel) tO81
theorem tO79 : GO 79 49 := grow _ _ _ _ 79 48 (by decide +kernel) tO80
theorem tO78 : GO 78 50 := grow _ _ _ _ 78 49 (by decide +kernel) tO79
theorem tO77 : GO 77 51 := grow _ _ _ _ 77 50 (by decide +kernel) tO78
theorem tO76 : GO 76 52 := grow _ _ _ _ 76 51 (by decide +kernel) tO77
theorem tO75 : GO 75 53 := grow _ _ _ _ 75 52 (by decide +kernel) tO76
theorem tO74 : GO 74 54 := grow _ _ _ _ 74 53 (by decide +kernel) tO75
theorem tO73 : GO 73 55 := grow _ _ _ _ 73 54 (by decide +kernel) tO74
theorem tO72 : GO 72 56 := grow _ _ _ _ 72 55 (by decide +kernel) tO73
theorem tO71 : GO 71 57 := grow _ _ _ _ 71 56 (by decide +kernel) tO72
theorem tO70 : GO 70 58 := grow _ _ _ _ 70 57 (by decide +kernel) tO71
theorem tO69 : GO 69 59 := grow _ _ _ _ 69 58 (by decide +kernel) tO70
theorem tO68 : GO 68 60 := grow _ _ _ _ 68 59 (by decide +kernel) tO69
theorem tO67 : GO 67 61 := grow _ _ _ _ 67 60 (by decide +kernel) tO68
theorem tO66 : GO 66 62 := grow _ _ _ _ 66 61 (by decide +kernel) tO67
theorem tO65 : GO 65 63 := grow _ _ _ _ 65 62 (by decide +kernel) tO66
theorem tO64 : GO 64 64 := grow _ _ _ _ 64 63 (by decide +kernel) tO65
theorem tO63 : GO 63 65 := grow _ _ _ _ 63 64 (by decide +kernel) tO64
theorem tO62 : GO 62 66 := grow _ _ _ _ 62 65 (by decide +kernel) tO63
theorem tO61 : GO 61 67 := grow _ _ _ _ 61 66 (by decide +kernel) tO62
theorem tO60 : GO 60 68 := grow _ _ _ _ 60 67 (by decide +kernel) tO61
theorem tO59 : GO 59 69 := grow _ _ _ _ 59 68 (by decide +kernel) tO60
theorem tO58 : GO 58 70 := grow _ _ _ _ 58 69 (by decide +kernel) tO59
theorem tO57 : GO 57 71 := grow _ _ _ _ 57 70 (by decide +kernel) tO58
theorem tO56 : GO 56 72 := grow _ _ _ _ 56 71 (by decide +kernel) tO57
theorem tO55 : GO 55 73 := grow _ _ _ _ 55 72 (by decide +kernel) tO56
theorem tO54 : GO 54 74 := grow _ _ _ _ 54 73 (by decide +kernel) tO55
theorem tO53 : GO 53 75 := grow _ _ _ _ 53 74 (by decide +kernel) tO54
theorem tO52 : GO 52 76 := grow _ _ _ _ 52 75 (by decide +kernel) tO53
theorem tO51 : GO 51 77 := grow _ _ _ _ 51 76 (by decide +kernel) tO52
theorem tO50 : GO 50 78 := grow _ _ _ _ 50 77 (by decide +kernel) tO51
theorem tO49 : GO 49 79 := grow _ _ _ _ 49 78 (by decide +kernel) tO50
theorem tO48 : GO 48 80 := grow _ _ _ _ 48 79 (by decide +kernel) tO49
theorem tO47 : GO 47 81 := grow _ _ _ _ 47 80 (by decide +kernel) tO48
theorem tO46 : GO 46 82 := grow _ _ _ _ 46 81 (by decide +kernel) tO47
theorem tO45 : GO 45 83 := grow _ _ _ _ 45 82 (by decide +kernel) tO46
theorem tO44 : GO 44 84 := grow _ _ _ _ 44 83 (by decide +kernel) tO45
theorem tO43 : GO 43 85 := grow _ _ _ _ 43 84 (by decide +kernel) tO44
theorem tO42 : GO 42 86 := grow _ _ _ _ 42 85 (by decide +kernel) tO43
theorem tO41 : GO 41 87 := grow _ _ _ _ 41 86 (by decide +kernel) tO42
theorem tO40 : GO 40 88 := grow _ _ _ _ 40 87 (by decide +kernel) tO41
theorem tO39 : GO 39 89 := grow _ _ _ _ 39 88 (by decide +kernel) tO40
theorem tO38 : GO 38 90 := grow _ _ _ _ 38 89 (by decide +kernel) tO39
theorem tO37 : GO 37 91 := grow _ _ _ _ 37 90 (by decide +kernel) tO38
theorem tO36 : GO 36 92 := grow _ _ _ _ 36 91 (by decide +kernel) tO37
theorem tO35 : GO 35 93 := grow _ _ _ _ 35 92 (by decide +kernel) tO36
theorem tO34 : GO 34 94 := grow _ _ _ _ 34 93 (by decide +kernel) tO35
theorem tO33 : GO 33 95 := grow _ _ _ _ 33 94 (by decide +kernel) tO34
theorem tO32 : GO 32 96 := grow _ _ _ _ 32 95 (by decide +kernel) tO33
theorem tO31 : GO 31 97 := grow _ _ _ _ 31 96 (by decide +kernel) tO32
theorem tO30 : GO 30 98 := grow _ _ _ _ 30 97 (by decide +kernel) tO31
theorem tO29 : GO 29 99 := grow _ _ _ _ 29 98 (by decide +kernel) tO30
theorem tO28 : GO 28 100 := grow _ _ _ _ 28 99 (by decide +kernel) tO29
theorem tO27 : GO 27 101 := grow _ _ _ _ 27 100 (by decide +kernel) tO28
theorem tO26 : GO 26 102 := grow _ _ _ _ 26 101 (by decide +kernel) tO27
theorem tO25 : GO 25 103 := grow _ _ _ _ 25 102 (by decide +kernel) tO26
theorem tO24 : GO 24 104 := grow _ _ _ _ 24 103 (by decide +kernel) tO25
theorem tO23 : GO 23 105 := grow _ _ _ _ 23 104 (by decide +kernel) tO24
theorem tO22 : GO 22 106 := grow _ _ _ _ 22 105 (by decide +kernel) tO23
theorem tO21 : GO 21 107 := grow _ _ _ _ 21 106 (by decide +kernel) tO22
theorem tO20 : GO 20 108 := grow _ _ _ _ 20 107 (by decide +kernel) tO21
theorem tO19 : GO 19 109 := grow _ _ _ _ 19 108 (by decide +kernel) tO20
theorem tO18 : GO 18 110 := grow _ _ _ _ 18 109 (by decide +kernel) tO19
theorem tO17 : GO 17 111 := grow _ _ _ _ 17 110 (by decide +kernel) tO18
theorem tO16 : GO 16 112 := grow _ _ _ _ 16 111 (by decide +kernel) tO17
theorem tO15 : GO 15 113 := grow _ _ _ _ 15 112 (by decide +kernel) tO16
theorem tO14 : GO 14 114 := grow _ _ _ _ 14 113 (by decide +kernel) tO15
theorem tO13 : GO 13 115 := grow _ _ _ _ 13 114 (by decide +kernel) tO14
theorem tO12 : GO 12 116 := grow _ _ _ _ 12 115 (by decide +kernel) tO13
theorem tO11 : GO 11 117 := grow _ _ _ _ 11 116 (by decide +kernel) tO12
theorem tO10 : GO 10 118 := grow _ _ _ _ 10 117 (by decide +kernel) tO11
theorem tO9 : GO 9 119 := grow _ _ _ _ 9 118 (by decide +kernel) tO10
theorem tO8 : GO 8 120 := grow _ _ _ _ 8 119 (by decide +kernel) tO9
theorem tO7 : GO 7 121 := grow _ _ _ _ 7 120 (by decide +kernel) tO8
theorem tO6 : GO 6 122 := grow _ _ _ _ 6 121 (by decide +kernel) tO7
theorem tO5 : GO 5 123 := grow _ _ _ _ 5 122 (by decide +kernel) tO6
theorem tO4 : GO 4 124 := grow _ _ _ _ 4 123 (by decide +kernel) tO5
theorem tO3 : GO 3 125 := grow _ _ _ _ 3 124 (by decide +kernel) tO4
theorem tO2 : GO 2 126 := grow _ _ _ _ 2 125 (by decide +kernel) tO3
theorem tO1 : GO 1 127 := grow _ _ _ _ 1 126 (by decide +kernel) tO2
theorem tO0 : GO 0 128 := grow _ _ _ _ 0 127 (by decide +kernel) tO1
theorem hO : Holds 33554432 128 [m2,m3,m4,m0,m13,m11,m5,m7,m6,m10,m14,m9,m12,m8] rO := stage _ _ (by decide) _ _ _ _ hN tO0
#print axioms hO
def fP0 (a b : Nat) := a ||| (a <<< 1) ||| (a <<< 2) ||| (a <<< 4) ||| (a <<< 8) ||| (a <<< 16) ||| (a <<< 32) ||| (a <<< 64) ||| (a <<< 128) ||| (a <<< 256) ||| (a <<< 512) ||| (a <<< 1024) ||| (a <<< 2048) ||| (a <<< 4096) ||| (a <<< 8192) ||| (a <<< 16384) ||| (a <<< 32768) ||| (a <<< 65536) ||| (a <<< 131072) ||| (a <<< 262144) ||| (a <<< 524288) ||| (a <<< 1048576) ||| (a <<< 2097152) ||| (a <<< 4194304) ||| (a <<< 8388608) ||| (a <<< 16777216) ||| (b >>> 33554431) ||| (b >>> 33554430) ||| (b >>> 33554428) ||| (b >>> 33554424) ||| (b >>> 33554416) ||| (b >>> 33554400) ||| (b >>> 33554368) ||| (b >>> 33554304) ||| (b >>> 33554176) ||| (b >>> 33553920) ||| (b >>> 33553408) ||| (b >>> 33552384) ||| (b >>> 33550336) ||| (b >>> 33546240) ||| (b >>> 33538048) ||| (b >>> 33521664) ||| (b >>> 33488896) ||| (b >>> 33423360) ||| (b >>> 33292288) ||| (b >>> 33030144) ||| (b >>> 32505856) ||| (b >>> 31457280) ||| (b >>> 29360128) ||| (b >>> 25165824) ||| (b >>> 16777216)
def wP0 : Nat := (show Entry (keep (fP0 wO0 0)) from by
  dsimp only [fP0,wO0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP1 : Nat := (show Entry (keep (fP0 wO1 wO0 ||| wO0)) from by
  dsimp only [fP0,wO1,wO0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP2 : Nat := (show Entry (keep (fP0 wO2 wO1 ||| wO1 ||| wO0)) from by
  dsimp only [fP0,wO2,wO1,wO0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP3 : Nat := (show Entry (keep (fP0 wO3 wO2 ||| wO2 ||| wO1)) from by
  dsimp only [fP0,wO3,wO2,wO1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP4 : Nat := (show Entry (keep (fP0 wO4 wO3 ||| wO3 ||| wO2 ||| wO0)) from by
  dsimp only [fP0,wO4,wO3,wO2,wO0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP5 : Nat := (show Entry (keep (fP0 wO5 wO4 ||| wO4 ||| wO3 ||| wO1)) from by
  dsimp only [fP0,wO5,wO4,wO3,wO1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP6 : Nat := (show Entry (keep (fP0 wO6 wO5 ||| wO5 ||| wO4 ||| wO2)) from by
  dsimp only [fP0,wO6,wO5,wO4,wO2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP7 : Nat := (show Entry (keep (fP0 wO7 wO6 ||| wO6 ||| wO5 ||| wO3)) from by
  dsimp only [fP0,wO7,wO6,wO5,wO3,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP8 : Nat := (show Entry (keep (fP0 wO8 wO7 ||| wO7 ||| wO6 ||| wO4 ||| wO0)) from by
  dsimp only [fP0,wO8,wO7,wO6,wO4,wO0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP9 : Nat := (show Entry (keep (fP0 wO9 wO8 ||| wO8 ||| wO7 ||| wO5 ||| wO1)) from by
  dsimp only [fP0,wO9,wO8,wO7,wO5,wO1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP10 : Nat := (show Entry (keep (fP0 wO10 wO9 ||| wO9 ||| wO8 ||| wO6 ||| wO2)) from by
  dsimp only [fP0,wO10,wO9,wO8,wO6,wO2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP11 : Nat := (show Entry (keep (fP0 wO11 wO10 ||| wO10 ||| wO9 ||| wO7 ||| wO3)) from by
  dsimp only [fP0,wO11,wO10,wO9,wO7,wO3,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP12 : Nat := (show Entry (keep (fP0 wO12 wO11 ||| wO11 ||| wO10 ||| wO8 ||| wO4)) from by
  dsimp only [fP0,wO12,wO11,wO10,wO8,wO4,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP13 : Nat := (show Entry (keep (fP0 wO13 wO12 ||| wO12 ||| wO11 ||| wO9 ||| wO5)) from by
  dsimp only [fP0,wO13,wO12,wO11,wO9,wO5,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP14 : Nat := (show Entry (keep (fP0 wO14 wO13 ||| wO13 ||| wO12 ||| wO10 ||| wO6)) from by
  dsimp only [fP0,wO14,wO13,wO12,wO10,wO6,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP15 : Nat := (show Entry (keep (fP0 wO15 wO14 ||| wO14 ||| wO13 ||| wO11 ||| wO7)) from by
  dsimp only [fP0,wO15,wO14,wO13,wO11,wO7,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP16 : Nat := (show Entry (keep (fP0 wO16 wO15 ||| wO15 ||| wO14 ||| wO12 ||| wO8 ||| wO0)) from by
  dsimp only [fP0,wO16,wO15,wO14,wO12,wO8,wO0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP17 : Nat := (show Entry (keep (fP0 wO17 wO16 ||| wO16 ||| wO15 ||| wO13 ||| wO9 ||| wO1)) from by
  dsimp only [fP0,wO17,wO16,wO15,wO13,wO9,wO1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP18 : Nat := (show Entry (keep (fP0 wO18 wO17 ||| wO17 ||| wO16 ||| wO14 ||| wO10 ||| wO2)) from by
  dsimp only [fP0,wO18,wO17,wO16,wO14,wO10,wO2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP19 : Nat := (show Entry (keep (fP0 wO19 wO18 ||| wO18 ||| wO17 ||| wO15 ||| wO11 ||| wO3)) from by
  dsimp only [fP0,wO19,wO18,wO17,wO15,wO11,wO3,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP20 : Nat := (show Entry (keep (fP0 wO20 wO19 ||| wO19 ||| wO18 ||| wO16 ||| wO12 ||| wO4)) from by
  dsimp only [fP0,wO20,wO19,wO18,wO16,wO12,wO4,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP21 : Nat := (show Entry (keep (fP0 wO21 wO20 ||| wO20 ||| wO19 ||| wO17 ||| wO13 ||| wO5)) from by
  dsimp only [fP0,wO21,wO20,wO19,wO17,wO13,wO5,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP22 : Nat := (show Entry (keep (fP0 wO22 wO21 ||| wO21 ||| wO20 ||| wO18 ||| wO14 ||| wO6)) from by
  dsimp only [fP0,wO22,wO21,wO20,wO18,wO14,wO6,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP23 : Nat := (show Entry (keep (fP0 wO23 wO22 ||| wO22 ||| wO21 ||| wO19 ||| wO15 ||| wO7)) from by
  dsimp only [fP0,wO23,wO22,wO21,wO19,wO15,wO7,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP24 : Nat := (show Entry (keep (fP0 wO24 wO23 ||| wO23 ||| wO22 ||| wO20 ||| wO16 ||| wO8)) from by
  dsimp only [fP0,wO24,wO23,wO22,wO20,wO16,wO8,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP25 : Nat := (show Entry (keep (fP0 wO25 wO24 ||| wO24 ||| wO23 ||| wO21 ||| wO17 ||| wO9)) from by
  dsimp only [fP0,wO25,wO24,wO23,wO21,wO17,wO9,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP26 : Nat := (show Entry (keep (fP0 wO26 wO25 ||| wO25 ||| wO24 ||| wO22 ||| wO18 ||| wO10)) from by
  dsimp only [fP0,wO26,wO25,wO24,wO22,wO18,wO10,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP27 : Nat := (show Entry (keep (fP0 wO27 wO26 ||| wO26 ||| wO25 ||| wO23 ||| wO19 ||| wO11)) from by
  dsimp only [fP0,wO27,wO26,wO25,wO23,wO19,wO11,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP28 : Nat := (show Entry (keep (fP0 wO28 wO27 ||| wO27 ||| wO26 ||| wO24 ||| wO20 ||| wO12)) from by
  dsimp only [fP0,wO28,wO27,wO26,wO24,wO20,wO12,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP29 : Nat := (show Entry (keep (fP0 wO29 wO28 ||| wO28 ||| wO27 ||| wO25 ||| wO21 ||| wO13)) from by
  dsimp only [fP0,wO29,wO28,wO27,wO25,wO21,wO13,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP30 : Nat := (show Entry (keep (fP0 wO30 wO29 ||| wO29 ||| wO28 ||| wO26 ||| wO22 ||| wO14)) from by
  dsimp only [fP0,wO30,wO29,wO28,wO26,wO22,wO14,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP31 : Nat := (show Entry (keep (fP0 wO31 wO30 ||| wO30 ||| wO29 ||| wO27 ||| wO23 ||| wO15)) from by
  dsimp only [fP0,wO31,wO30,wO29,wO27,wO23,wO15,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP32 : Nat := (show Entry (keep (fP0 wO32 wO31 ||| wO31 ||| wO30 ||| wO28 ||| wO24 ||| wO16 ||| wO0)) from by
  dsimp only [fP0,wO32,wO31,wO30,wO28,wO24,wO16,wO0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP33 : Nat := (show Entry (keep (fP0 wO33 wO32 ||| wO32 ||| wO31 ||| wO29 ||| wO25 ||| wO17 ||| wO1)) from by
  dsimp only [fP0,wO33,wO32,wO31,wO29,wO25,wO17,wO1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP34 : Nat := (show Entry (keep (fP0 wO34 wO33 ||| wO33 ||| wO32 ||| wO30 ||| wO26 ||| wO18 ||| wO2)) from by
  dsimp only [fP0,wO34,wO33,wO32,wO30,wO26,wO18,wO2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP35 : Nat := (show Entry (keep (fP0 wO35 wO34 ||| wO34 ||| wO33 ||| wO31 ||| wO27 ||| wO19 ||| wO3)) from by
  dsimp only [fP0,wO35,wO34,wO33,wO31,wO27,wO19,wO3,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP36 : Nat := (show Entry (keep (fP0 wO36 wO35 ||| wO35 ||| wO34 ||| wO32 ||| wO28 ||| wO20 ||| wO4)) from by
  dsimp only [fP0,wO36,wO35,wO34,wO32,wO28,wO20,wO4,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP37 : Nat := (show Entry (keep (fP0 wO37 wO36 ||| wO36 ||| wO35 ||| wO33 ||| wO29 ||| wO21 ||| wO5)) from by
  dsimp only [fP0,wO37,wO36,wO35,wO33,wO29,wO21,wO5,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP38 : Nat := (show Entry (keep (fP0 wO38 wO37 ||| wO37 ||| wO36 ||| wO34 ||| wO30 ||| wO22 ||| wO6)) from by
  dsimp only [fP0,wO38,wO37,wO36,wO34,wO30,wO22,wO6,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP39 : Nat := (show Entry (keep (fP0 wO39 wO38 ||| wO38 ||| wO37 ||| wO35 ||| wO31 ||| wO23 ||| wO7)) from by
  dsimp only [fP0,wO39,wO38,wO37,wO35,wO31,wO23,wO7,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP40 : Nat := (show Entry (keep (fP0 wO40 wO39 ||| wO39 ||| wO38 ||| wO36 ||| wO32 ||| wO24 ||| wO8)) from by
  dsimp only [fP0,wO40,wO39,wO38,wO36,wO32,wO24,wO8,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP41 : Nat := (show Entry (keep (fP0 wO41 wO40 ||| wO40 ||| wO39 ||| wO37 ||| wO33 ||| wO25 ||| wO9)) from by
  dsimp only [fP0,wO41,wO40,wO39,wO37,wO33,wO25,wO9,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP42 : Nat := (show Entry (keep (fP0 wO42 wO41 ||| wO41 ||| wO40 ||| wO38 ||| wO34 ||| wO26 ||| wO10)) from by
  dsimp only [fP0,wO42,wO41,wO40,wO38,wO34,wO26,wO10,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP43 : Nat := (show Entry (keep (fP0 wO43 wO42 ||| wO42 ||| wO41 ||| wO39 ||| wO35 ||| wO27 ||| wO11)) from by
  dsimp only [fP0,wO43,wO42,wO41,wO39,wO35,wO27,wO11,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP44 : Nat := (show Entry (keep (fP0 wO44 wO43 ||| wO43 ||| wO42 ||| wO40 ||| wO36 ||| wO28 ||| wO12)) from by
  dsimp only [fP0,wO44,wO43,wO42,wO40,wO36,wO28,wO12,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP45 : Nat := (show Entry (keep (fP0 wO45 wO44 ||| wO44 ||| wO43 ||| wO41 ||| wO37 ||| wO29 ||| wO13)) from by
  dsimp only [fP0,wO45,wO44,wO43,wO41,wO37,wO29,wO13,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP46 : Nat := (show Entry (keep (fP0 wO46 wO45 ||| wO45 ||| wO44 ||| wO42 ||| wO38 ||| wO30 ||| wO14)) from by
  dsimp only [fP0,wO46,wO45,wO44,wO42,wO38,wO30,wO14,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP47 : Nat := (show Entry (keep (fP0 wO47 wO46 ||| wO46 ||| wO45 ||| wO43 ||| wO39 ||| wO31 ||| wO15)) from by
  dsimp only [fP0,wO47,wO46,wO45,wO43,wO39,wO31,wO15,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP48 : Nat := (show Entry (keep (fP0 wO48 wO47 ||| wO47 ||| wO46 ||| wO44 ||| wO40 ||| wO32 ||| wO16)) from by
  dsimp only [fP0,wO48,wO47,wO46,wO44,wO40,wO32,wO16,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP49 : Nat := (show Entry (keep (fP0 wO49 wO48 ||| wO48 ||| wO47 ||| wO45 ||| wO41 ||| wO33 ||| wO17)) from by
  dsimp only [fP0,wO49,wO48,wO47,wO45,wO41,wO33,wO17,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP50 : Nat := (show Entry (keep (fP0 wO50 wO49 ||| wO49 ||| wO48 ||| wO46 ||| wO42 ||| wO34 ||| wO18)) from by
  dsimp only [fP0,wO50,wO49,wO48,wO46,wO42,wO34,wO18,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP51 : Nat := (show Entry (keep (fP0 wO51 wO50 ||| wO50 ||| wO49 ||| wO47 ||| wO43 ||| wO35 ||| wO19)) from by
  dsimp only [fP0,wO51,wO50,wO49,wO47,wO43,wO35,wO19,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP52 : Nat := (show Entry (keep (fP0 wO52 wO51 ||| wO51 ||| wO50 ||| wO48 ||| wO44 ||| wO36 ||| wO20)) from by
  dsimp only [fP0,wO52,wO51,wO50,wO48,wO44,wO36,wO20,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP53 : Nat := (show Entry (keep (fP0 wO53 wO52 ||| wO52 ||| wO51 ||| wO49 ||| wO45 ||| wO37 ||| wO21)) from by
  dsimp only [fP0,wO53,wO52,wO51,wO49,wO45,wO37,wO21,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP54 : Nat := (show Entry (keep (fP0 wO54 wO53 ||| wO53 ||| wO52 ||| wO50 ||| wO46 ||| wO38 ||| wO22)) from by
  dsimp only [fP0,wO54,wO53,wO52,wO50,wO46,wO38,wO22,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP55 : Nat := (show Entry (keep (fP0 wO55 wO54 ||| wO54 ||| wO53 ||| wO51 ||| wO47 ||| wO39 ||| wO23)) from by
  dsimp only [fP0,wO55,wO54,wO53,wO51,wO47,wO39,wO23,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP56 : Nat := (show Entry (keep (fP0 wO56 wO55 ||| wO55 ||| wO54 ||| wO52 ||| wO48 ||| wO40 ||| wO24)) from by
  dsimp only [fP0,wO56,wO55,wO54,wO52,wO48,wO40,wO24,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP57 : Nat := (show Entry (keep (fP0 wO57 wO56 ||| wO56 ||| wO55 ||| wO53 ||| wO49 ||| wO41 ||| wO25)) from by
  dsimp only [fP0,wO57,wO56,wO55,wO53,wO49,wO41,wO25,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP58 : Nat := (show Entry (keep (fP0 wO58 wO57 ||| wO57 ||| wO56 ||| wO54 ||| wO50 ||| wO42 ||| wO26)) from by
  dsimp only [fP0,wO58,wO57,wO56,wO54,wO50,wO42,wO26,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP59 : Nat := (show Entry (keep (fP0 wO59 wO58 ||| wO58 ||| wO57 ||| wO55 ||| wO51 ||| wO43 ||| wO27)) from by
  dsimp only [fP0,wO59,wO58,wO57,wO55,wO51,wO43,wO27,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP60 : Nat := (show Entry (keep (fP0 wO60 wO59 ||| wO59 ||| wO58 ||| wO56 ||| wO52 ||| wO44 ||| wO28)) from by
  dsimp only [fP0,wO60,wO59,wO58,wO56,wO52,wO44,wO28,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP61 : Nat := (show Entry (keep (fP0 wO61 wO60 ||| wO60 ||| wO59 ||| wO57 ||| wO53 ||| wO45 ||| wO29)) from by
  dsimp only [fP0,wO61,wO60,wO59,wO57,wO53,wO45,wO29,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP62 : Nat := (show Entry (keep (fP0 wO62 wO61 ||| wO61 ||| wO60 ||| wO58 ||| wO54 ||| wO46 ||| wO30)) from by
  dsimp only [fP0,wO62,wO61,wO60,wO58,wO54,wO46,wO30,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP63 : Nat := (show Entry (keep (fP0 wO63 wO62 ||| wO62 ||| wO61 ||| wO59 ||| wO55 ||| wO47 ||| wO31)) from by
  dsimp only [fP0,wO63,wO62,wO61,wO59,wO55,wO47,wO31,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP64 : Nat := (show Entry (keep (fP0 wO64 wO63 ||| wO63 ||| wO62 ||| wO60 ||| wO56 ||| wO48 ||| wO32 ||| wO0)) from by
  dsimp only [fP0,wO64,wO63,wO62,wO60,wO56,wO48,wO32,wO0,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP65 : Nat := (show Entry (keep (fP0 wO65 wO64 ||| wO64 ||| wO63 ||| wO61 ||| wO57 ||| wO49 ||| wO33 ||| wO1)) from by
  dsimp only [fP0,wO65,wO64,wO63,wO61,wO57,wO49,wO33,wO1,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP66 : Nat := (show Entry (keep (fP0 wO66 wO65 ||| wO65 ||| wO64 ||| wO62 ||| wO58 ||| wO50 ||| wO34 ||| wO2)) from by
  dsimp only [fP0,wO66,wO65,wO64,wO62,wO58,wO50,wO34,wO2,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP67 : Nat := (show Entry (keep (fP0 wO67 wO66 ||| wO66 ||| wO65 ||| wO63 ||| wO59 ||| wO51 ||| wO35 ||| wO3)) from by
  dsimp only [fP0,wO67,wO66,wO65,wO63,wO59,wO51,wO35,wO3,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP68 : Nat := (show Entry (keep (fP0 wO68 wO67 ||| wO67 ||| wO66 ||| wO64 ||| wO60 ||| wO52 ||| wO36 ||| wO4)) from by
  dsimp only [fP0,wO68,wO67,wO66,wO64,wO60,wO52,wO36,wO4,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP69 : Nat := (show Entry (keep (fP0 wO69 wO68 ||| wO68 ||| wO67 ||| wO65 ||| wO61 ||| wO53 ||| wO37 ||| wO5)) from by
  dsimp only [fP0,wO69,wO68,wO67,wO65,wO61,wO53,wO37,wO5,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP70 : Nat := (show Entry (keep (fP0 wO70 wO69 ||| wO69 ||| wO68 ||| wO66 ||| wO62 ||| wO54 ||| wO38 ||| wO6)) from by
  dsimp only [fP0,wO70,wO69,wO68,wO66,wO62,wO54,wO38,wO6,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP71 : Nat := (show Entry (keep (fP0 wO71 wO70 ||| wO70 ||| wO69 ||| wO67 ||| wO63 ||| wO55 ||| wO39 ||| wO7)) from by
  dsimp only [fP0,wO71,wO70,wO69,wO67,wO63,wO55,wO39,wO7,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP72 : Nat := (show Entry (keep (fP0 wO72 wO71 ||| wO71 ||| wO70 ||| wO68 ||| wO64 ||| wO56 ||| wO40 ||| wO8)) from by
  dsimp only [fP0,wO72,wO71,wO70,wO68,wO64,wO56,wO40,wO8,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP73 : Nat := (show Entry (keep (fP0 wO73 wO72 ||| wO72 ||| wO71 ||| wO69 ||| wO65 ||| wO57 ||| wO41 ||| wO9)) from by
  dsimp only [fP0,wO73,wO72,wO71,wO69,wO65,wO57,wO41,wO9,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP74 : Nat := (show Entry (keep (fP0 wO74 wO73 ||| wO73 ||| wO72 ||| wO70 ||| wO66 ||| wO58 ||| wO42 ||| wO10)) from by
  dsimp only [fP0,wO74,wO73,wO72,wO70,wO66,wO58,wO42,wO10,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP75 : Nat := (show Entry (keep (fP0 wO75 wO74 ||| wO74 ||| wO73 ||| wO71 ||| wO67 ||| wO59 ||| wO43 ||| wO11)) from by
  dsimp only [fP0,wO75,wO74,wO73,wO71,wO67,wO59,wO43,wO11,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP76 : Nat := (show Entry (keep (fP0 wO76 wO75 ||| wO75 ||| wO74 ||| wO72 ||| wO68 ||| wO60 ||| wO44 ||| wO12)) from by
  dsimp only [fP0,wO76,wO75,wO74,wO72,wO68,wO60,wO44,wO12,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP77 : Nat := (show Entry (keep (fP0 wO77 wO76 ||| wO76 ||| wO75 ||| wO73 ||| wO69 ||| wO61 ||| wO45 ||| wO13)) from by
  dsimp only [fP0,wO77,wO76,wO75,wO73,wO69,wO61,wO45,wO13,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP78 : Nat := (show Entry (keep (fP0 wO78 wO77 ||| wO77 ||| wO76 ||| wO74 ||| wO70 ||| wO62 ||| wO46 ||| wO14)) from by
  dsimp only [fP0,wO78,wO77,wO76,wO74,wO70,wO62,wO46,wO14,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP79 : Nat := (show Entry (keep (fP0 wO79 wO78 ||| wO78 ||| wO77 ||| wO75 ||| wO71 ||| wO63 ||| wO47 ||| wO15)) from by
  dsimp only [fP0,wO79,wO78,wO77,wO75,wO71,wO63,wO47,wO15,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP80 : Nat := (show Entry (keep (fP0 wO80 wO79 ||| wO79 ||| wO78 ||| wO76 ||| wO72 ||| wO64 ||| wO48 ||| wO16)) from by
  dsimp only [fP0,wO80,wO79,wO78,wO76,wO72,wO64,wO48,wO16,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP81 : Nat := (show Entry (keep (fP0 wO81 wO80 ||| wO80 ||| wO79 ||| wO77 ||| wO73 ||| wO65 ||| wO49 ||| wO17)) from by
  dsimp only [fP0,wO81,wO80,wO79,wO77,wO73,wO65,wO49,wO17,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP82 : Nat := (show Entry (keep (fP0 wO82 wO81 ||| wO81 ||| wO80 ||| wO78 ||| wO74 ||| wO66 ||| wO50 ||| wO18)) from by
  dsimp only [fP0,wO82,wO81,wO80,wO78,wO74,wO66,wO50,wO18,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP83 : Nat := (show Entry (keep (fP0 wO83 wO82 ||| wO82 ||| wO81 ||| wO79 ||| wO75 ||| wO67 ||| wO51 ||| wO19)) from by
  dsimp only [fP0,wO83,wO82,wO81,wO79,wO75,wO67,wO51,wO19,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP84 : Nat := (show Entry (keep (fP0 wO84 wO83 ||| wO83 ||| wO82 ||| wO80 ||| wO76 ||| wO68 ||| wO52 ||| wO20)) from by
  dsimp only [fP0,wO84,wO83,wO82,wO80,wO76,wO68,wO52,wO20,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP85 : Nat := (show Entry (keep (fP0 wO85 wO84 ||| wO84 ||| wO83 ||| wO81 ||| wO77 ||| wO69 ||| wO53 ||| wO21)) from by
  dsimp only [fP0,wO85,wO84,wO83,wO81,wO77,wO69,wO53,wO21,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP86 : Nat := (show Entry (keep (fP0 wO86 wO85 ||| wO85 ||| wO84 ||| wO82 ||| wO78 ||| wO70 ||| wO54 ||| wO22)) from by
  dsimp only [fP0,wO86,wO85,wO84,wO82,wO78,wO70,wO54,wO22,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP87 : Nat := (show Entry (keep (fP0 wO87 wO86 ||| wO86 ||| wO85 ||| wO83 ||| wO79 ||| wO71 ||| wO55 ||| wO23)) from by
  dsimp only [fP0,wO87,wO86,wO85,wO83,wO79,wO71,wO55,wO23,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP88 : Nat := (show Entry (keep (fP0 wO88 wO87 ||| wO87 ||| wO86 ||| wO84 ||| wO80 ||| wO72 ||| wO56 ||| wO24)) from by
  dsimp only [fP0,wO88,wO87,wO86,wO84,wO80,wO72,wO56,wO24,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP89 : Nat := (show Entry (keep (fP0 wO89 wO88 ||| wO88 ||| wO87 ||| wO85 ||| wO81 ||| wO73 ||| wO57 ||| wO25)) from by
  dsimp only [fP0,wO89,wO88,wO87,wO85,wO81,wO73,wO57,wO25,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP90 : Nat := (show Entry (keep (fP0 wO90 wO89 ||| wO89 ||| wO88 ||| wO86 ||| wO82 ||| wO74 ||| wO58 ||| wO26)) from by
  dsimp only [fP0,wO90,wO89,wO88,wO86,wO82,wO74,wO58,wO26,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP91 : Nat := (show Entry (keep (fP0 wO91 wO90 ||| wO90 ||| wO89 ||| wO87 ||| wO83 ||| wO75 ||| wO59 ||| wO27)) from by
  dsimp only [fP0,wO91,wO90,wO89,wO87,wO83,wO75,wO59,wO27,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP92 : Nat := (show Entry (keep (fP0 wO92 wO91 ||| wO91 ||| wO90 ||| wO88 ||| wO84 ||| wO76 ||| wO60 ||| wO28)) from by
  dsimp only [fP0,wO92,wO91,wO90,wO88,wO84,wO76,wO60,wO28,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP93 : Nat := (show Entry (keep (fP0 wO93 wO92 ||| wO92 ||| wO91 ||| wO89 ||| wO85 ||| wO77 ||| wO61 ||| wO29)) from by
  dsimp only [fP0,wO93,wO92,wO91,wO89,wO85,wO77,wO61,wO29,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP94 : Nat := (show Entry (keep (fP0 wO94 wO93 ||| wO93 ||| wO92 ||| wO90 ||| wO86 ||| wO78 ||| wO62 ||| wO30)) from by
  dsimp only [fP0,wO94,wO93,wO92,wO90,wO86,wO78,wO62,wO30,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP95 : Nat := (show Entry (keep (fP0 wO95 wO94 ||| wO94 ||| wO93 ||| wO91 ||| wO87 ||| wO79 ||| wO63 ||| wO31)) from by
  dsimp only [fP0,wO95,wO94,wO93,wO91,wO87,wO79,wO63,wO31,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP96 : Nat := (show Entry (keep (fP0 wO96 wO95 ||| wO95 ||| wO94 ||| wO92 ||| wO88 ||| wO80 ||| wO64 ||| wO32)) from by
  dsimp only [fP0,wO96,wO95,wO94,wO92,wO88,wO80,wO64,wO32,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP97 : Nat := (show Entry (keep (fP0 wO97 wO96 ||| wO96 ||| wO95 ||| wO93 ||| wO89 ||| wO81 ||| wO65 ||| wO33)) from by
  dsimp only [fP0,wO97,wO96,wO95,wO93,wO89,wO81,wO65,wO33,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP98 : Nat := (show Entry (keep (fP0 wO98 wO97 ||| wO97 ||| wO96 ||| wO94 ||| wO90 ||| wO82 ||| wO66 ||| wO34)) from by
  dsimp only [fP0,wO98,wO97,wO96,wO94,wO90,wO82,wO66,wO34,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP99 : Nat := (show Entry (keep (fP0 wO99 wO98 ||| wO98 ||| wO97 ||| wO95 ||| wO91 ||| wO83 ||| wO67 ||| wO35)) from by
  dsimp only [fP0,wO99,wO98,wO97,wO95,wO91,wO83,wO67,wO35,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP100 : Nat := (show Entry (keep (fP0 wO100 wO99 ||| wO99 ||| wO98 ||| wO96 ||| wO92 ||| wO84 ||| wO68 ||| wO36)) from by
  dsimp only [fP0,wO100,wO99,wO98,wO96,wO92,wO84,wO68,wO36,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP101 : Nat := (show Entry (keep (fP0 wO101 wO100 ||| wO100 ||| wO99 ||| wO97 ||| wO93 ||| wO85 ||| wO69 ||| wO37)) from by
  dsimp only [fP0,wO101,wO100,wO99,wO97,wO93,wO85,wO69,wO37,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP102 : Nat := (show Entry (keep (fP0 wO102 wO101 ||| wO101 ||| wO100 ||| wO98 ||| wO94 ||| wO86 ||| wO70 ||| wO38)) from by
  dsimp only [fP0,wO102,wO101,wO100,wO98,wO94,wO86,wO70,wO38,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP103 : Nat := (show Entry (keep (fP0 wO103 wO102 ||| wO102 ||| wO101 ||| wO99 ||| wO95 ||| wO87 ||| wO71 ||| wO39)) from by
  dsimp only [fP0,wO103,wO102,wO101,wO99,wO95,wO87,wO71,wO39,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP104 : Nat := (show Entry (keep (fP0 wO104 wO103 ||| wO103 ||| wO102 ||| wO100 ||| wO96 ||| wO88 ||| wO72 ||| wO40)) from by
  dsimp only [fP0,wO104,wO103,wO102,wO100,wO96,wO88,wO72,wO40,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP105 : Nat := (show Entry (keep (fP0 wO105 wO104 ||| wO104 ||| wO103 ||| wO101 ||| wO97 ||| wO89 ||| wO73 ||| wO41)) from by
  dsimp only [fP0,wO105,wO104,wO103,wO101,wO97,wO89,wO73,wO41,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP106 : Nat := (show Entry (keep (fP0 wO106 wO105 ||| wO105 ||| wO104 ||| wO102 ||| wO98 ||| wO90 ||| wO74 ||| wO42)) from by
  dsimp only [fP0,wO106,wO105,wO104,wO102,wO98,wO90,wO74,wO42,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP107 : Nat := (show Entry (keep (fP0 wO107 wO106 ||| wO106 ||| wO105 ||| wO103 ||| wO99 ||| wO91 ||| wO75 ||| wO43)) from by
  dsimp only [fP0,wO107,wO106,wO105,wO103,wO99,wO91,wO75,wO43,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP108 : Nat := (show Entry (keep (fP0 wO108 wO107 ||| wO107 ||| wO106 ||| wO104 ||| wO100 ||| wO92 ||| wO76 ||| wO44)) from by
  dsimp only [fP0,wO108,wO107,wO106,wO104,wO100,wO92,wO76,wO44,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP109 : Nat := (show Entry (keep (fP0 wO109 wO108 ||| wO108 ||| wO107 ||| wO105 ||| wO101 ||| wO93 ||| wO77 ||| wO45)) from by
  dsimp only [fP0,wO109,wO108,wO107,wO105,wO101,wO93,wO77,wO45,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP110 : Nat := (show Entry (keep (fP0 wO110 wO109 ||| wO109 ||| wO108 ||| wO106 ||| wO102 ||| wO94 ||| wO78 ||| wO46)) from by
  dsimp only [fP0,wO110,wO109,wO108,wO106,wO102,wO94,wO78,wO46,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP111 : Nat := (show Entry (keep (fP0 wO111 wO110 ||| wO110 ||| wO109 ||| wO107 ||| wO103 ||| wO95 ||| wO79 ||| wO47)) from by
  dsimp only [fP0,wO111,wO110,wO109,wO107,wO103,wO95,wO79,wO47,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP112 : Nat := (show Entry (keep (fP0 wO112 wO111 ||| wO111 ||| wO110 ||| wO108 ||| wO104 ||| wO96 ||| wO80 ||| wO48)) from by
  dsimp only [fP0,wO112,wO111,wO110,wO108,wO104,wO96,wO80,wO48,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP113 : Nat := (show Entry (keep (fP0 wO113 wO112 ||| wO112 ||| wO111 ||| wO109 ||| wO105 ||| wO97 ||| wO81 ||| wO49)) from by
  dsimp only [fP0,wO113,wO112,wO111,wO109,wO105,wO97,wO81,wO49,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP114 : Nat := (show Entry (keep (fP0 wO114 wO113 ||| wO113 ||| wO112 ||| wO110 ||| wO106 ||| wO98 ||| wO82 ||| wO50)) from by
  dsimp only [fP0,wO114,wO113,wO112,wO110,wO106,wO98,wO82,wO50,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP115 : Nat := (show Entry (keep (fP0 wO115 wO114 ||| wO114 ||| wO113 ||| wO111 ||| wO107 ||| wO99 ||| wO83 ||| wO51)) from by
  dsimp only [fP0,wO115,wO114,wO113,wO111,wO107,wO99,wO83,wO51,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP116 : Nat := (show Entry (keep (fP0 wO116 wO115 ||| wO115 ||| wO114 ||| wO112 ||| wO108 ||| wO100 ||| wO84 ||| wO52)) from by
  dsimp only [fP0,wO116,wO115,wO114,wO112,wO108,wO100,wO84,wO52,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP117 : Nat := (show Entry (keep (fP0 wO117 wO116 ||| wO116 ||| wO115 ||| wO113 ||| wO109 ||| wO101 ||| wO85 ||| wO53)) from by
  dsimp only [fP0,wO117,wO116,wO115,wO113,wO109,wO101,wO85,wO53,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP118 : Nat := (show Entry (keep (fP0 wO118 wO117 ||| wO117 ||| wO116 ||| wO114 ||| wO110 ||| wO102 ||| wO86 ||| wO54)) from by
  dsimp only [fP0,wO118,wO117,wO116,wO114,wO110,wO102,wO86,wO54,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP119 : Nat := (show Entry (keep (fP0 wO119 wO118 ||| wO118 ||| wO117 ||| wO115 ||| wO111 ||| wO103 ||| wO87 ||| wO55)) from by
  dsimp only [fP0,wO119,wO118,wO117,wO115,wO111,wO103,wO87,wO55,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP120 : Nat := (show Entry (keep (fP0 wO120 wO119 ||| wO119 ||| wO118 ||| wO116 ||| wO112 ||| wO104 ||| wO88 ||| wO56)) from by
  dsimp only [fP0,wO120,wO119,wO118,wO116,wO112,wO104,wO88,wO56,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP121 : Nat := (show Entry (keep (fP0 wO121 wO120 ||| wO120 ||| wO119 ||| wO117 ||| wO113 ||| wO105 ||| wO89 ||| wO57)) from by
  dsimp only [fP0,wO121,wO120,wO119,wO117,wO113,wO105,wO89,wO57,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP122 : Nat := (show Entry (keep (fP0 wO122 wO121 ||| wO121 ||| wO120 ||| wO118 ||| wO114 ||| wO106 ||| wO90 ||| wO58)) from by
  dsimp only [fP0,wO122,wO121,wO120,wO118,wO114,wO106,wO90,wO58,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP123 : Nat := (show Entry (keep (fP0 wO123 wO122 ||| wO122 ||| wO121 ||| wO119 ||| wO115 ||| wO107 ||| wO91 ||| wO59)) from by
  dsimp only [fP0,wO123,wO122,wO121,wO119,wO115,wO107,wO91,wO59,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP124 : Nat := (show Entry (keep (fP0 wO124 wO123 ||| wO123 ||| wO122 ||| wO120 ||| wO116 ||| wO108 ||| wO92 ||| wO60)) from by
  dsimp only [fP0,wO124,wO123,wO122,wO120,wO116,wO108,wO92,wO60,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP125 : Nat := (show Entry (keep (fP0 wO125 wO124 ||| wO124 ||| wO123 ||| wO121 ||| wO117 ||| wO109 ||| wO93 ||| wO61)) from by
  dsimp only [fP0,wO125,wO124,wO123,wO121,wO117,wO109,wO93,wO61,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP126 : Nat := (show Entry (keep (fP0 wO126 wO125 ||| wO125 ||| wO124 ||| wO122 ||| wO118 ||| wO110 ||| wO94 ||| wO62)) from by
  dsimp only [fP0,wO126,wO125,wO124,wO122,wO118,wO110,wO94,wO62,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def wP127 : Nat := (show Entry (keep (fP0 wO127 wO126 ||| wO126 ||| wO125 ||| wO123 ||| wO119 ||| wO111 ||| wO95 ||| wO63)) from by
  dsimp only [fP0,wO127,wO126,wO125,wO123,wO119,wO111,wO95,wO63,id,save,keep,Nat.reduceOr,Nat.reduceSub,Nat.reduceShiftLeft,Nat.reduceShiftRight,Nat.reduceAnd]
  exact save _).val
def rP : List Nat := [wP0,wP1,wP2,wP3,wP4,wP5,wP6,wP7,wP8,wP9,wP10,wP11,wP12,wP13,wP14,wP15,wP16,wP17,wP18,wP19,wP20,wP21,wP22,wP23,wP24,wP25,wP26,wP27,wP28,wP29,wP30,wP31,wP32,wP33,wP34,wP35,wP36,wP37,wP38,wP39,wP40,wP41,wP42,wP43,wP44,wP45,wP46,wP47,wP48,wP49,wP50,wP51,wP52,wP53,wP54,wP55,wP56,wP57,wP58,wP59,wP60,wP61,wP62,wP63,wP64,wP65,wP66,wP67,wP68,wP69,wP70,wP71,wP72,wP73,wP74,wP75,wP76,wP77,wP78,wP79,wP80,wP81,wP82,wP83,wP84,wP85,wP86,wP87,wP88,wP89,wP90,wP91,wP92,wP93,wP94,wP95,wP96,wP97,wP98,wP99,wP100,wP101,wP102,wP103,wP104,wP105,wP106,wP107,wP108,wP109,wP110,wP111,wP112,wP113,wP114,wP115,wP116,wP117,wP118,wP119,wP120,wP121,wP122,wP123,wP124,wP125,wP126,wP127]
abbrev GP := Segment 33554432 rO m1 rP
theorem tP128 : GP 128 0 := empty _ _ _ _ _
theorem tP127 : GP 127 1 := grow _ _ _ _ 127 0 (by decide +kernel) tP128
theorem tP126 : GP 126 2 := grow _ _ _ _ 126 1 (by decide +kernel) tP127
theorem tP125 : GP 125 3 := grow _ _ _ _ 125 2 (by decide +kernel) tP126
theorem tP124 : GP 124 4 := grow _ _ _ _ 124 3 (by decide +kernel) tP125
theorem tP123 : GP 123 5 := grow _ _ _ _ 123 4 (by decide +kernel) tP124
theorem tP122 : GP 122 6 := grow _ _ _ _ 122 5 (by decide +kernel) tP123
theorem tP121 : GP 121 7 := grow _ _ _ _ 121 6 (by decide +kernel) tP122
theorem tP120 : GP 120 8 := grow _ _ _ _ 120 7 (by decide +kernel) tP121
theorem tP119 : GP 119 9 := grow _ _ _ _ 119 8 (by decide +kernel) tP120
theorem tP118 : GP 118 10 := grow _ _ _ _ 118 9 (by decide +kernel) tP119
theorem tP117 : GP 117 11 := grow _ _ _ _ 117 10 (by decide +kernel) tP118
theorem tP116 : GP 116 12 := grow _ _ _ _ 116 11 (by decide +kernel) tP117
theorem tP115 : GP 115 13 := grow _ _ _ _ 115 12 (by decide +kernel) tP116
theorem tP114 : GP 114 14 := grow _ _ _ _ 114 13 (by decide +kernel) tP115
theorem tP113 : GP 113 15 := grow _ _ _ _ 113 14 (by decide +kernel) tP114
theorem tP112 : GP 112 16 := grow _ _ _ _ 112 15 (by decide +kernel) tP113
theorem tP111 : GP 111 17 := grow _ _ _ _ 111 16 (by decide +kernel) tP112
theorem tP110 : GP 110 18 := grow _ _ _ _ 110 17 (by decide +kernel) tP111
theorem tP109 : GP 109 19 := grow _ _ _ _ 109 18 (by decide +kernel) tP110
theorem tP108 : GP 108 20 := grow _ _ _ _ 108 19 (by decide +kernel) tP109
theorem tP107 : GP 107 21 := grow _ _ _ _ 107 20 (by decide +kernel) tP108
theorem tP106 : GP 106 22 := grow _ _ _ _ 106 21 (by decide +kernel) tP107
theorem tP105 : GP 105 23 := grow _ _ _ _ 105 22 (by decide +kernel) tP106
theorem tP104 : GP 104 24 := grow _ _ _ _ 104 23 (by decide +kernel) tP105
theorem tP103 : GP 103 25 := grow _ _ _ _ 103 24 (by decide +kernel) tP104
theorem tP102 : GP 102 26 := grow _ _ _ _ 102 25 (by decide +kernel) tP103
theorem tP101 : GP 101 27 := grow _ _ _ _ 101 26 (by decide +kernel) tP102
theorem tP100 : GP 100 28 := grow _ _ _ _ 100 27 (by decide +kernel) tP101
theorem tP99 : GP 99 29 := grow _ _ _ _ 99 28 (by decide +kernel) tP100
theorem tP98 : GP 98 30 := grow _ _ _ _ 98 29 (by decide +kernel) tP99
theorem tP97 : GP 97 31 := grow _ _ _ _ 97 30 (by decide +kernel) tP98
theorem tP96 : GP 96 32 := grow _ _ _ _ 96 31 (by decide +kernel) tP97
theorem tP95 : GP 95 33 := grow _ _ _ _ 95 32 (by decide +kernel) tP96
theorem tP94 : GP 94 34 := grow _ _ _ _ 94 33 (by decide +kernel) tP95
theorem tP93 : GP 93 35 := grow _ _ _ _ 93 34 (by decide +kernel) tP94
theorem tP92 : GP 92 36 := grow _ _ _ _ 92 35 (by decide +kernel) tP93
theorem tP91 : GP 91 37 := grow _ _ _ _ 91 36 (by decide +kernel) tP92
theorem tP90 : GP 90 38 := grow _ _ _ _ 90 37 (by decide +kernel) tP91
theorem tP89 : GP 89 39 := grow _ _ _ _ 89 38 (by decide +kernel) tP90
theorem tP88 : GP 88 40 := grow _ _ _ _ 88 39 (by decide +kernel) tP89
theorem tP87 : GP 87 41 := grow _ _ _ _ 87 40 (by decide +kernel) tP88
theorem tP86 : GP 86 42 := grow _ _ _ _ 86 41 (by decide +kernel) tP87
theorem tP85 : GP 85 43 := grow _ _ _ _ 85 42 (by decide +kernel) tP86
theorem tP84 : GP 84 44 := grow _ _ _ _ 84 43 (by decide +kernel) tP85
theorem tP83 : GP 83 45 := grow _ _ _ _ 83 44 (by decide +kernel) tP84
theorem tP82 : GP 82 46 := grow _ _ _ _ 82 45 (by decide +kernel) tP83
theorem tP81 : GP 81 47 := grow _ _ _ _ 81 46 (by decide +kernel) tP82
theorem tP80 : GP 80 48 := grow _ _ _ _ 80 47 (by decide +kernel) tP81
theorem tP79 : GP 79 49 := grow _ _ _ _ 79 48 (by decide +kernel) tP80
theorem tP78 : GP 78 50 := grow _ _ _ _ 78 49 (by decide +kernel) tP79
theorem tP77 : GP 77 51 := grow _ _ _ _ 77 50 (by decide +kernel) tP78
theorem tP76 : GP 76 52 := grow _ _ _ _ 76 51 (by decide +kernel) tP77
theorem tP75 : GP 75 53 := grow _ _ _ _ 75 52 (by decide +kernel) tP76
theorem tP74 : GP 74 54 := grow _ _ _ _ 74 53 (by decide +kernel) tP75
theorem tP73 : GP 73 55 := grow _ _ _ _ 73 54 (by decide +kernel) tP74
theorem tP72 : GP 72 56 := grow _ _ _ _ 72 55 (by decide +kernel) tP73
theorem tP71 : GP 71 57 := grow _ _ _ _ 71 56 (by decide +kernel) tP72
theorem tP70 : GP 70 58 := grow _ _ _ _ 70 57 (by decide +kernel) tP71
theorem tP69 : GP 69 59 := grow _ _ _ _ 69 58 (by decide +kernel) tP70
theorem tP68 : GP 68 60 := grow _ _ _ _ 68 59 (by decide +kernel) tP69
theorem tP67 : GP 67 61 := grow _ _ _ _ 67 60 (by decide +kernel) tP68
theorem tP66 : GP 66 62 := grow _ _ _ _ 66 61 (by decide +kernel) tP67
theorem tP65 : GP 65 63 := grow _ _ _ _ 65 62 (by decide +kernel) tP66
theorem tP64 : GP 64 64 := grow _ _ _ _ 64 63 (by decide +kernel) tP65
theorem tP63 : GP 63 65 := grow _ _ _ _ 63 64 (by decide +kernel) tP64
theorem tP62 : GP 62 66 := grow _ _ _ _ 62 65 (by decide +kernel) tP63
theorem tP61 : GP 61 67 := grow _ _ _ _ 61 66 (by decide +kernel) tP62
theorem tP60 : GP 60 68 := grow _ _ _ _ 60 67 (by decide +kernel) tP61
theorem tP59 : GP 59 69 := grow _ _ _ _ 59 68 (by decide +kernel) tP60
theorem tP58 : GP 58 70 := grow _ _ _ _ 58 69 (by decide +kernel) tP59
theorem tP57 : GP 57 71 := grow _ _ _ _ 57 70 (by decide +kernel) tP58
theorem tP56 : GP 56 72 := grow _ _ _ _ 56 71 (by decide +kernel) tP57
theorem tP55 : GP 55 73 := grow _ _ _ _ 55 72 (by decide +kernel) tP56
theorem tP54 : GP 54 74 := grow _ _ _ _ 54 73 (by decide +kernel) tP55
theorem tP53 : GP 53 75 := grow _ _ _ _ 53 74 (by decide +kernel) tP54
theorem tP52 : GP 52 76 := grow _ _ _ _ 52 75 (by decide +kernel) tP53
theorem tP51 : GP 51 77 := grow _ _ _ _ 51 76 (by decide +kernel) tP52
theorem tP50 : GP 50 78 := grow _ _ _ _ 50 77 (by decide +kernel) tP51
theorem tP49 : GP 49 79 := grow _ _ _ _ 49 78 (by decide +kernel) tP50
theorem tP48 : GP 48 80 := grow _ _ _ _ 48 79 (by decide +kernel) tP49
theorem tP47 : GP 47 81 := grow _ _ _ _ 47 80 (by decide +kernel) tP48
theorem tP46 : GP 46 82 := grow _ _ _ _ 46 81 (by decide +kernel) tP47
theorem tP45 : GP 45 83 := grow _ _ _ _ 45 82 (by decide +kernel) tP46
theorem tP44 : GP 44 84 := grow _ _ _ _ 44 83 (by decide +kernel) tP45
theorem tP43 : GP 43 85 := grow _ _ _ _ 43 84 (by decide +kernel) tP44
theorem tP42 : GP 42 86 := grow _ _ _ _ 42 85 (by decide +kernel) tP43
theorem tP41 : GP 41 87 := grow _ _ _ _ 41 86 (by decide +kernel) tP42
theorem tP40 : GP 40 88 := grow _ _ _ _ 40 87 (by decide +kernel) tP41
theorem tP39 : GP 39 89 := grow _ _ _ _ 39 88 (by decide +kernel) tP40
theorem tP38 : GP 38 90 := grow _ _ _ _ 38 89 (by decide +kernel) tP39
theorem tP37 : GP 37 91 := grow _ _ _ _ 37 90 (by decide +kernel) tP38
theorem tP36 : GP 36 92 := grow _ _ _ _ 36 91 (by decide +kernel) tP37
theorem tP35 : GP 35 93 := grow _ _ _ _ 35 92 (by decide +kernel) tP36
theorem tP34 : GP 34 94 := grow _ _ _ _ 34 93 (by decide +kernel) tP35
theorem tP33 : GP 33 95 := grow _ _ _ _ 33 94 (by decide +kernel) tP34
theorem tP32 : GP 32 96 := grow _ _ _ _ 32 95 (by decide +kernel) tP33
theorem tP31 : GP 31 97 := grow _ _ _ _ 31 96 (by decide +kernel) tP32
theorem tP30 : GP 30 98 := grow _ _ _ _ 30 97 (by decide +kernel) tP31
theorem tP29 : GP 29 99 := grow _ _ _ _ 29 98 (by decide +kernel) tP30
theorem tP28 : GP 28 100 := grow _ _ _ _ 28 99 (by decide +kernel) tP29
theorem tP27 : GP 27 101 := grow _ _ _ _ 27 100 (by decide +kernel) tP28
theorem tP26 : GP 26 102 := grow _ _ _ _ 26 101 (by decide +kernel) tP27
theorem tP25 : GP 25 103 := grow _ _ _ _ 25 102 (by decide +kernel) tP26
theorem tP24 : GP 24 104 := grow _ _ _ _ 24 103 (by decide +kernel) tP25
theorem tP23 : GP 23 105 := grow _ _ _ _ 23 104 (by decide +kernel) tP24
theorem tP22 : GP 22 106 := grow _ _ _ _ 22 105 (by decide +kernel) tP23
theorem tP21 : GP 21 107 := grow _ _ _ _ 21 106 (by decide +kernel) tP22
theorem tP20 : GP 20 108 := grow _ _ _ _ 20 107 (by decide +kernel) tP21
theorem tP19 : GP 19 109 := grow _ _ _ _ 19 108 (by decide +kernel) tP20
theorem tP18 : GP 18 110 := grow _ _ _ _ 18 109 (by decide +kernel) tP19
theorem tP17 : GP 17 111 := grow _ _ _ _ 17 110 (by decide +kernel) tP18
theorem tP16 : GP 16 112 := grow _ _ _ _ 16 111 (by decide +kernel) tP17
theorem tP15 : GP 15 113 := grow _ _ _ _ 15 112 (by decide +kernel) tP16
theorem tP14 : GP 14 114 := grow _ _ _ _ 14 113 (by decide +kernel) tP15
theorem tP13 : GP 13 115 := grow _ _ _ _ 13 114 (by decide +kernel) tP14
theorem tP12 : GP 12 116 := grow _ _ _ _ 12 115 (by decide +kernel) tP13
theorem tP11 : GP 11 117 := grow _ _ _ _ 11 116 (by decide +kernel) tP12
theorem tP10 : GP 10 118 := grow _ _ _ _ 10 117 (by decide +kernel) tP11
theorem tP9 : GP 9 119 := grow _ _ _ _ 9 118 (by decide +kernel) tP10
theorem tP8 : GP 8 120 := grow _ _ _ _ 8 119 (by decide +kernel) tP9
theorem tP7 : GP 7 121 := grow _ _ _ _ 7 120 (by decide +kernel) tP8
theorem tP6 : GP 6 122 := grow _ _ _ _ 6 121 (by decide +kernel) tP7
theorem tP5 : GP 5 123 := grow _ _ _ _ 5 122 (by decide +kernel) tP6
theorem tP4 : GP 4 124 := grow _ _ _ _ 4 123 (by decide +kernel) tP5
theorem tP3 : GP 3 125 := grow _ _ _ _ 3 124 (by decide +kernel) tP4
theorem tP2 : GP 2 126 := grow _ _ _ _ 2 125 (by decide +kernel) tP3
theorem tP1 : GP 1 127 := grow _ _ _ _ 1 126 (by decide +kernel) tP2
theorem tP0 : GP 0 128 := grow _ _ _ _ 0 127 (by decide +kernel) tP1
theorem hP : Holds 33554432 128 [m1,m2,m3,m4,m0,m13,m11,m5,m7,m6,m10,m14,m9,m12,m8] rP := stage _ _ (by decide) _ _ _ _ hO tP0
#print axioms hP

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

theorem primary : Holds 33554432 128 [m14,m13,m12,m11,m10,m9,m8,m7,m6,m5,m4,m3,m2,m1,m0] rP := by
  intro j b t hit
  have h := hP j b t hit
  refine ⟨h.1,viaOrder ?_ h.2⟩
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
  refine List.Perm.trans (List.Perm.swap _ _ _) ?_
  apply List.Perm.cons
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
  refine List.Perm.trans (List.Perm.swap _ _ _) ?_
  apply List.Perm.cons
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
  refine List.Perm.trans (List.Perm.swap _ _ _) ?_
  apply List.Perm.cons
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
  refine List.Perm.trans (List.Perm.swap _ _ _) ?_
  apply List.Perm.cons
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
  refine List.Perm.trans (List.Perm.swap _ _ _) ?_
  apply List.Perm.cons
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
  refine List.Perm.trans (List.Perm.swap _ _ _) ?_
  apply List.Perm.cons
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
  refine List.Perm.trans (List.Perm.swap _ _ _) ?_
  apply List.Perm.cons
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
  refine List.Perm.trans (List.Perm.swap _ _ _) ?_
  apply List.Perm.cons
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
  refine List.Perm.trans (List.Perm.swap _ _ _) ?_
  apply List.Perm.cons
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
  refine List.Perm.trans (List.Perm.swap _ _ _) ?_
  apply List.Perm.cons
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))) ?_
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
  refine List.Perm.trans (List.Perm.swap _ _ _) ?_
  apply List.Perm.cons
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
  refine List.Perm.trans (List.Perm.swap _ _ _) ?_
  apply List.Perm.cons
  refine List.Perm.trans (List.Perm.swap _ _ _) ?_
  apply List.Perm.cons
  apply List.Perm.cons
  apply List.Perm.cons
  exact List.Perm.nil
#print axioms primary
end
end OMA.Linear393032

namespace OMA.Linear393032
noncomputable section

def menuOrder : List (List Nat) := [[0,1024,16777216],[0,2,16384,134217728],[0,16,32768,67108864],[0,64,32768,16777216],[0,1,4096,16777216],[0,1,1024,1048576,1073741824],[0,1,256,65536,16777216],[0,8,1024,131072,16777216,2147483648],[0,1,64,4096,262144,16777216,1073741824],[0,1,32,1024,32768,1048576,33554432,1073741824],[0,1,16,256,4096,65536,1048576,16777216,268435456],[0,1,8,64,512,4096,32768,262144,2097152,16777216,134217728,1073741824],[0,1,4,16,64,256,1024,4096,16384,65536,262144,1048576,4194304,16777216,67108864,268435456,1073741824],[0,1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648],[0,5,39,150,410,915,1785,3164,5220,8145,12155,17490,24414,33215,44205,57720,74120,93789,117135,144590,176610,213675,256289,304980,360300,422825,493155,571914,659750,757335,865365,984560,1115664,1259445,1416695,1588230,1774890,1977539,2197065,2434380,2690420,2966145,3262539,3580610,3921390,4285935,4675325,5090664,5533080,6003725,6503775,7034430,7596914,8192475,8822385,9487940,10190460,10931289,11711795,12533370,13397430,14305415,15258789,16259040,17307680,18406245,19556295,20759414,22017210,23331315,24703385,26135100,27628164,29184305,30805275,32492850,34248830,36075039,37973325,39945560,41993640,44119485,46325039,48612270,50983170,53439755,55984065,58618164,61344140,64164105,67080195,70094570,73209414,76426935,79749365,83178960,86718000,90368789,94133655,98014950,102015050,106136355,110381289,114752300,119251860,123882465,128646635,133546914,138585870,143766095,149090205,154560840,160180664,165952365,171878655,177962270,184205970,190612539,197184785,203925540,210837660,217924025,225187539,232631130,240257750,248070375,256072005,264265664,272654400,281241285,290029415,299021910,308221914,317632595,327257145,337098780,347160740,357446289,367958715,378701330,389677470,400890495,412343789,424040760,435984840,448179485,460628175,473334414,486301730,499533675,513033825,526805780,540853164,555179625,569788835,584684490,599870310,615350039,631127445,647206320,663590480,680283765,697290039,714613190,732257130,750225795,768523145,787153164,806119860,825427265,845079435,865080450,885434414,906145455,927217725,948655400,970462680,992643789,1015202975,1038144510,1061472690,1085191835,1109306289,1133820420,1158738620,1184065305,1209804915,1235961914,1262540790,1289546055,1316982245,1344853920,1373165664,1401922085,1431127815,1460787510,1490905850,1521487539,1552537305,1584059900,1616060100,1648542705,1681512539,1714974450,1748933310,1783394015,1818361485,1853840664,1889836520,1926354045,1963398255,2000974190,2039086914,2077741515,2116943105,2156696820,2197007820,2237881289,2279322435,2321336490,2363928710,2407104375,2450868789,2495227280,2540185200,2585747925,2631920855,2678709414,2726119050,2774155235,2822823465,2872129260,2922078164,2972675745,3023927595,3075839330,3128416590,3181665039,3235590365,3290198280,3345494520,3401484845,3458175039,3515570910,3573678290,3632503035,3692051025,3752328164,3813340380,3875093625,3937593875,4000847130,4064859414,4129636775,4195185285,4261511040]]

theorem originalMenu : Holds 33554432 128 menuOrder rP := by
  intro j b t hit
  have h := primary j b t hit
  refine ⟨h.1,viaOrder ?_ h.2⟩
  change List.Perm _ [m14,m13,m11,m9,m12,m10,m8,m7,m6,m5,m4,m3,m2,m1,m0]
  apply List.Perm.cons
  apply List.Perm.cons
  refine List.Perm.trans (List.Perm.swap _ _ _) ?_
  apply List.Perm.cons
  refine List.Perm.trans (List.Perm.cons _ (List.Perm.swap _ _ _)) ?_
  refine List.Perm.trans (List.Perm.swap _ _ _) ?_
  apply List.Perm.cons
  apply List.Perm.cons
  apply List.Perm.cons
  apply List.Perm.cons
  apply List.Perm.cons
  apply List.Perm.cons
  apply List.Perm.cons
  apply List.Perm.cons
  apply List.Perm.cons
  apply List.Perm.cons
  apply List.Perm.cons
  apply List.Perm.cons
  exact List.Perm.nil

def exceptions : List Nat := [16148524, 263873664, 349174960, 381680815, 382725296, 399506575, 449871023, 466615472, 466648239, 481912715, 483228835, 483261603, 483392688, 483409072, 483425455, 486172539, 494009529, 495975599, 498068656, 512457980, 512478725, 512720048, 512751791, 514841776, 514845872, 514849968, 515767542, 515894447, 515898544, 522188673, 527029005, 529223429, 529563311, 530577545, 531586224, 531618992, 531621066, 532510990, 532544717, 532675760, 533724328, 535833200]

def allow (b : Nat) : List Nat → Nat
  | [] => 0
  | a::as => (if a/33554432 = b then 1 <<< (a%33554432) else 0) ||| allow b as

theorem allowed {b j : Nat} {ls : List Nat} (h : (allow b ls).testBit j = true) :
    33554432*b+j ∈ ls := by
  induction ls with
  | nil => simp [allow] at h
  | cons a as ih =>
    rw [allow,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      · rename_i e
        rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at h
        have t := of_decide_eq_true h
        have d := Nat.div_add_mod a 33554432
        exact List.mem_cons.mpr (Or.inl (by omega))
      · simp at h
    · exact List.mem_cons.mpr (Or.inr (ih h))

def filledRow (b : Nat) : Bool :=
  (rP.getD b 0 ||| allow b exceptions ||| mask (4194304 - 33554432*b)) == mask 33554432
theorem filled0 : filledRow 0 = true := by decide +kernel
theorem filled1 : filledRow 1 = true := by decide +kernel
theorem filled2 : filledRow 2 = true := by decide +kernel
theorem filled3 : filledRow 3 = true := by decide +kernel
theorem filled4 : filledRow 4 = true := by decide +kernel
theorem filled5 : filledRow 5 = true := by decide +kernel
theorem filled6 : filledRow 6 = true := by decide +kernel
theorem filled7 : filledRow 7 = true := by decide +kernel
theorem filled8 : filledRow 8 = true := by decide +kernel
theorem filled9 : filledRow 9 = true := by decide +kernel
theorem filled10 : filledRow 10 = true := by decide +kernel
theorem filled11 : filledRow 11 = true := by decide +kernel
theorem filled12 : filledRow 12 = true := by decide +kernel
theorem filled13 : filledRow 13 = true := by decide +kernel
theorem filled14 : filledRow 14 = true := by decide +kernel
theorem filled15 : filledRow 15 = true := by decide +kernel

theorem allRows (b : Nat) (lt : b<16) : filledRow b = true := by
  match b with
  | 0 => exact filled0
  | 1 => exact filled1
  | 2 => exact filled2
  | 3 => exact filled3
  | 4 => exact filled4
  | 5 => exact filled5
  | 6 => exact filled6
  | 7 => exact filled7
  | 8 => exact filled8
  | 9 => exact filled9
  | 10 => exact filled10
  | 11 => exact filled11
  | 12 => exact filled12
  | 13 => exact filled13
  | 14 => exact filled14
  | 15 => exact filled15
  | j+16 => omega

theorem smallRange (n : Nat) (lo : 4194304 ≤ n) (hi : n < 536870912)
    (notListed : n ∉ exceptions) : Reach menuOrder n := by
  have b : n/33554432 < 16 := by omega
  have ok := allRows _ b
  unfold filledRow at ok
  have chk := congrArg (fun t : Nat => t.testBit (n%33554432)) (eq_of_beq ok)
  have bit (t i : Nat) : (mask t).testBit i = decide (i<t) := by
    rw [mask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  rw [Nat.testBit_or,bit,bit,decide_eq_true (Nat.mod_lt _ (by decide)),
    decide_eq_false (show ¬ n%33554432 < 4194304 - 33554432*(n/33554432) by omega),
    Bool.or_false,Nat.testBit_or,Bool.or_eq_true] at chk
  have d := Nat.div_add_mod n 33554432
  rcases chk with seen|extra
  · have reach := (originalMenu _ (by omega : n/33554432<128) _ seen).2
    rwa [d] at reach
  · have m := allowed extra
    rw [d] at m
    exact False.elim (notListed m)

#print axioms originalMenu
#print axioms smallRange
end
end OMA.Linear393032
