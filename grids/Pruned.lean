module
public import Code
@[expose] public section

namespace OMA.Linear393032.Pruned
open OMA.Linear393032.Packed (Plan cubeChoice)

/-- Omit an intersection when the corresponding bit of the instruction is zero. -/
def narrow (p : Nat) : List (Nat × Nat) → Nat → Nat
  | [], _ => mask p
  | (s,v)::xs, bits =>
    let a := narrow p xs (bits/2)
    if bits%2=0 then a else (if s=0 then v else shift p s v) &&& a

def Covers (u v : Nat) : Prop := ∀ i : Nat, u.testBit i = true → v.testBit i = true

theorem narrow_ok (p : Nat) (xs : List (Nat × Nat)) (bits : Nat) :
    Covers (meet p xs) (narrow p xs bits) := by
  induction xs generalizing bits with
  | nil => exact fun _ h => h
  | cons x xs ih =>
    obtain ⟨s,v⟩ := x
    intro i h
    have ip : i < p := by
      have aux (ys : List (Nat × Nat)) (a : (meet p ys).testBit i = true) : i < p := by
        induction ys with
        | nil =>
          simpa [meet,mask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one] using a
        | cons y ys ind =>
          obtain ⟨t,q⟩ := y
          rw [meet,Nat.testBit_and,Bool.and_eq_true] at a
          exact ind a.2
      exact aux _ h
    rw [meet,Nat.testBit_and,Bool.and_eq_true] at h
    have tail := ih (bits/2) i h.2
    rw [narrow]
    split
    · exact tail
    rw [Nat.testBit_and,Bool.and_eq_true]
    refine ⟨?_,tail⟩
    split
    · rename_i hs
      have pass := h.1
      simpa [shift,hs,Nat.testBit_or,Nat.testBit_shiftLeft, Nat.not_le.mpr ip] using pass
    exact h.1

theorem stack_ok (q k : Nat) {u v : Nat} (h : Covers u v) :
    Covers (stack q k u) (stack q k v) := by
  induction k generalizing u v with
  | zero => exact h
  | succ k ih =>
    rw [stack,stack]
    apply ih
    intro i b
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at b ⊢
    exact b.imp (h i) (h _)

def sieve (q k : Nat) : List Round → Nat → Nat
  | [], _ => mask q
  | r::rs, b => stack q k (narrow r.p r.tests b) &&& sieve q k rs (b/256)

theorem sieve_ok (q k : Nat) (rs : List Round) (b : Nat) :
    Covers (weave q k rs) (sieve q k rs b) := by
  induction rs generalizing b with
  | nil => exact fun _ h => h
  | cons r rs ih =>
    intro i h
    rw [weave,Nat.testBit_and,Bool.and_eq_true] at h
    rw [sieve,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨stack_ok q k (narrow_ok _ _ b) i h.1,ih _ i h.2⟩

theorem empty {u v : Nat} (h : Covers u v) (e : v = 0) : u = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases x : u.testBit i with
  | false => simp
  | true =>
    have := h i x
    simp [e] at this

def test (ps : List Nat) (cs : List Strip) (i b : Nat) (r : Plan) : Bool :=
  let z := 3+2*i
  let ws := cs.map fun c => cubeChoice z c.1
  decide (0<r.1) && r.2.2.all (usableIndex r.1 r.2.1 ps cs z ws) &&
    (sieve r.1 r.2.1 (r.2.2.map (selected ps cs z ws)) b == 0)

theorem test_ok (ps : List Nat) (cs : List Strip) (i b : Nat) (r : Plan)
    (ok : test ps cs i b r = true) :
    0<r.1 ∧ screened r.1 r.2.1 ps cs i (cs.map fun c => cubeChoice (3+2*i) c.1) r.2.2 = true := by
  simp only [test,screened,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok ⊢
  exact ⟨ok.1.1,ok.1.2,empty (sieve_ok _ _ _ b) ok.2⟩

def run (ps : List Nat) (cs : List Strip) (rules : List Plan) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | i, n+1, code =>
    test ps cs i (code/64%65536) (rules.getD (code%64) (0,0,[])) &&
      run ps cs rules (i+1) n (code/4194304)

theorem checked (ps : List Nat) (cs : List Strip) (rules : List Plan)
    (i n code : Nat) (ok : run ps cs rules i n code = true) : Checked ps cs i n := by
  induction n generalizing i code with
  | zero => exact checkedNil ps cs i
  | succ n ih =>
    rw [run,Bool.and_eq_true] at ok
    have h := test_ok _ _ _ _ _ ok.1
    exact checkedStep ps cs i n _ _ _ _ h.1 h.2 (ih _ _ ok.2)

theorem extend (ps : List Nat) (cs : List Strip) (rules : List Plan)
    {i : Nat} (first : Checked ps cs 0 i) (n code : Nat)
    (ok : run ps cs rules i n code = true) : Checked ps cs 0 (i+n) :=
  checkedBoth ps cs 0 i n first (by rw [Nat.zero_add]; exact checked ps cs rules i n code ok)

end OMA.Linear393032.Pruned
