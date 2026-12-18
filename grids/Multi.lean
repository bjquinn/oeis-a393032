module
public import Pruned
@[expose] public section

namespace OMA.Linear393032.Multi
open OMA.Linear393032.Packed (Plan)
open OMA.Linear393032.Pruned (test test_ok)

def run (ps : List Nat) (cs : List Strip) (rules : List Plan) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | i, n+1, code =>
    let r := rules.getD (code%64) (0,0,[])
    let base := 256^r.2.2.length
    test ps cs i (code/64%base) r &&
      run ps cs rules (i+1) n (code/64/base)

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

end OMA.Linear393032.Multi
