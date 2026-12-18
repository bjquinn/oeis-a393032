module
public import Flex393032
@[expose] public section

namespace OMA.Linear393032.Packed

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

end OMA.Linear393032.Packed
