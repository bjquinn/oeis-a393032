import Lean.CoreM
import Lean.Replay

/- Kernel replay of a list of non-module .olean files in dependency order.
   Based on LeanChecker.lean distributed with Lean 4 (Apache 2.0).
   Load the external libraries once. Add all local declarations using
   Lean.Environment.replay. Local imports are earlier proof modules only. -/
open Lean

def main (args : List String) : IO Unit := do
  let base := (args.takeWhile (· != "--local")).toArray
  let names := (args.drop (base.size + 1)).toArray
  unless names.size > 0 && base.size > 0 do throw <| IO.userError "bad arguments"
  let imports : Array Import := base.map fun n => { module := n.toName }
  IO.println s!"Starting with {base.size} external imports or prerequisites"
  (← IO.getStdout).flush
  let mut env ← importModules imports {} 0
  let mut total := 0
  let mut thms := 0
  let mut ignored := 0
  let mut count := 0
  for mod in names do
    let path := System.FilePath.mk (mod ++ ".olean")
    let parts ← readModuleDataParts #[path]
    unless parts.size == 1 do throw <| IO.userError s!"bad module {mod}"
    let some (d, _) := parts[0]? | throw <| IO.userError "no module data"
    let mut cs : Std.HashMap Name ConstantInfo := {}
    let mut ts := 0
    for n in d.constNames, c in d.constants do
      if c.isPartial || c.isUnsafe then
        ignored := ignored + 1
        continue
      if c.isAxiom then throw <| IO.userError s!"axiom {n} in {mod}"
      if env.constants.contains n || cs.contains n then throw <| IO.userError s!"already declared {n} in {mod}"
      if c.isTheorem then ts := ts + 1
      cs := cs.insert n c
    IO.println s!"Checking {mod} ({cs.size} declarations, {ts} theorems)"
    (← IO.getStdout).flush
    env ← env.replay cs
    for (n, _) in cs do
      unless env.constants.contains n do throw <| IO.userError s!"missing {n} after replay"
    total := total + cs.size
    thms := thms + ts
    count := count + 1
  if names.contains "Match958" then
    for n in [`final_upper, `final_finiteness, `Original393032.same_ways, `Original393032.bounded,
      `A393032.Grid.Early.Meet.Radius.GroupsProof.Upper.explicit_count,
      `A393032.Grid.Early.Meet.Radius.GroupsProof.Upper.quantitative,
      `A393032.Grid.Early.Meet.Radius.GroupsProof.Bands.Limits.any_allocation] do
      unless (env.constants.find? n).any (·.isTheorem) do throw <| IO.userError s!"missing {n}"
      IO.println s!"Checked {n}"
  IO.println s!"Accepted {count} modules, {total} declarations including {thms} theorems. Excluded {ignored} unsafe or partial declarations."
