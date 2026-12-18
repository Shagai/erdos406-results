import Lean
import Ones.Main

/-! Post-build inspection only. Count the named certificates actually
reachable from the coverage theorem via the kernel environment. -/
open Lean

set_option maxHeartbeats 0
set_option maxRecDepth 200000

def inspectCoverage (root : Name) (env : Environment) : IO Unit := do
  let (_, graph) := ((CollectAxioms.collect root).run env).run {}
  let mut freq : Std.HashMap String Nat := {}
  for name in graph.visited do
    if let .str (.str .anonymous "Ones") label := name then
      if label.length > 2 && (label.drop 2).toString.toNat?.isSome then
        let key := (label.take 2).toString
        freq := freq.insert key (freq.getD key 0 + 1)
  for label in ["fL","fP","fA","fB","fC","fD","fE","jD","jC","jA","jP","jL"] do
    IO.println s!"{label} {freq.getD label 0}"

run_cmd do
  inspectCoverage ``Ones.coverage (← getEnv)
