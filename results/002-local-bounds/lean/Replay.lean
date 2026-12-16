import LocalBounds.Tables

open LocalBounds

def main (args : List String) : IO UInt32 := do
  let [name, lo, hi] := args | throw (IO.userError "usage: replay (short|long) start stop")
  let some a := lo.toNat? | throw (IO.userError "bad start")
  let some b := hi.toNat? | throw (IO.userError "bad stop")
  let (c, table) ← match name with
    | "short" => pure (short, shortTable)
    | "long" => pure (long, longTable)
    | _ => throw (IO.userError "bad case")
  unless a < b && b ≤ c.roots do throw (IO.userError "empty or out-of-range shard")
  let points := anchors c
  for i in [a:b] do
    unless rootOK c table points i do
      IO.eprintln s!"FAIL {name} {i}"
      return 1
    IO.println s!"PASS {name} {i}"
    (← IO.getStdout).flush
  return 0
