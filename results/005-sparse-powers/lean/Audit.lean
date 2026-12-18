import Ternary
import Contracts
import Lean.Replay
import Lean.Util.CollectAxioms
import Lean.Util.ForEachExpr

/- Audit driver. Only imported declarations are proof roots. -/
open Lean
namespace KernelAudit

def axioms : List Name := [`Classical.choice, `propext, `Quot.sound]
def primitives : List Name := [`Quot, `Quot.ind, `Quot.lift, `Quot.mk]
def retrieve (env : Environment) (n : Name) : IO ConstantInfo := do
  let some c := env.find? n | throw <| IO.userError s!"unknown constant {n}"
  return c

def body? : ConstantInfo → Option Expr
  | .opaqueInfo x => some x.value
  | .thmInfo x => some x.value
  | .defnInfo x => some x.value
  | _ => none

def tag : ConstantInfo → String
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "primitive"

def safe (c : ConstantInfo) : IO Unit := do
  if c.isUnsafe then throw <| IO.userError s!"unsafe declaration {c.name}"
  if c.isPartial then throw <| IO.userError s!"partial declaration {c.name}"
  match c with
  | .axiomInfo _ =>
    unless axioms.contains c.name do throw <| IO.userError s!"forbidden axiom {c.name}"
  | .quotInfo _ =>
    unless primitives.contains c.name do throw <| IO.userError s!"unexpected quotient {c.name}"
  | _ => pure ()

def identical (a b : ConstantInfo) : IO Unit := do
  unless a.name == b.name && a.levelParams == b.levelParams && tag a == tag b &&
      Expr.equal a.type b.type && a.isPartial == b.isPartial && a.isUnsafe == b.isUnsafe do
    throw <| IO.userError s!"changed declaration {a.name}"
  match body? a, body? b with
  | none, none => pure ()
  | some x, some y =>
    unless Expr.equal x y do throw <| IO.userError s!"changed value {a.name}"
  | _, _ => throw <| IO.userError s!"missing value {a.name}"

def sameSet (a b : List Name) : Bool :=
  a.length == b.length && a.all b.contains && b.all a.contains

/-- Collect the constants and projection names by direct expression traversal.
    Treat recursor equations, opaque values and mutual inductives explicitly. -/
def outgoing (c : ConstantInfo) : IO NameSet := do
  let names ← IO.mkRef ({} : NameSet)
  let add := fun n => names.modify (·.insert n)
  let scan := fun (e : Expr) => e.forEach fun t => do
    match t with
    | .const n _ | .proj n _ _ => add n
    | .mvar _ | .fvar _ => throw <| IO.userError s!"unresolved variable inside {c.name}"
    | _ => pure ()
  scan c.type
  if let some b := body? c then scan b
  match c with
  | .inductInfo t => (t.all ++ t.ctors).forM add
  | .ctorInfo t => add t.induct
  | .recInfo t =>
    t.all.forM add
    for r in t.rules do
      add r.ctor
      scan r.rhs
  | .quotInfo _ => add `Quot
  | _ => pure ()
  return ← names.get

abbrev Table := Std.HashMap Name ConstantInfo

/-- Use a work queue independent of Lean.collectAxioms. -/
partial def closure (env : Environment) (roots : Array Name) : IO Table := do
  let mut found : Table := {}
  let mut queue := roots
  let mut atIndex := 0
  while atIndex < queue.size do
    let next := queue[atIndex]!
    atIndex := atIndex + 1
    unless found.contains next do
      let c ← retrieve env next
      safe c
      found := found.insert next c
      for k in ← outgoing c do
        if !(found.contains k) then queue := queue.push k
  return found

/-- Check the advertised route from an external statement down to its proof inputs. -/
def linkage (env : Environment) : IO Unit := do
  let requests : List (Name × List Name) := [
    (`TenthProbes.series, [`Ternary.moment, `Ternary.Scale.long, `Ternary.Weighted.tenth_moment, `Matveev.matveev_thm22, `Nat.digits]),
    (`TenthProbes.signed_series, [`Ternary.Signed.moment, `Ternary.Signed.long, `Ternary.Signed.normalization, `Matveev.matveev_thm22, `Ternary.Weighted.tenth_moment]),
    (`TenthProbes.runs_series, [`Ternary.Changes.encoded, `Ternary.Changes.twice, `Ternary.Changes.represent, `Matveev.matveev_thm22, `Nat.digits])]
  for (root, needed) in requests do
    let reachable ← closure env #[root]
    for n in needed do
      unless reachable.contains n do
        throw <| IO.userError s!"{root} does not reach {n}"
      IO.println s!"LINK {root} {n}"

def replay (t : Table) : IO Unit := do
  let mut core := t
  let mut seenAxioms := []
  let mut seenPrimitives := []
  for (n, c) in t.toList do
    safe c
    match c with
    | .axiomInfo _ => seenAxioms := n :: seenAxioms
    | .quotInfo _ =>
      seenPrimitives := n :: seenPrimitives
      if n != `Quot then core := core.erase n
    | _ => pure ()
  unless sameSet seenAxioms axioms && sameSet seenPrimitives primitives do
    throw <| IO.userError s!"unexpected axiom or quotient primitive inventory {seenAxioms} {seenPrimitives}"
  IO.println s!"CLOSURE {t.size} kernel inputs {core.size} axioms {seenAxioms} primitives {seenPrimitives}"
  let empty ← mkEmptyEnvironment 0
  unless empty.header.trustLevel == 0 do throw <| IO.userError "nonzero trust"
  let rebuilt := Environment.ofKernelEnv (← empty.toKernelEnv.replay core)
  unless rebuilt.header.trustLevel == 0 do throw <| IO.userError "nonzero replay trust"
  for (n, c) in t.toList do
    identical c (← retrieve rebuilt n)
  IO.println s!"VERIFIED {t.size} constants at trust 0, matching exact types, levels, kinds and bodies"

end KernelAudit

open KernelAudit in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut seen := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if m == `Ternary || m.toString.startsWith "Ternary." || m == `Contracts then
      unless md.constNames == md.constants.map ConstantInfo.name do
        throwError "inconsistent metadata in {m}"
      seen := seen + 1
      IO.println s!"MODULE {m} declarations {md.constNames.size} compiler names {md.extraConstNames.size}"
      for c in md.constants do
        unless env.getModuleIdxFor? c.name == env.getModuleIdx? m do
          throwError "incorrect owner {c.name}"
        identical c (← retrieve env c.name)
        if c.isUnsafe || c.isPartial then
          unless ["._cstage1","._cstage2","._unsafe_rec"].any (fun s => c.name.toString.endsWith s) do
            throwError "unexpected executable declaration {c.name}"
          IO.println s!"COMPILER {m} {c.name}"
        else
          safe c
          let xs ← collectAxioms c.name
          unless xs.all axioms.contains do throwError "unapproved axiom {c.name}"
          let shown := String.intercalate "," ((xs.toList.map toString).mergeSort (· ≤ ·))
          IO.println s!"ROOT {m} {c.name} {tag c} [{shown}]"
          roots := roots.push c.name
  if roots.isEmpty then throwError "empty proof inventory"
  linkage env
  let full ← closure env roots
  replay full
  IO.println s!"PASS {roots.size} safe declarations in {seen} modules"
