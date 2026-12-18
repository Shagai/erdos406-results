import Strict
import CombinedBound
import Maximum
import Readback
import SpacingResult
import Cantor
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
def localModule (m : Name) : Bool :=
  m == `Cantor || m.toString.startsWith "Cantor." ||
  m.toString.startsWith "Erdos406Lab.Pressure." || m == `Contracts || m == `Maximum || m == `Readback || m == `Spacing || m == `SpacingTable || m == `SpacingResult || m == `CombinedBound || m == `Boundary || m == `Strict

partial def closure (env : Environment) (roots : Array Name) (projectOnly : Bool := false) : IO Table := do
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
      let mut visit := !projectOnly
      if let some i := env.getModuleIdxFor? next then
        if localModule env.header.moduleNames[i.toNat]! then visit := true
      if visit then
        for k in ← outgoing c do
          if !(found.contains k) then queue := queue.push k
  return found

/-- Check the advertised route from an external statement down to its proof inputs. -/
def linkage (env : Environment) : IO Unit := do
  let requests : List (Name × List Name) := [
    (`Maximum.sharp, [`Erdos406Lab.Pressure.unique_distance_rate,`TritCantor.Normalized.prefactor,`TritCantor.Paired.coupled,`TritCantor.Extra.count,`TritCantor.odd_dimension,`TritCantor.Growth.dimension,`TritCantor.exact_dimension,`TritCantor.level_bound,`Erdos406Lab.Pressure.sharp_odds,`TritCantor.marking]),
    (`VIIInterval.ordinary, [`VIIInterval.natural,`VIIInterval.interval,`VIIInterval.separation,`Nat.digits,`TritCantor.digit_bridge,`TritCantor.Blocks.visit,`TritCantor.Spacing.gap,`TritCantor.Spacing.exhaust,`TritCantor.Spacing.strip,`TritCantor.Spacing.certified,`TritCantor.Spacing.expected,`TritCantor.Spacing.checked,`TritCantor.Spacing.test_sound,`TritCantor.Spacing.glue,`TritCantor.Spacing.power_spec,`TritCantor.Spacing.sparse_mem,`TritCantor.Spacing.total_eq,`TritCantor.Blocks.below,`TritCantor.Blocks.forced,`TritCantor.Blocks.recurrence,`TritCantor.Blocks.table,`TritCantor.four_injective,`TritCantor.Orbit.even]),
    (`VIIInterval.boundary, [`TritCantor.Spacing.test_sound,`TritCantor.Spacing.power_spec]),
    (`VIIInterval.achieved, [`VIIInterval.ordinary]),
    (`Readback.largeInterval, [`VIIProbes.refined,`TritCantor.digit_bridge]),
    (`Readback.sixPowers, [`Readback.six,`VIIProbes.orbitExact,`VIIProbes.digits]),
    (`CombinedBound.digits, [`CombinedBound.adic,`TritCantor.digit_bridge,`Nat.digits,`VIIInterval.separation,`TritCantor.Spacing.exhaust,`TritCantor.Spacing.certified,`VIIProbes.orbitSpecial,`TritCantor.Blocks.rounded]),
    (`Boundary.cannot, [`TritCantor.Blocks.visit,`TritCantor.Spacing.strip,`TritCantor.Spacing.power_spec,`Boundary.modular,`Boundary.periodic,`Boundary.power_mod,`Boundary.clears_of_clean,`Boundary.ok_of_pair,`Boundary.survives,`Boundary.last,`Boundary.live,`Boundary.ok,`Boundary.clears,`TritCantor.pre_succ]),
    (`Strict.digits, [`Strict.interval,`Strict.gap,`Boundary.cannot,`Boundary.last,`VIIInterval.separation,`TritCantor.Spacing.certified,`TritCantor.Blocks.spacing,`Nat.digits,`TritCantor.digit_bridge]),
    (`VIIProbes.explicitConstant, [`TritCantor.Normalized.prefactor,`TritCantor.Normalized.promote,`TritCantor.Normalized.sharper,
      `TritCantor.Normalized.floor_bound,`TritCantor.Normalized.ceiling_bound,`TritCantor.Paired.two_step,
      `TritCantor.Paired.double_growth,`TritCantor.Extra.count,`TritCantor.level_bound]),
    (`VIIProbes.separatedScales, [`TritCantor.Residues.scales,`TritCantor.Residues.classes,`TritCantor.Residues.mult,
      `TritCantor.Orbit.inj,`TritCantor.Orbit.start_prefix,`TritCantor.Normalized.prefactor,
      `TritCantor.four_dist]),
    (`VIIProbes.separatedInterval, [`TritCantor.Residues.interval,`TritCantor.Residues.scales,`TritCantor.Residues.classes,
      `TritCantor.Extra.padded,`TritCantor.Paired.coupled]),
    (`VIIProbes.separatedPowers, [`TritCantor.Residues.scales,`TritCantor.Orbit.even,`TritCantor.Normalized.sharper,
      `TritCantor.digit_bridge]),
    (`VIIProbes.timeRectangle, [`TritCantor.Residues.rectangle,`TritCantor.Residues.same_time,`TritCantor.Residues.corner,
      `TritCantor.Residues.agrees,`TritCantor.forced_equal,`TritCantor.four_dist]),
    (`VIIProbes.residueProduct, [`TritCantor.Residues.product_bound,`TritCantor.Residues.pack,`TritCantor.Residues.rectangle,
      `TritCantor.Residues.clean_count,`TritCantor.span_of_prefix,`TritCantor.marking]),
    (`VIIProbes.singleClass, [`TritCantor.Residues.single_class,`TritCantor.Residues.product_bound,`TritCantor.Residues.corner]),
    (`VIIProbes.refined, [`TritCantor.Residues.fibers,`TritCantor.Residues.pack,`TritCantor.Residues.classes,
      `TritCantor.Residues.agrees,`TritCantor.Normalized.prefactor,`TritCantor.Orbit.inj]),
    (`VIIProbes.sixResidues, [`TritCantor.Extra.root5,`TritCantor.Residues.fibers,`TritCantor.Residues.pack,
      `TritCantor.Residues.agrees,`TritCantor.Normalized.sharper,`TritCantor.Paired.coupled,
      `TritCantor.Extra.padded,`TritCantor.digit_bridge]),
    (`VIIProbes.thirdDistance, [`TritCantor.Extra.count,`TritCantor.Extra.place,`TritCantor.Extra.padded,
      `TritCantor.Extra.shift,`TritCantor.Extra.pair_prod,`TritCantor.Extra.total,
      `TritCantor.Extra.fork,`TritCantor.Extra.allowed,`Erdos406Lab.Pressure.bound_tree]),
    (`VIIProbes.repeatedLevel, [`TritCantor.Extra.repeated,`TritCantor.Extra.few,`TritCantor.Extra.reused_growth,
      `TritCantor.Extra.growth,`TritCantor.Extra.count,`TritCantor.Paired.coupled,
      `TritCantor.Paired.distinct_growth,`TritCantor.Paired.double,`TritCantor.marking]),
    (`VIIProbes.bounds56, [`TritCantor.Extra.sharp_growth,`TritCantor.Extra.affine,`TritCantor.Extra.higher,
      `TritCantor.Extra.reused_growth,`TritCantor.Extra.fork,`TritCantor.Paired.coupled,
      `TritCantor.level_bound,`TritCantor.trident_growth]),
    (`VIIProbes.exactFifth, [`TritCantor.Extra.exact_visits,`TritCantor.Extra.decimal4,`TritCantor.Extra.root4,
      `TritCantor.Extra.count,`TritCantor.Extra.repeated,`TritCantor.Extra.sharp_growth,
      `TritCantor.visits_lower,`TritCantor.odd_dimension,`TritCantor.haus_pack]),
    (`VIIProbes.exactSixth, [`TritCantor.Extra.exact_visits,`TritCantor.Extra.decimal5,`TritCantor.Extra.root5,
      `TritCantor.Extra.padded,`TritCantor.Extra.growth,`TritCantor.Extra.sharp_growth,
      `TritCantor.visits_lower,`TritCantor.odd_dimension,`TritCantor.haus_pack]),
    (`VIIProbes.multiScales, [`TritCantor.Prescribed.scales,`TritCantor.Prescribed.fixed,`TritCantor.Prescribed.to_form,
      `TritCantor.Orbit.inj,`TritCantor.Orbit.start_prefix,`TritCantor.Paired.four_growth,
      `TritCantor.Extra.sharp_growth]),
    (`VIIProbes.multiShifts, [`TritCantor.Prescribed.uniform,`TritCantor.Prescribed.scales,`TritCantor.Orbit.even,
      `TritCantor.Extra.count,`TritCantor.Paired.coupled]),
    (`VIIProbes.multiPowers, [`TritCantor.Prescribed.uniform,`TritCantor.Prescribed.fixed,`TritCantor.digit_bridge,
      `TritCantor.Orbit.inj,`TritCantor.Paired.double_growth,`TritCantor.Extra.growth]),
    (`VIIProbes.multiDyadic, [`TritCantor.Prescribed.dyadic,`TritCantor.Prescribed.reduce_times,`TritCantor.Prescribed.fixed,
      `TritCantor.Orbit.pull,`TritCantor.Extra.few,`TritCantor.Paired.four_growth]),
    (`VIIProbes.coupling, [`TritCantor.Paired.coupled,`TritCantor.Delay.mixed_fixes,`TritCantor.Delay.digit_ne,
      `TritCantor.Delay.below_zero,`TritCantor.forced_equal]),
    (`VIIProbes.cubic, [`TritCantor.Paired.cubic,`TritCantor.Paired.decimal,`TritCantor.Paired.bound,
      `TritCantor.decimal_step]),
    (`VIIProbes.fourBound, [`TritCantor.Paired.affine_four,`TritCantor.Paired.four_growth,`TritCantor.Paired.arrange,
      `TritCantor.Paired.two_pairs,`TritCantor.Paired.coupled,`TritCantor.Paired.weight_growth,
      `TritCantor.Paired.double_growth,`TritCantor.Paired.pair_two,`TritCantor.Paired.single,
      `TritCantor.Paired.double,`TritCantor.Paired.two_step,`TritCantor.Paired.distinct_growth,
      `TritCantor.Paired.no_both,`TritCantor.trident_growth,`TritCantor.level_bound]),
    (`VIIProbes.exactFourth, [`TritCantor.Paired.visits_four,`TritCantor.Paired.four_growth,`TritCantor.Paired.coupled,
      `TritCantor.Paired.double,`TritCantor.Paired.pair_two,`TritCantor.visits_lower,
      `TritCantor.odd_dimension,`TritCantor.haus_pack]),
    (`VIIProbes.shortExample, [`TritCantor.Thirteen.dimensions,`TritCantor.Thirteen.growth,`TritCantor.Thirteen.thick,
      `TritCantor.Thirteen.left,`TritCantor.Thirteen.right,`TritCantor.Thirteen.lower,
      `TritCantor.Blocks.clean_mul,`TritCantor.Paired.double_growth,`TritCantor.exact_dimension]),
    (`VIIProbes.fourScales, [`TritCantor.Quartets.scales,`TritCantor.Quartets.enters,`TritCantor.Quartets.fixed,
      `TritCantor.Orbit.inj,`TritCantor.Orbit.start_prefix,`TritCantor.Paired.four_growth]),
    (`VIIProbes.fourShifts, [`TritCantor.Quartets.uniform,`TritCantor.Paired.decimal,`TritCantor.Paired.arrange,
      `TritCantor.Paired.double_growth,`TritCantor.Paired.distinct_growth]),
    (`VIIProbes.fourPowers, [`TritCantor.Quartets.uniform,`TritCantor.Orbit.even,`TritCantor.digit_bridge,
      `TritCantor.Paired.two_step,`TritCantor.Paired.pair_two]),
    (`VIIProbes.fourDyadic, [`TritCantor.Quartets.dyadic_pack,`TritCantor.Quartets.sampled,`TritCantor.Orbit.pull,
      `TritCantor.Paired.four_growth]),
    (`VIIProbes.maximum, [`TritCantor.main_result, `TritCantor.marking, `TritCantor.block_pair,
      `TritCantor.path_half, `Erdos406Lab.Pressure.distance_bound, `Erdos406Lab.Pressure.sharp_odds,
      `TritCantor.countable_cost, `TritCantor.global_measure_le, `TritCantor.exact_dimension]),
    (`VIIProbes.affine, [`TritCantor.affine_dimension, `TritCantor.triple_upper,
      `TritCantor.three_forms, `TritCantor.both_triple, `TritCantor.block_pair]),
    (`VIIProbes.triples, [`TritCantor.starts_bound, `TritCantor.digit_bridge, `Nat.digits,
      `TritCantor.four_lte, `TritCantor.period_injection, `TritCantor.triple_upper]),
    (`VIIProbes.patterns, [`TritCantor.template_bound,`TritCantor.arbitrary_family,
      `TritCantor.binary_leaves, `TritCantor.template_boxes]),
    (`VIIProbes.threeVisits, [`TritCantor.visits_three,`TritCantor.pack_three,
      `TritCantor.visits_lower,`TritCantor.odd_visits]),
    (`VIIProbes.estimate, [`TritCantor.rate_excess,`TritCantor.root_gap]),
    (`VIIProbes.limiting, [`TritCantor.even_dimension,`TritCantor.exceptional_visits]),
    (`VIIProbes.ratios, [`TritCantor.power_ratio,`TritCantor.no_quotient]),
    (`VIIProbes.progression, [`TritCantor.no_nonzero,`TritCantor.hit_even]),

    (`VIIProbes.complement, [`TritCantor.ones_eq,`TritCantor.ones_pre,`TritCantor.clean_reflect]),
    (`VIIProbes.signed, [`TritCantor.signed_bound,`TritCantor.orient_triple,`TritCantor.three_assouad]),
    (`VIIProbes.units, [`TritCantor.complement_witness,`TritCantor.unrestricted_bound,
      `TritCantor.opposite_zero,`TritCantor.maximum_three]),
    (`VIIProbes.infinite, [`TritCantor.infinite_affine,`TritCantor.directions_infinite,
      `TritCantor.directions_growth,`TritCantor.rate_excess]),
    (`VIIProbes.infiniteAttained, [`TritCantor.infinite_slopes,`TritCantor.even_example,
      `TritCantor.infinite_sharp]),
    (`VIIProbes.calibrated, [`TritCantor.precise_root,`TritCantor.decimal_step,`TritCantor.exponent_bracket]),
    (`VIIProbes.rounded, [`TritCantor.starts_bound,`TritCantor.exponent_bracket,`TritCantor.rounded_starts]),
    (`VIIProbes.margin, [`TritCantor.Saving.improved_exponent,`TritCantor.exponent_bracket]),
    (`VIIProbes.offRatio, [`TritCantor.Saving.deficit,`TritCantor.Saving.bumped_sum,
      `TritCantor.Saving.occupancy,`TritCantor.Saving.half_total,`TritCantor.Saving.balance,
      `TritCantor.Saving.make_bad,`TritCantor.Saving.mult_change,`TritCantor.Saving.weighted_embedding,
      `TritCantor.Saving.one_site,`TritCantor.Saving.exp_average,`TritCantor.Saving.saved_pairs,
      `Erdos406Lab.Pressure.Cover.double_cover_directed]),
    (`VIIProbes.strictDim, [`TritCantor.block_pair,`TritCantor.marking,
      `TritCantor.Saving.saved_single,`TritCantor.Saving.improved_exponent,`TritCantor.Growth.assouad]),
    (`VIIProbes.strictFinite, [`TritCantor.Saving.triple_strict,`TritCantor.half_bound,
      `TritCantor.Saving.saved_single,`TritCantor.period_injection,`TritCantor.digit_bridge]),
    (`VIIProbes.strictStarts, [`TritCantor.Saving.starts_strict,`TritCantor.Saving.improved_exponent]),
    (`VIIProbes.knownShifts, [`TritCantor.Saving.rounded_strict,`TritCantor.digit_bridge]),
    (`VIIProbes.signedException, [`TritCantor.Delay.isolation,`TritCantor.Delay.system_exists,`TritCantor.Delay.choose_base,
      `TritCantor.Delay.Valid.growth,`TritCantor.Saving.triple_strict]),
    (`VIIProbes.powerAffine, [`TritCantor.Delay.power_dimension,`TritCantor.Delay.all_powers,`TritCantor.Delay.no_anchor,
      `TritCantor.power_ratio]),
    (`VIIProbes.pricedTree, [`TritCantor.Delay.Valid.sample,`TritCantor.Delay.Valid.first_sum,`TritCantor.Delay.Valid.second_sum,
      `TritCantor.Delay.mass,`TritCantor.Delay.pair_check,`TritCantor.Delay.single_check,
      `TritCantor.Delay.Valid.both,`TritCantor.Delay.Valid.congruent,`TritCantor.Delay.Valid.before,
      `TritCantor.Delay.Valid.coincide,`TritCantor.Delay.Valid.after,`TritCantor.Delay.Valid.lock,
      `TritCantor.Delay.Valid.predict,`TritCantor.Delay.Valid.tied,`TritCantor.Delay.Valid.total_charge,
      `TritCantor.Delay.Valid.record_sum,`TritCantor.Delay.both_prices]),
    (`VIIProbes.powerScales, [`TritCantor.Delay.all_intervals,`TritCantor.Delay.even_bound,`TritCantor.Delay.Valid.growth,
      `TritCantor.Saving.saved_single,`TritCantor.period_injection,`TritCantor.digit_bridge]),
    (`VIIProbes.allShifts, [`TritCantor.Delay.strict_count,`TritCantor.power_ratio,`TritCantor.Delay.Valid.sample,
      `TritCantor.Delay.pair_check,`TritCantor.Delay.Valid.tied,`TritCantor.Delay.Valid.lock,
      `TritCantor.Delay.choose_base,`TritCantor.Saving.mean_bound,`TritCantor.Saving.improved_exponent,
      `TritCantor.digit_bridge,`TritCantor.period_injection]),
    (`VIIProbes.extraGap, [`TritCantor.Delay.parallel,`TritCantor.Delay.shifted_zero,
      `TritCantor.Delay.mixed_fixes]),
    (`VIIProbes.fourForms, [`TritCantor.Delay.High.rectangle,`TritCantor.Delay.High.no_wider,
      `TritCantor.Delay.High.exclude,`TritCantor.Delay.extra_level,`TritCantor.Delay.isolation,
      `TritCantor.Saving.two_levels]),
    (`VIIProbes.fourth, [`TritCantor.Delay.family_four,`TritCantor.Delay.fourth_pack,
      `TritCantor.visits_three,`TritCantor.Delay.High.rectangle,`TritCantor.Delay.pair_check,
      `TritCantor.Delay.Valid.tied,`TritCantor.Saving.occupancy,`TritCantor.exponent_bracket]),
    (`VIIProbes.orbitScales, [`TritCantor.Orbit.scales,`TritCantor.Orbit.start_prefix,
      `TritCantor.Orbit.different,`TritCantor.Orbit.even,`TritCantor.four_injective]),
    (`VIIProbes.multipliers, [`TritCantor.Orbit.uniform,`TritCantor.Orbit.inj,`TritCantor.leading_unit,
      `TritCantor.Delay.Valid.sample,`TritCantor.power_ratio,`TritCantor.Saving.improved_exponent]),
    (`VIIProbes.dyadic, [`TritCantor.Orbit.dyadic_pack,`TritCantor.Orbit.pull,`TritCantor.Orbit.sampled,
      `TritCantor.Delay.all_powers,`TritCantor.visits_three]),
    (`VIIProbes.sextic, [`TritCantor.Blocks.rate,`TritCantor.Blocks.exponent_bracket,`TritCantor.Blocks.unique]),
    (`VIIProbes.component, [`TritCantor.Blocks.dimensions,`TritCantor.Blocks.interval,`TritCantor.exact_dimension,
      `TritCantor.Blocks.bounds,`TritCantor.Blocks.recurrence,`TritCantor.Blocks.within,`TritCantor.Blocks.table]),
    (`VIIProbes.recurrence, [`TritCantor.Blocks.split,`TritCantor.Blocks.alternatives,`TritCantor.Blocks.right_pre]),
    (`VIIProbes.orbitSpacing, [`TritCantor.Blocks.residue,`TritCantor.Blocks.forced,`TritCantor.four_dist]),
    (`VIIProbes.orbitExact, [`TritCantor.Orbit.inj,`TritCantor.Blocks.below,`TritCantor.Blocks.tail]),
    (`VIIProbes.orbitSpecial, [`TritCantor.Blocks.rounded,`TritCantor.Blocks.residue,`TritCantor.Blocks.absorb]),
    (`VIIProbes.multiple, [`TritCantor.Blocks.spacing,`TritCantor.Blocks.visit,`TritCantor.digit_bridge]),
    (`VIIProbes.special, [`TritCantor.Blocks.exact_count,`TritCantor.Blocks.exponent_bracket,
      `TritCantor.Blocks.absorb,`TritCantor.Blocks.table,`TritCantor.digit_bridge,`TritCantor.Orbit.inj])]
  for (root, needed) in requests do
    let reachable ← closure env #[root] true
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
    throw <| IO.userError s!"unexpected inventory {seenAxioms} {seenPrimitives}"
  IO.println s!"CLOSURE {t.size} kernel inputs {core.size} axioms {seenAxioms} primitives {seenPrimitives}"
  let empty ← mkEmptyEnvironment 0
  unless empty.header.trustLevel == 0 do throw <| IO.userError "nonzero trust"
  let rebuilt ← Environment.replay core empty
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
    if localModule m then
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
          let status := if c.isUnsafe then "unsafe" else "partial"
          IO.println s!"COMPILER {m} {c.name} {status}"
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
