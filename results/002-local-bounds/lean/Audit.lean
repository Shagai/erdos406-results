import LocalBounds
import Manuscript
import Lean

/-!
The named roots expose the mathematical assumptions. The final command separately
scans every declaration, including helpers, in the imported project modules.
`audit.py` can prepend the generated proof modules for the longer audits.
-/
open Lean LocalBounds

set_option maxHeartbeats 50000000
set_option maxRecDepth 16384

-- Freeze the exact computations and the connection to the digit predicate.
example : ShortOK ↔ check ⟨11, 125000, 3⟩ shortTable = true := Iff.rfl
example : LongOK ↔ check ⟨14, 4782969, 4⟩ longTable = true := Iff.rfl
example (u a W L n : Nat) :
    n ∈ hits u a W L ↔ (a ≤ n ∧ n < a+W) ∧ ∀ j < L, u * 2^n / 3^j % 3 ≤ 1 :=
  mem_hits_digits
example (u : Adic) (v a W L n : Nat) (hv : u.Order v) :
    n ∈ u.passing v a W L ↔ (a ≤ n ∧ n < a+W) ∧
      ∀ j < L, u.res (v+j+1) * 2^n / 3^(v+j) % 3 ≤ 1 :=
  Adic.mem_passing hv

#check theorem_one
#check ordinary_corollary
#check Sharp.nonzero
#check minimal_small
#check minimal_short
#check minimal_long
#check long_lower
#check check_sound
#print axioms theorem_one
#print axioms ordinary_corollary
#print axioms Sharp.nonzero
#print axioms check_sound
#print axioms mem_hits_digits
#print axioms Adic.mem_passing
#print axioms tail_small
#print axioms tail_short
#print axioms tail_long_five
#print axioms tail_long_four
#print axioms witness_three
#print axioms witness_four
#print axioms witness_five
#print axioms witness_small
#print axioms witness_short
#print axioms minimal_small
#print axioms minimal_short
#print axioms minimal_long
#print axioms long_lower
#print axioms original_three
#print axioms Kernel.conclude
#print axioms Kernel.single
#check Certificates.short_census
#check Certificates.long_census
#check Certificates.ExactPage.offsets
#check Certificates.ExactSeries.at_depth
#print axioms Certificates.small_census
#print axioms Certificates.short_census
#print axioms Certificates.long_census
#print axioms Certificates.ExactPage.offsets
#print axioms Certificates.ExactSeries.at_depth
#print axioms Certificates.small_counts
#print axioms Certificates.short_counts
#print axioms Certificates.long_counts
#print axioms Certificates.small_carries
#print axioms Certificates.short_carries
#print axioms Certificates.long_carries
#print axioms Certificates.blocked_sound

#check Manuscript.span_criterion
#check Manuscript.live_parent
#check Manuscript.equal_histories
#check Manuscript.small_initial
#check Manuscript.short_initial
#check Manuscript.long_initial
#check Manuscript.label_bijection
#check Manuscript.label_parent
#check Manuscript.multiplier_digits
#check Manuscript.exponent_digits
#check Manuscript.short_labels
#check Manuscript.long_labels
#check Adic.all_ordinary
#check Sharp.all_digits
#check Certificates.terminal_realizations
#print axioms Manuscript.span_criterion
#print axioms Manuscript.live_parent
#print axioms Manuscript.equal_histories
#print axioms Manuscript.small_initial
#print axioms Manuscript.short_initial
#print axioms Manuscript.long_initial
#print axioms Manuscript.exact_order
#print axioms Manuscript.valuation
#print axioms Manuscript.code_unique
#print axioms Manuscript.code_exists
#print axioms Manuscript.label_bijection
#print axioms Manuscript.label_parent
#print axioms Manuscript.live_equiv
#print axioms Manuscript.multiplier_digits
#print axioms Manuscript.two_choices
#print axioms Manuscript.exponent_digits
#print axioms Manuscript.coverage_total
#print axioms Manuscript.word_sizes
#print axioms Manuscript.lift_size
#print axioms Manuscript.init_size
#print axioms Manuscript.top_size
#print axioms Manuscript.short_labels
#print axioms Manuscript.long_labels
#print axioms Adic.all_ordinary
#print axioms Sharp.all_digits
#print axioms Sharp.higher
#print axioms Certificates.terminal_realizations
#print axioms Certificates.shifted_carry

run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut thms := 0
  let mut modules := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless [`LocalBounds, `Manuscript, `KernelSmall, `KernelShort, `KernelLong, `VerifiedSmall,
        `VerifiedShort, `VerifiedLong, `Certificates, `Wide, `KernelWide, `Conclusions, `VerifiedWide].any (·.isPrefixOf m) do continue
    modules := modules + 1
    for name in env.header.moduleData[i]!.constNames do
      let some c := env.find? name | throwError "missing declaration {name}"
      if let .axiomInfo _ := c then throwError "project axiom {name}"
      if c.isUnsafe then throwError "unsafe project declaration {name}"
      roots := roots.push name
      if let .thmInfo _ := c then thms := thms + 1
  for name in [``theorem_one, ``ordinary_corollary, ``check_sound, ``Adic.mem_passing,
      ``long_lower, ``Kernel.conclude, ``Certificates.long_census,
      ``Manuscript.exponent_digits, ``Manuscript.long_labels, ``Sharp.all_digits,
      ``Manuscript.equal_histories, ``Manuscript.span_criterion, ``Manuscript.long_initial] do
    unless roots.contains name do throwError "root was skipped: {name}"
  let (_, s) ← ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  for name in s.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains name do
      throwError "unapproved axiom {name}"
  IO.println s!"PASS {modules} modules, {thms} theorems, {roots.size} declarations"
  IO.println s!"Transitive axioms {s.axioms}"
