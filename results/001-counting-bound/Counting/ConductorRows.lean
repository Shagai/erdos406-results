import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Erdos406.CountAudit

/-- An exact partition of a full row into the three residue classes. -/
theorem ternary_rows (F : ℕ → ℝ) (q : ℕ) :
    (∑ j ∈ Finset.range (3*q), F j) =
    ∑ i ∈ Finset.range q, (F (3*i) + F (3*i+1) + F (3*i+2)) := by
  induction q with
  | zero => simp
  | succ k ih =>
    simp only [Nat.mul_succ, Finset.sum_range_succ]
    rw [ih]
    ring

/-- If the primitive-frequency rows at each scale have mass at most
C*a^(r+1), and the multiples of three descend exactly, the total mass
at scale r is at most C*a^(r+1)/(a-1). Apply with a=3S and C including
the two weight ratios and L^(h-r). The zero-frequency is set to zero. -/
theorem bound_after_conductor_sum (F : ℕ → ℕ → ℝ) (a C : ℝ) (ha : 1<a) (hC : 0≤C)
    (hz : F 0 0=0)
    (hd : ∀ r i, F (r+1) (3*i)=F r i)
    (hp : ∀ r,
      (∑ i ∈ Finset.range (3^r), (F (r+1) (3*i+1)+F (r+1) (3*i+2))) ≤ C*a^(r+1))
    (r : ℕ) :
    (∑ j ∈ Finset.range (3^r), F r j) ≤ C*a^(r+1)/(a-1) := by
  induction r with
  | zero =>
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, hz, zero_add, pow_one]
    exact div_nonneg (mul_nonneg hC (le_of_lt (lt_trans zero_lt_one ha))) (sub_nonneg.mpr ha.le)
  | succ r ih =>
    have hpow : (3:ℕ)^(r+1) = 3*3^r := by rw [pow_succ, Nat.mul_comm]
    rw [hpow, ternary_rows]
    simp_rw [hd r, add_assoc, Finset.sum_add_distrib]
    have h := add_le_add ih (hp r)
    rw [Finset.sum_add_distrib] at h
    refine h.trans ?_
    have hpos : 0 < a-1 := sub_pos.mpr ha
    apply le_of_eq
    field_simp
    rw [← Nat.add_assoc r 1 1, pow_succ a (r+1)]
    ring

#print axioms ternary_rows
#print axioms bound_after_conductor_sum

end Erdos406.CountAudit
