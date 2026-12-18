import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
Geometric trials in a variable state. Distances are integers even when
thresholds and state parameters are real. Rounding at the left endpoint
preserves both exact band membership and the branching bound.
-/

namespace Ternary.Adaptive

noncomputable def edge {S : Type*} (a : S → ℝ) (r : ℝ) (s : S) (j : ℕ) : ℕ :=
  ⌈a s * r ^ j⌉₊

variable {S : Type*} {a : S → ℝ} {r : ℝ}

theorem edge_zero (s : S) : edge a r s 0 = ⌈a s⌉₊ := by
  simp [edge]

theorem edge_pos (ha : ∀ s, 0 < a s) (r : ℝ) (s : S) : 0 < edge a r s 0 := by
  rw [edge_zero, Nat.ceil_pos]
  exact ha s

theorem edge_mono (ha : ∀ s, 0 < a s) (hr : 1 < r) (s : S) :
    Monotone (edge a r s) := by
  intro i j hij
  exact Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le hij) (ha s).le)

theorem edge_iff (s : S) (j d : ℕ) :
    (edge a r s j ≤ d ∧ d < edge a r s (j+1)) ↔
    (a s * r ^ j ≤ (d:ℝ) ∧ (d:ℝ) < a s * r ^ (j+1)) :=
  and_congr Nat.ceil_le Nat.lt_ceil

theorem edge_cover (ha : ∀ s, 0 < a s) (hr : 1 < r) (s : S) (d : ℕ)
    (hd : edge a r s 0 ≤ d) :
    ∃ j, edge a r s j ≤ d ∧ d < edge a r s (j+1) := by
  rw [edge_zero, Nat.ceil_le] at hd
  have h : 1 ≤ (d:ℝ) / a s := (le_div_iff₀ (ha s)).mpr (by simpa using hd)
  obtain ⟨j, hi, hj⟩ := exists_nat_pow_near h hr
  apply Exists.intro j
  rw [edge_iff, mul_comm (a s), mul_comm (a s)]
  exact ⟨(le_div_iff₀ (ha s)).mp hi, (div_lt_iff₀ (ha s)).mp hj⟩

theorem edge_reset {s t : S} {j C : ℕ} (h : a t ≤ C * (a s * r ^ j)) :
    edge a r t 0 ≤ C * edge a r s j := by
  rw [edge_zero, Nat.ceil_le, Nat.cast_mul]
  exact h.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _))

end Ternary.Adaptive
