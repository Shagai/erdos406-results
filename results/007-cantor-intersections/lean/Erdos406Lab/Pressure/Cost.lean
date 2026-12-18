import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Scalar branch weights for forbidden differences. An offset with index j+1 is
selected exactly when earlier letters have not blocked its current translate.
The bound depends only on the number of offsets. No probability measure is used.
-/

namespace Erdos406Lab.Pressure

open Finset

/-- There are k+1 offsets. The parameter R is the proposed exponential rate. -/
structure Rate (k : ℕ) (x y R : ℝ) : Prop where
  x_pos : 0 < x
  y_pos : 0 < y
  large : 1 + x < R
  eq : (R - 1 - x) * (R - 1 - y) * R ^ k = x * y

namespace Rate

variable {k : ℕ} {x y R : ℝ}

/-- The potential is scaled by R−1 to avoid a denominator. -/
noncomputable def potential (x R : ℝ) (j : ℕ) := x + R ^ j * (R - 1 - x)

noncomputable def cost (x R : ℝ) (j : ℕ) :=
  potential x R (j + 1) / potential x R j

theorem gt_one (h : Rate k x y R) : 1 < R := by
  linarith only [h.large, h.x_pos]

theorem pos (h : Rate k x y R) : 0 < R := lt_trans zero_lt_one h.gt_one

theorem potential_pos (h : Rate k x y R) (j : ℕ) : 0 < potential x R j :=
  add_pos h.x_pos (mul_pos (pow_pos h.pos _) (by linarith only [h.large]))

theorem potential_rec (x R : ℝ) (j : ℕ) :
    potential x R (j + 1) = R * potential x R j - x * (R - 1) := by
  unfold potential
  rw [pow_succ]
  ring

theorem cost_mul (h : Rate k x y R) (j : ℕ) :
    cost x R j * potential x R j = potential x R (j + 1) :=
  div_mul_cancel₀ _ (h.potential_pos j).ne'

theorem cost_zero (h : Rate k x y R) : cost x R 0 = R - x := by
  apply (div_eq_iff (h.potential_pos 0).ne').mpr
  simp only [potential, pow_zero, pow_one, zero_add]
  ring

theorem cost_last (h : Rate k x y R) : cost x R k = 1 + y := by
  apply (div_eq_iff (h.potential_pos k).ne').mpr
  unfold potential
  rw [pow_succ]
  linarith only [h.eq]

theorem cost_gt (h : Rate k x y R) (j : ℕ) : 1 < cost x R j := by
  apply (lt_div_iff (h.potential_pos j)).mpr
  unfold potential
  rw [pow_succ]
  have hp := mul_pos (mul_pos (pow_pos h.pos j) (sub_pos.mpr h.gt_one))
    (show 0 < R - 1 - x by linarith only [h.large])
  linarith only [hp]

theorem cost_pos (h : Rate k x y R) (j : ℕ) : 0 < cost x R j :=
  lt_trans zero_lt_one (h.cost_gt j)

theorem cost_lt (h : Rate k x y R) (j : ℕ) : cost x R j < R := by
  apply (div_lt_iff (h.potential_pos j)).mpr
  rw [potential_rec]
  exact sub_lt_self _ (mul_pos h.x_pos (sub_pos.mpr h.gt_one))

theorem cost_rec (h : Rate k x y R) (j : ℕ) :
    (cost x R (j + 1) - 1) * cost x R j = R * (cost x R j - 1) := by
  apply mul_right_cancel₀ (h.potential_pos j).ne'
  rw [mul_assoc, h.cost_mul, sub_mul, h.cost_mul, one_mul,
    mul_assoc, sub_mul, h.cost_mul, one_mul]
  linarith only [potential_rec x R j, potential_rec x R (j+1)]

theorem cost_step (h : Rate k x y R) (j : ℕ) : cost x R j < cost x R (j + 1) := by
  have hp := mul_pos (sub_pos.mpr (h.cost_lt j)) (sub_pos.mpr (h.cost_gt j))
  apply lt_of_mul_lt_mul_right _ (h.cost_pos j).le
  linarith only [hp, h.cost_rec j]

/-- The test for offset zero is always true. The sequence b records the
tests for the remaining offsets in increasing order. -/
noncomputable def den (x R : ℝ) (b : ℕ → Bool) (j : ℕ) :=
  ∏ t ∈ range j, if b t then cost x R t else 1

noncomputable def num (x R : ℝ) (b : ℕ → Bool) (j : ℕ) :=
  cost x R 0 * ∏ t ∈ range j, if b t then cost x R (t + 1) else 1

theorem branch_invariant (h : Rate k x y R) (b : ℕ → Bool) (j : ℕ) :
    0 < den x R b j ∧ 0 < num x R b j ∧
    num x R b j ≤ cost x R j * den x R b j ∧
    x + num x R b j ≤ R * den x R b j := by
  induction j with
  | zero =>
    simp only [den, num, range_zero, prod_empty, mul_one]
    exact ⟨zero_lt_one, h.cost_pos 0, le_rfl, by rw [h.cost_zero]; linarith⟩
  | succ j ih =>
    obtain ⟨hd, hn, hu, hr⟩ := ih
    have hd' : den x R b (j+1) = den x R b j * (if b j then cost x R j else 1) :=
      prod_range_succ _ _
    have hn' : num x R b (j+1) = num x R b j * (if b j then cost x R (j+1) else 1) := by
      rw [num, prod_range_succ, num, mul_assoc]
    rw [hd', hn']
    cases b j
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      exact ⟨hd, hn, hu.trans (mul_le_mul_of_nonneg_right (h.cost_step j).le hd.le), hr⟩
    · simp only [↓reduceIte]
      refine ⟨mul_pos hd (h.cost_pos j), mul_pos hn (h.cost_pos (j+1)), ?_, ?_⟩
      · rw [mul_comm (num _ _ _ _), mul_comm (den _ _ _ _)]
        exact mul_le_mul_of_nonneg_left hu (h.cost_pos _).le
      · have hstep := mul_le_mul_of_nonneg_left hu (sub_pos.mpr (h.cost_gt (j+1))).le
        have heq := congrArg (fun a => a * den x R b j) (h.cost_rec j)
        dsimp only at heq
        linarith only [hstep, heq, hr]

theorem branch_sum (h : Rate k x y R) (b : ℕ → Bool) :
    num x R b k / den x R b k + x / den x R b k ≤ R := by
  obtain ⟨hd, _, _, ht⟩ := h.branch_invariant b k
  rw [← add_div, add_comm]
  exact (div_le_iff₀ hd).mpr ht

theorem zero_branch (h : Rate k x y R) (b : ℕ → Bool) :
    num x R b k / den x R b k ≤ 1 + y := by
  obtain ⟨hd, _, ht, _⟩ := h.branch_invariant b k
  rw [h.cost_last] at ht
  exact (div_le_iff₀ hd).mpr ht

end Rate
end Erdos406Lab.Pressure
