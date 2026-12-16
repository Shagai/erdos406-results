import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # The exponent in the uniform counting bound

The strict numerical inequalities below are rational comparisons in Lean.
For the three logarithms near 1, the error of each finite Taylor sum is
bounded by mathlib's real logarithm remainder theorem.
-/

namespace Erdos406.Counting

noncomputable section

def L : ℝ := (318810 / 100000) / 4
def S : ℝ := (648316 / 1000000)
def delta : ℝ := Real.log (L / S) / Real.log 3
def gamma : ℝ := L ^ (1 / (1 - delta))
def D : ℝ := 9 * gamma
def beta : ℝ := Real.log (4 * gamma) / Real.log D

theorem L_pos : 0 < L := by norm_num [L]
theorem S_pos : 0 < S := by norm_num [S]
theorem gamma_pos : 0 < gamma := Real.rpow_pos_of_pos L_pos _
theorem D_pos : 0 < D := mul_pos (by norm_num) gamma_pos

open Finset in
private lemma log_series_bounds (x a b : ℝ) (n : ℕ) (hx : |x| < 1)
    (hl : a < -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) - |x| ^ (n + 1) / (1 - |x|))
    (hu : -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) + |x| ^ (n + 1) / (1 - |x|) < b) :
    a < Real.log (1 - x) ∧ Real.log (1 - x) < b := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp (Real.abs_log_sub_add_sum_range_le hx n)
  constructor <;> linarith

private theorem log_L_bounds :
    -(22686923306 / 100000000000) < Real.log L ∧ Real.log L < -(22686923305 / 100000000000) := by
  rw [show L = 1 - (8119 / 40000 : ℝ) by norm_num [L]]
  apply log_series_bounds _ _ _ 20 <;> norm_num [Finset.sum_range_succ, abs_div]

private theorem log_ratio_bounds :
    (20650781411 / 100000000000) < Real.log (L / S) ∧ Real.log (L / S) < (20650781413 / 100000000000) := by
  rw [show L / S = 1 - (1 - (31881 / 40000 : ℝ) / (162079 / 250000)) by norm_num [L, S]]
  apply log_series_bounds _ _ _ 20 <;> norm_num [Finset.sum_range_succ, abs_div]

private theorem log_three_quarters_bounds :
    -(28768207246 / 100000000000) < Real.log (3 / 4) ∧ Real.log (3 / 4) < -(28768207244 / 100000000000) := by
  rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num]
  apply log_series_bounds _ _ _ 20 <;> norm_num [Finset.sum_range_succ, abs_div]

private theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_nine : Real.log 9 = 2 * Real.log 3 := by
  rw [show (9 : ℝ) = 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

private theorem log_two_lower : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
  convert Real.log_two_gt_d9 using 1
  norm_num

private theorem log_two_upper : Real.log 2 < (6931471808 / 10000000000 : ℝ) := by
  convert Real.log_two_lt_d9 using 1
  norm_num

private theorem log_three_bounds :
    (10986122881 / 10000000000) < Real.log 3 ∧ Real.log 3 < (10986122892 / 10000000000) := by
  obtain ⟨hl, hu⟩ := log_three_quarters_bounds
  rw [Real.log_div (by norm_num) (by norm_num), log_four] at hl hu
  constructor <;> linarith only [hl, hu, log_two_lower, log_two_upper]

private theorem delta_precise :
    (1879715129 / 10000000000) < delta ∧ delta < (1879715132 / 10000000000) := by
  obtain ⟨hl, hu⟩ := log_ratio_bounds
  obtain ⟨h3l, h3u⟩ := log_three_bounds
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  unfold delta
  constructor
  · apply (lt_div_iff h3).2
    linarith
  · apply (div_lt_iff h3).2
    linarith

theorem delta_bounds : 0 < delta ∧ delta < 1 / 4 := by
  obtain ⟨hl, hu⟩ := delta_precise
  constructor <;> linarith

private theorem log_gamma_bounds :
    -(2793858058 / 10000000000) < Real.log gamma ∧ Real.log gamma < -(2793858055 / 10000000000) := by
  obtain ⟨hl, hu⟩ := log_L_bounds
  obtain ⟨hdl, hdu⟩ := delta_precise
  have hd : 0 < 1 - delta := by linarith
  rw [gamma, Real.log_rpow L_pos, one_div_mul_eq_div]
  constructor
  · apply (lt_div_iff hd).2
    linarith
  · apply (div_lt_iff hd).2
    linarith

theorem gamma_bounds : 2 / 3 < gamma ∧ gamma < L := by
  obtain ⟨hgl, hgu⟩ := log_gamma_bounds
  have h3l := log_three_bounds.1
  constructor
  · apply (Real.log_lt_log_iff (by norm_num) gamma_pos).1
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith only [hgl, h3l, log_two_upper]
  · apply (Real.log_lt_log_iff gamma_pos L_pos).1
    linarith only [hgu, log_L_bounds.1]

theorem D_bounds : 6 < D ∧ D < 9 := by
  obtain ⟨hl, hu⟩ := gamma_bounds
  unfold D
  norm_num [L] at hu
  constructor <;> linarith

theorem four_gamma_bounds : 1 < 4 * gamma ∧ 4 * gamma < 16 / 5 := by
  obtain ⟨hl, hu⟩ := gamma_bounds
  norm_num [L] at hu
  constructor <;> linarith

theorem beta_bounds : (57716455 / 100000000) < beta ∧ beta < (57716456 / 100000000) := by
  have hd : 0 < Real.log D := Real.log_pos (by linarith [D_bounds.1])
  unfold beta
  constructor
  · apply (lt_div_iff hd).2
    rw [D, Real.log_mul (by norm_num) gamma_pos.ne', Real.log_mul (by norm_num) gamma_pos.ne',
      log_nine, log_four]
    linarith only [log_gamma_bounds.1, log_three_bounds.2, log_two_lower]
  · apply (div_lt_iff hd).2
    rw [D, Real.log_mul (by norm_num) gamma_pos.ne', Real.log_mul (by norm_num) gamma_pos.ne',
      log_nine, log_four]
    linarith only [log_gamma_bounds.2, log_three_bounds.1, log_two_upper]

theorem nine_rpow_delta_lt_two : (9 : ℝ) ^ delta < 2 := by
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)).1
  rw [Real.log_rpow (by norm_num), log_nine]
  have ha : delta * (2 * Real.log 3) < (1 / 4) * (2 * Real.log 3) :=
    mul_lt_mul_of_pos_right delta_bounds.2 (by positivity)
  linarith only [ha, log_three_bounds.2, log_two_lower]

theorem L_mul_gamma_rpow_delta : L * gamma ^ delta = gamma := by
  have hd : 1 - delta ≠ 0 := by linarith [delta_bounds.2]
  apply Real.log_injOn_pos (mul_pos L_pos (Real.rpow_pos_of_pos gamma_pos _)) gamma_pos
  rw [Real.log_mul L_pos.ne' (Real.rpow_pos_of_pos gamma_pos _).ne', Real.log_rpow gamma_pos,
    gamma, Real.log_rpow L_pos]
  field_simp
  ring

theorem D_rpow_beta : D ^ beta = 4 * gamma := by
  have hd : Real.log D ≠ 0 := (Real.log_pos (by linarith [D_bounds.1])).ne'
  apply Real.log_injOn_pos (Real.rpow_pos_of_pos D_pos _) (mul_pos (by norm_num) gamma_pos)
  rw [Real.log_rpow D_pos, beta, div_mul_cancel₀ _ hd]

theorem conductor_prefactor_lt_four : (5 / 4 : ℝ) ^ 2 / (1 - 1 / (3 * S)) < 4 := by
  norm_num [S]

end

end Erdos406.Counting
