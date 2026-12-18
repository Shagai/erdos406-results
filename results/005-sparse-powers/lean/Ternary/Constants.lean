import Matveev.Thm22
import Matveev.Cor23Numerics
import Mathlib.NumberTheory.Height.NumberField

/-! Explicit real-field specialization of the constants in Theorem 2.2
of the pinned Matveev library. All decimal constants are rational. -/
namespace Ternary.Forms
open Matveev Real Height

theorem log_three : 1 < log 3 ∧ log 3 ≤ 1.2 := by
  exact ⟨(lt_log_iff_exp_lt (by norm_num)).mpr exp_one_lt_three,
    by linarith [log_le_half 3 (by norm_num)]⟩

theorem log_two : 0 < log 2 ∧ log 2 ≤ 1 :=
  ⟨log_pos (by norm_num),by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩

theorem cn : Cn 3 1 ≤ 1000000000 := by
  have h : exp 1 ^ 4 ≤ (3:ℝ)^4 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
  norm_num [Cn, Nat.factorial]
  rw [show exp 3 = exp 1 ^ 3 by norm_num]
  linarith

theorem c_zero : C0 3 1 ≤ 27 := by
  rw [C0_one _ (by decide)]
  push_cast
  linarith [log_three.2]

theorem w_zero {b : ℝ} {j : ℕ} (hb : 1 ≤ b) (hu : b ≤ 4 * (5/2:ℝ)^j) :
    W0 b 1 ≤ (j:ℝ)+4 := by
  have hp : 0 < b := by linarith
  have he := Real.log_le_log hp hu
  rw [log_mul (by norm_num) (by positivity),log_pow] at he
  have hf := mul_le_mul_of_nonneg_left
    (show log (5/2) ≤ 1 by linarith [log_le_half (5/2) (by norm_num)]) (Nat.cast_nonneg j)
  have hh : log 4 ≤ 2 := by linarith [log_le_half 4 (by norm_num)]
  have hc : log 1.5 ≤ 1 := by linarith [log_le_half 1.5 (by norm_num)]
  rw [W0,mul_one,mul_one,log_exp,mul_one,log_mul (by positivity) hp.ne',
      log_mul (by norm_num) (by positivity), log_exp]
  linarith

theorem mat_constant {b : ℝ} {z j : ℕ} (hb : 1 ≤ b) (hu : b ≤ 4 * (5/2:ℝ)^j) :
    Cn 3 1 * max 1 ((3:ℝ)/6) * C0 3 1 * W0 b 1 * 1^2 * (1*2*(4*(z:ℝ))) ≤
      260000000000 * ((j:ℝ)+4) * (z:ℝ) := by
  have hc : 0 ≤ Cn 3 1 := by unfold Cn; positivity
  have hd : 0 ≤ C0 3 1 := le_trans (by norm_num) (C0_one_ge _ (by decide))
  have ht := mul_le_mul_of_nonneg_left (w_zero hb hu) (mul_nonneg hc hd)
  have hp := mul_le_mul cn c_zero hd (by norm_num)
  have hu' := ht.trans (mul_le_mul_of_nonneg_right hp (by positivity))
  rw [max_eq_left (by norm_num : (3:ℝ)/6 ≤ 1),mul_one,one_pow,mul_one]
  have e := mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg (α := ℝ) z)
  nlinarith [show 0 ≤ (j:ℝ)*(z:ℝ) by positivity, Nat.cast_nonneg (α := ℝ) z]

theorem height_nat (n : ℕ) (hn : 0 < n) : logHeight₁ (n : ℚ) = log n := by
  let : NeZero n := ⟨hn.ne'⟩
  exact Rat.logHeight₁_natCast n

end Ternary.Forms
