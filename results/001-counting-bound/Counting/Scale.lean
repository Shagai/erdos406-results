import Counting.Exponent
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Real.Pi.Bounds

/-! # Choice of scale and closing constants for the uniform count -/

namespace Erdos406.Counting

noncomputable section

/-- The least height whose counting scale covers an interval of length `X`. -/
def scale (X : ℝ) : ℕ := ⌈Real.logb D X⌉₊

private theorem D_gt_one : 1 < D := by linarith [D_bounds.1]

private theorem q_sq (h : ℕ) : ((3 : ℝ) ^ h) ^ 2 = 9 ^ h := by
  rw [sq, ← mul_pow]
  norm_num

private theorem prev_power_bound (k : ℕ) : (3 : ℝ) ^ (k + 3) ≤ 6 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k.succ + 3 = k + 3 + 1 by omega, show k.succ + 2 = k + 2 + 1 by omega,
      pow_succ (3 : ℝ) (k + 3), pow_succ (6 : ℝ) (k + 2)]
    nlinarith only [ih, pow_nonneg (by norm_num : (0 : ℝ) ≤ 6) (k + 2)]

theorem scale_bounds {X : ℝ} (hX : 9 ≤ X) :
    0 < scale X ∧ (3 : ℝ) ^ scale X ≤ X ∧ X ≤ D ^ scale X ∧
      D ^ scale X < ((3 : ℝ) ^ scale X) ^ 2 := by
  have hXpos : 0 < X := by linarith
  have hh : 0 < scale X := Nat.ceil_pos.2 (Real.logb_pos D_gt_one (by linarith))
  have hcover := (Real.logb_le_iff_le_rpow D_gt_one hXpos).1 (Nat.le_ceil (Real.logb D X))
  rw [Real.rpow_natCast] at hcover
  refine ⟨hh, ?_, hcover, ?_⟩
  · by_cases hs : scale X ≤ 2
    · exact (pow_le_pow_right (by norm_num : (1 : ℝ) ≤ 3) hs).trans (by norm_num; exact hX)
    · let k := scale X - 3
      have hk : scale X = k + 3 := by dsimp [k]; omega
      have prev : k + 2 < scale X := by omega
      have hx := (Real.lt_logb_iff_rpow_lt D_gt_one hXpos).1 (Nat.lt_ceil.1 prev)
      rw [Real.rpow_natCast] at hx
      rw [hk]
      exact (prev_power_bound k).trans ((pow_le_pow_left (by norm_num) D_bounds.1.le _).trans hx.le)
  · rw [q_sq]
    exact pow_lt_pow_left D_bounds.2 D_pos.le hh.ne'

/-- An arc at most one block longer than the rounded interval occupies at most
three times the expected fraction of the square period. -/
theorem width_bound {X q : ℝ} {H : ℕ} (hq : 0 < q) (hqX : q ≤ X)
    (hH : H ≤ ⌈X / q⌉₊ + 1) : (H : ℝ) / q ≤ 3 * X / q ^ 2 := by
  have hq1 : 1 ≤ X / q := (le_div_iff₀ hq).2 (by simpa using hqX)
  have hc := Nat.ceil_lt_add_one (le_trans zero_le_one hq1)
  have hcast : (H : ℝ) ≤ (⌈X / q⌉₊ : ℝ) + 1 := by exact_mod_cast hH
  have hH' : (H : ℝ) ≤ 3 * (X / q) := by linarith
  calc
    (H : ℝ) / q ≤ (3 * (X / q)) / q := div_le_div_of_nonneg_right hH' hq.le
    _ = _ := by ring

theorem normalized_width {X Δ : ℝ} {h : ℕ} (hX : X ≤ D ^ h)
    (hΔ : Δ ≤ 3 * X / ((3 : ℝ) ^ h) ^ 2) : Δ ≤ 3 * gamma ^ h := by
  apply hΔ.trans
  apply (div_le_iff₀ (by positivity : 0 < ((3 : ℝ) ^ h) ^ 2)).2
  rw [D, mul_pow] at hX
  rw [q_sq]
  linarith

/-- Largest power of three at most the inverse normalized arc length. -/
def cutoffHeight (Δ : ℝ) : ℕ := ⌊Real.logb 3 (1 / Δ)⌋₊

theorem cutoff_bounds {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    (3 : ℝ) ^ cutoffHeight Δ ≤ 1 / Δ ∧ 1 / (3 * Δ) < (3 : ℝ) ^ cutoffHeight Δ := by
  have hI : 1 ≤ 1 / Δ := (le_div_iff₀ hΔ).2 (by simpa using hΔ1)
  have hbase : (1 : ℝ) < 3 := by norm_num
  have hlog := Real.logb_nonneg hbase hI
  have hIpos : 0 < 1 / Δ := by positivity
  have hlo := (Real.le_logb_iff_rpow_le hbase hIpos).1 (Nat.floor_le hlog)
  rw [Real.rpow_natCast] at hlo
  refine ⟨hlo, ?_⟩
  have hhi := (Real.logb_lt_iff_lt_rpow hbase hIpos).1
    (Nat.lt_floor_add_one (Real.logb 3 (1 / Δ)))
  rw [Real.rpow_add_one (by norm_num), Real.rpow_natCast] at hhi
  apply (div_lt_iff (by positivity : 0 < 3 * Δ)).2
  have hhi' := (div_lt_iff hΔ).1 hhi
  simpa only [cutoffHeight, ← mul_assoc] using hhi'

private theorem pow_rpow_comm (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (a : ℝ) :
    (x ^ n) ^ a = (x ^ a) ^ n := by
  rw [← Real.rpow_natCast_mul hx, mul_comm, Real.rpow_mul_natCast hx]

/-- Convert the conductor row bound at height `b+r` to the Fourier cutoff bound. -/
theorem conductor_constant (b r : ℕ) :
    ((25 / 16) * L ^ b) * (3 * S) ^ (r + 1) / (3 * S - 1) ≤
      4 * ((3 : ℝ) ^ r) ^ (1 - delta) * L ^ (b + r) := by
  have hslope : (3 : ℝ) ^ delta = L / S :=
    Real.rpow_logb (by norm_num) (by norm_num) (div_pos L_pos S_pos)
  have hid : (3 : ℝ) ^ (1 - delta) * L = 3 * S := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, hslope]
    field_simp [L_pos.ne', S_pos.ne']
  have hproduct : (3 * S) ^ r * L ^ b = ((3 : ℝ) ^ r) ^ (1 - delta) * L ^ (b + r) := by
    rw [pow_rpow_comm (3 : ℝ) (by norm_num), ← hid, mul_pow, pow_add]
    ring
  have hp : 0 ≤ (3 * S) ^ r * L ^ b :=
    mul_nonneg (pow_nonneg (by linarith [S_pos]) _) (pow_nonneg L_pos.le _)
  calc
    _ = (5 / 4 : ℝ) ^ 2 / (1 - 1 / (3 * S)) * ((3 * S) ^ r * L ^ b) := by
      rw [pow_succ]
      norm_num [S]
      ring
    _ ≤ 4 * ((3 * S) ^ r * L ^ b) :=
      mul_le_mul_of_nonneg_right conductor_prefactor_lt_four.le hp
    _ = _ := by rw [hproduct, mul_assoc]

/-- The scalar estimate after summing the off-diagonal Fourier terms. -/
theorem arc_constant {h : ℕ} {K Δ : ℝ} (hΔ : 0 < Δ) (hK : 1 / (3 * Δ) < K)
    (hsmall : Δ ≤ 3 * gamma ^ h) :
    Real.pi ^ 2 / 4 * (1 / K + 8 * L ^ h * K ^ (-delta)) ≤ (125 / 2) * gamma ^ h := by
  have hγ : 0 < gamma ^ h := pow_pos gamma_pos _
  have hL : 0 < L ^ h := pow_pos L_pos _
  have hKpos : 0 < K := lt_trans (by positivity) hK
  have hinv : 1 / K ≤ 9 * gamma ^ h := by
    have h1 : 1 / K < 3 * Δ := (div_lt_iff hKpos).2 (by
      simpa only [mul_comm] using (div_lt_iff (by positivity : 0 < 3 * Δ)).1 hK)
    linarith
  have hp : K ^ (-delta) ≤ (9 * gamma ^ h) ^ delta := by
    rw [Real.rpow_neg hKpos.le, ← Real.inv_rpow hKpos.le, ← one_div]
    exact Real.rpow_le_rpow (by positivity) hinv delta_bounds.1.le
  have hprod : L ^ h * (9 * gamma ^ h) ^ delta = (9 : ℝ) ^ delta * gamma ^ h := by
    rw [Real.mul_rpow (by norm_num) hγ.le, pow_rpow_comm gamma gamma_pos.le]
    calc
      _ = (9 : ℝ) ^ delta * (L * gamma ^ delta) ^ h := by rw [mul_pow]; ring
      _ = _ := by rw [L_mul_gamma_rpow_delta]
  have hh : L ^ h * K ^ (-delta) ≤ 2 * gamma ^ h := calc
    _ ≤ L ^ h * (9 * gamma ^ h) ^ delta := mul_le_mul_of_nonneg_left hp hL.le
    _ = _ := hprod
    _ ≤ _ := mul_le_mul_of_nonneg_right nine_rpow_delta_lt_two.le hγ.le
  have hpi : Real.pi < (315 / 100 : ℝ) := by
    convert Real.pi_lt_d2 using 1
    norm_num
  have hpisq : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, sq_lt_sq' (by linarith [Real.pi_pos]) hpi]
  have hbracket : 0 ≤ 1 / K + 8 * L ^ h * K ^ (-delta) := by positivity
  calc
    _ ≤ (5 / 2 : ℝ) * (1 / K + 8 * L ^ h * K ^ (-delta)) :=
      mul_le_mul_of_nonneg_right (by linarith) hbracket
    _ ≤ _ := by linarith

/-- A bound at the selected height implies the constant in the written result. -/
theorem count_from_scale {N X : ℝ} (hX : 9 ≤ X)
    (hN : N ≤ (4 : ℝ) ^ scale X * ((125 / 2) * gamma ^ scale X)) :
    N ≤ 200 * X ^ beta := by
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hlog := Real.logb_nonneg D_gt_one hX1
  have hceil := Nat.ceil_lt_add_one hlog
  have hpower := Real.rpow_lt_rpow_of_exponent_lt four_gamma_bounds.1 hceil
  rw [Real.rpow_natCast, Real.rpow_add_one (mul_pos (by norm_num) gamma_pos).ne'] at hpower
  have hchange : (4 * gamma) ^ Real.logb D X = X ^ beta := by
    rw [← D_rpow_beta, ← Real.rpow_mul D_pos.le, mul_comm, Real.rpow_mul D_pos.le,
      Real.rpow_logb D_pos D_gt_one.ne' hXpos]
  rw [hchange] at hpower
  change (4 * gamma) ^ scale X < X ^ beta * (4 * gamma) at hpower
  have hxpow := Real.rpow_pos_of_pos hXpos beta
  calc
    N ≤ (125 / 2) * (4 * gamma) ^ scale X := by rw [mul_pow]; linarith
    _ ≤ (125 / 2) * (X ^ beta * (4 * gamma)) := by linarith
    _ ≤ 200 * X ^ beta := by nlinarith [mul_lt_mul_of_pos_left four_gamma_bounds.2 hxpow]

theorem count_small {N X : ℝ} (hX : 2 ≤ X) (hsmall : X < 9) (hN : N ≤ X) :
    N ≤ 200 * X ^ beta := by
  have hpow := Real.one_le_rpow (by linarith : 1 ≤ X) (by linarith [beta_bounds.1] : 0 ≤ beta)
  linarith

theorem count_rational_exponent {N X : ℝ} (hX : 1 ≤ X) (hN : N ≤ 200 * X ^ beta) :
    N ≤ 200 * X ^ (57716456 / 100000000 : ℝ) :=
  hN.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX beta_bounds.2.le)
    (by norm_num))

end

end Erdos406.Counting
