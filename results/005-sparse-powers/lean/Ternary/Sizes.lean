import Ternary.Gap
import Ternary.Scales

/-! There is room for all the logarithmic bands in the first half of the exponent gap. -/
namespace Ternary.Forms
open Weighted

theorem clog_cost (d : ℕ) : 45 + (d:ℝ) ≤ 45 * (5/4:ℝ)^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) d]

theorem mult_bound {t j : ℕ} (ht : 0 < t) (hj : j < start (t+1)) :
    2*(multiplier j:ℝ) ≤ (5/2:ℝ)^(35+Nat.clog 2 t) := by
  let d := Nat.clog 2 t
  have ht' : t ≤ 2^d := Nat.le_pow_clog (by decide) _
  have hc : Nat.clog 2 (t+1) ≤ d+1 := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [pow_succ]
    omega
  rw [start,ite_eq_right (by omega)] at hj
  have hj' : j+4 ≤ (2*2^d)*(45+d) := by
    have h1 := Nat.mul_le_mul_left (t+1) (Nat.add_le_add_left hc 35)
    have h2 := Nat.mul_le_mul_right (45+d) (show t+1 ≤ 2*2^d by omega)
    nlinarith
  have h1 : (j:ℝ)+4 ≤ (2*2^(d:ℕ))*(45+(d:ℝ)) := by exact_mod_cast hj'
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (clog_cost d) (by positivity))
  unfold multiplier
  push_cast
  change _ ≤ (5/2:ℝ)^(35+d)
  rw [pow_add]
  have hh : (5/2:ℝ)^d = 2^d*(5/4:ℝ)^d := by rw [← mul_pow]; norm_num
  rw [hh]
  linarith [show (0:ℝ) ≤ 2^d*(5/4:ℝ)^d by positivity]

theorem bands_cost {t j : ℕ} (ht : 0 < t) (hj : start t ≤ j) (hj' : j < start (t+1)) :
    (5/2:ℝ)^5 * (2*(multiplier j:ℝ)^t) ≤ (5/2:ℝ)^j := by
  have e : 2*(multiplier j:ℝ)^t ≤ ((5/2:ℝ)^(35+Nat.clog 2 t))^t := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) (mult_bound ht hj') t)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ t by omega))
      (by positivity)
  rw [start,ite_eq_right (by omega),mul_comm t] at hj
  rw [← pow_mul] at e
  apply le_trans (mul_le_mul_of_nonneg_left e (by positivity))
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hj

theorem band_parameters {s u : ℝ} {j v : ℕ}
    (hs : 256 ≤ s) (ht : 0 < tier j) (hu : s ≤ u) (hu' : u ≤ 85*s)
    (hv : width s j ≤ (v:ℝ)) (hv' : (v:ℝ) < width s (j+1)) :
    1 ≤ ⌊u⌋₊ ∧ 10*(⌊u⌋₊+1) ≤ v ∧ 2*((⌊u⌋₊+1)*(multiplier j)^(tier j)) ≤ v ∧
    (v:ℝ)/(↑(⌊u⌋₊+1 : ℕ)) ≤ 4*(5/2:ℝ)^j := by
  have ha := Nat.floor_le (show 0 ≤ u by linarith)
  have hlarge := Nat.lt_floor_add_one u
  have hsize : (⌊u⌋₊:ℝ)+1 ≤ 86*s := by linarith
  have hj : 40 ≤ j := by by_contra! h; have := (tier_zero j).mpr h; omega
  have hpow := pow_le_pow_right₀ (show (1:ℝ) ≤ 5/2 by norm_num) (show 8 ≤ j by omega)
  have hp : 0 ≤ s := by linarith
  obtain ⟨hl,hr⟩ := tier_range j
  have he := bands_cost ht hl hr
  unfold width at hv hv'
  refine ⟨Nat.le_floor (by push_cast; linarith),?_,?_,?_⟩
  · have h : 10*((⌊u⌋₊:ℝ)+1) ≤ v := by linarith [mul_le_mul_of_nonneg_right hpow hp]
    exact_mod_cast h
  · have h : 2*(((⌊u⌋₊:ℝ)+1)*(multiplier j:ℝ)^(tier j)) ≤ v := by
      have hm : 0 ≤ (multiplier j:ℝ)^(tier j) := by positivity
      linarith [mul_le_mul_of_nonneg_right he hp,mul_le_mul_of_nonneg_right hsize hm,
        mul_nonneg hp hm]
    exact_mod_cast h
  · rw [div_le_iff₀ (by positivity)]
    push_cast
    rw [pow_succ] at hv'
    linarith [mul_le_mul_of_nonneg_left (le_trans hu hlarge.le)
      (show 0 ≤ (5/2:ℝ)^j by positivity)]

end Ternary.Forms
