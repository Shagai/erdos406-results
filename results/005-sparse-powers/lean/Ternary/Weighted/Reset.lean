import Ternary.Weighted.Ratios

/-!
Inequalities for the cost of restarting a distance search after a short
or a long trial. The estimate is uniform over all possible fine scales.
-/

namespace Ternary.Weighted

private theorem short_cost (j : ℕ) :
    (3 * (64/25) : ℝ) * (5/2)^j + (5+2/128) * inflation j ≤
      (early j:ℝ) * (5/2)^j := by
  by_cases h : j < 6
  · rw [early, ite_eq_left h]
    have hp : 0 ≤ (5/2:ℝ)^j := by positivity
    push_cast
    linarith [(inflation_bounds j).2.2]
  by_cases hl : j < 8
  · have : j = 6 ∨ j = 7 := by omega
    rcases this with rfl|rfl <;> norm_num [early,inflation,short]
  have hp : (5/2:ℝ)^8 ≤ (5/2:ℝ)^j := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [show early j = 8 by unfold early; split_ifs <;> omega]
  push_cast
  linarith [(inflation_bounds j).2.1]

private theorem long_cost (t : ℕ) (ht : 0 < t) :
    (2*(base t:ℝ)-1) * (64/25) + (2*(base t:ℝ)+1+base t/128) / 128 ≤ (late t:ℝ) := by
  by_cases h : t ≤ 4
  · have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> norm_num [base,late]
  · have hm : (base t : ℝ) ≤ (t:ℝ)+2 := by
      exact_mod_cast (show base t ≤ t+2 by unfold base; omega)
    rw [show late t = 6 * (t+2) by unfold late; split_ifs <;> omega]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) t]

theorem trial_cost (j : ℕ) :
    (2*(strips (tier j) 0:ℝ)-1) * (64/25) * (5/2)^j +
      (2*(strips (tier j) 0:ℝ)+1+strips (tier j) 0/128) * inflation j ≤
        (cost j:ℝ) * (5/2)^j := by
  rw [strips_zero, cost]
  by_cases h : j < 40
  · rw [ite_eq_left h, (tier_zero j).mpr h, show base 0 = 2 by rfl]
    push_cast
    linarith [short_cost j]
  · rw [ite_eq_right h]
    have ht : 0 < tier j := Nat.pos_of_ne_zero (mt (tier_zero j).mp h)
    have hp : (5/2:ℝ)^11 ≤ (5/2:ℝ)^j := pow_le_pow_right₀ (by norm_num) (by omega)
    have hk : inflation j ≤ (5/2:ℝ)^j / 128 := by linarith [(inflation_bounds j).2.1]
    have hu := mul_le_mul_of_nonneg_left hk
      (show 0 ≤ 2*(base (tier j):ℝ)+1+base (tier j)/128 by positivity)
    linarith [mul_le_mul_of_nonneg_right (long_cost (tier j) ht) (show (0:ℝ) ≤ (5/2)^j by positivity)]

noncomputable def width (s : ℝ) (j : ℕ) : ℝ := (8/5 * s) * (5/2)^j

noncomputable def height (b s : ℝ) (j : ℕ) : ℝ := 16/25 * (5/2) * width s j + b

noncomputable def radius (b s a : ℝ) (j m : ℕ) : ℝ :=
  (2 * (m:ℝ)-1) * height b s j + (2 * (m:ℝ)+1) * a + b

theorem reset_le {b s a : ℝ} {j : ℕ} (hb : 0 < b) (hs : 256 * b ≤ s)
    (ha : s ≤ a) (hi : a ≤ inflation j * s) :
    8/5 * radius b s a j (strips (tier j) 0) ≤ cost j * width s j := by
  have hs' : 0 ≤ s := by linarith
  let m := strips (tier j) 0
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hu := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*(m:ℝ)+1+m/128 by positivity)
  have ht := mul_le_mul_of_nonneg_left (hs.trans ha) hm
  have hc := mul_le_mul_of_nonneg_right (trial_cost j) hs'
  dsimp only [m] at hu ht
  unfold radius height width
  linarith

end Ternary.Weighted
