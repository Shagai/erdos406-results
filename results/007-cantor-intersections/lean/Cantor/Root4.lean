import Cantor.SixSharp
import Cantor.Cubic

/-! Decimal bounds for the 5-visit exponent by integer power comparisons. -/
noncomputable section
namespace TritCantor.Extra
open Erdos406Lab.Pressure Real

theorem root4 {t : ℝ} (ht : DistanceRate 4 1 t) :
    1441315482190680 / 10^15 < t ∧ t < 1441315482190681 / 10^15 := by
  have hi := ht.2.1
  have h := ht.2.2.2
  have lower : 0 ≤ t^2-1-1 := by linarith [ht.2.2.1]
  constructor
  · by_contra! e
    have q := mul_le_mul (sub_le_sub_right (sub_le_sub_right (pow_le_pow_left hi.le e 2) 1) 1)
      (pow_le_pow_left hi.le e (2*4-1)) (by positivity) (by norm_num)
    rw [h] at q
    norm_num at q
  · by_contra! e
    have q := mul_le_mul (sub_le_sub_right (sub_le_sub_right (pow_le_pow_left (by norm_num) e 2) 1) 1)
      (pow_le_pow_left (by norm_num) e (2*4-1)) (by positivity) lower
    rw [h] at q
    norm_num at q

theorem decimal4 {t : ℝ} (ht : DistanceRate 4 1 t) :
    332743616327 / 10^12 < logb 3 t ∧ logb 3 t < 332743616328 / 10^12 := by
  have h0 : Bracket (log t) 1 0 (1441315482190680 / 10^15) (1441315482190681 / 10^15) := by
    refine ⟨by norm_num,by norm_num,?_⟩
    simp only [Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,sub_zero]
    exact ⟨log_lt_log (by norm_num) (root4 ht).1,log_lt_log ht.2.1 (root4 ht).2⟩
  have h1 := decimal_step 3 (1432935865915481/10^15) (1432935865915492/10^15) h0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := decimal_step 3 (1351772996136425/10^15) (1351772996136529/10^15) h1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := decimal_step 2 (2263576388407556/10^15) (2263576388409298/10^15) h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 := decimal_step 7 (1614740611540897/10^15) (1614740611553325/10^15) h3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := decimal_step 4 (1487793518880422/10^15) (1487793518994933/10^15) h4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h6 := decimal_step 3 (1968171147192398/10^15) (1968171148707242/10^15) h5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := decimal_step 6 (1196467980271143/10^15) (1196467989480010/10^15) h6 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h8 := decimal_step 1 (2003962318307918/10^15) (2003962472547091/10^15) h7 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := decimal_step 6 (1432741964593687/10^15) (1432743067334046/10^15) h8 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h10 := decimal_step 3 (1349944923939712/10^15) (1349955314114237/10^15) h9 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := decimal_step 2 (2233150498485891/10^15) (2233322384217394/10^15) h10 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h12 := decimal_step 7 (1410363763765589/10^15) (1411449697700536/10^15) h11 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have lo := (log_pos (by norm_num : (1:ℝ) < 1410363763765589/10^15)).trans h12.2.2.1
  have upper := h12.2.2.2.trans (log_lt_log (by norm_num) (by norm_num : (1411449697700536:ℝ)/10^15 < 3))
  norm_num at lo upper
  have pos := log_pos (by norm_num : (1:ℝ) < 3)
  unfold logb
  rw [lt_div_iff pos, div_lt_iff pos]
  norm_num
  constructor <;> linarith only [lo,upper]

end TritCantor.Extra
