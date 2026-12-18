import Cantor.SixSharp
import Cantor.Cubic

/-! Decimal bounds for the 6-visit exponent by integer power comparisons. -/
noncomputable section
namespace TritCantor.Extra
open Erdos406Lab.Pressure Real

theorem root5 {t : ℝ} (ht : DistanceRate 5 1 t) :
    1428422708916076 / 10^15 < t ∧ t < 1428422708916077 / 10^15 := by
  have hi := ht.2.1
  have h := ht.2.2.2
  have lower : 0 ≤ t^2-1-1 := by linarith [ht.2.2.1]
  constructor
  · by_contra! e
    have q := mul_le_mul (sub_le_sub_right (sub_le_sub_right (pow_le_pow_left hi.le e 2) 1) 1)
      (pow_le_pow_left hi.le e (2*5-1)) (by positivity) (by norm_num)
    rw [h] at q
    norm_num at q
  · by_contra! e
    have q := mul_le_mul (sub_le_sub_right (sub_le_sub_right (pow_le_pow_left (by norm_num) e 2) 1) 1)
      (pow_le_pow_left (by norm_num) e (2*5-1)) (by positivity) lower
    rw [h] at q
    norm_num at q

theorem decimal5 {t : ℝ} (ht : DistanceRate 5 1 t) :
    324564760870 / 10^12 < logb 3 t ∧ logb 3 t < 324564760871 / 10^12 := by
  have h0 : Bracket (log t) 1 0 (1428422708916076 / 10^15) (1428422708916077 / 10^15) := by
    refine ⟨by norm_num,by norm_num,?_⟩
    simp only [Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,sub_zero]
    exact ⟨log_lt_log (by norm_num) (root5 ht).1,log_lt_log ht.2.1 (root5 ht).2⟩
  have h1 := decimal_step 3 (1309796107020827/10^15) (1309796107020837/10^15) h0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := decimal_step 2 (1651180090605458/10^15) (1651180090605585/10^15) h1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := decimal_step 4 (1859770759122002/10^15) (1859770759123434/10^15) h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 := decimal_step 5 (2036985217281582/10^15) (2036985217297268/10^15) h3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := decimal_step 6 (1687140474886461/10^15) (1687140475016382/10^15) h4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h6 := decimal_step 4 (2306892859876306/10^15) (2306892861652767/10^15) h5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := decimal_step 7 (1951755740580485/10^15) (1951755755610304/10^15) h6 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h8 := decimal_step 6 (1100340569596128/10^15) (1100340654329684/10^15) h7 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := decimal_step 0 (2601784110612780/10^15) (2601786114160611/10^15) h8 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h10 := decimal_step 8 (2166419384683004/10^15) (2166436067619467/10^15) h9 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := decimal_step 7 (1041301627040716/10^15) (1041381817289249/10^15) h10 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h12 := decimal_step 0 (1498875185708181/10^15) (1500029863967857/10^15) h11 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have lo := (log_pos (by norm_num : (1:ℝ) < 1498875185708181/10^15)).trans h12.2.2.1
  have upper := h12.2.2.2.trans (log_lt_log (by norm_num) (by norm_num : (1500029863967857:ℝ)/10^15 < 3))
  norm_num at lo upper
  have pos := log_pos (by norm_num : (1:ℝ) < 3)
  unfold logb
  rw [lt_div_iff pos, div_lt_iff pos]
  norm_num
  constructor <;> linarith only [lo,upper]

end TritCantor.Extra
