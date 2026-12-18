import Cantor.FourSharp

/-! Exact decimal enclosure of the fourth growth exponent. -/
noncomputable section
namespace TritCantor.Paired
open Erdos406Lab.Pressure Real

theorem inc {x y : ℝ} (hx : 1 < x) (h : x ≤ y) :
    (x-1)*x^2 ≤ (y-1)*y^2 :=
  mul_le_mul (sub_le_sub_right h 1) (pow_le_pow_left (by linarith) h 2)
    (by positivity) (by linarith)

theorem bound {t : ℝ} (ht : DistanceRate 3 1 t) :
    1465571231876768 / 10^15 < t ∧ t < 1465571231876769 / 10^15 := by
  have e : (t-1)*t^2=1 := by linarith only [cubic ht]
  constructor
  · by_contra! h
    have q := inc (rate_one ht) h
    rw [e] at q
    norm_num at q
  · by_contra! h
    have q := inc (by norm_num : (1:ℝ) < 1465571231876769 / 10^15) h
    rw [e] at q
    norm_num at q

theorem decimal {t : ℝ} (ht : DistanceRate 3 1 t) :
    347934471316 / 10^12 < logb 3 t ∧ logb 3 t < 347934471317 / 10^12 := by
  have h0 : Bracket (log t) 1 0 (1465571231876768 / 10^15) (1465571231876769 / 10^15) := by
    refine ⟨by norm_num,by norm_num,?_⟩
    simp only [Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,sub_zero]
    exact ⟨log_lt_log (by norm_num) (bound ht).1,log_lt_log ht.2.1 (bound ht).2⟩
  have h1 := decimal_step 3 (1693189439089734/10^15) (1693189439089747/10^15) h0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := decimal_step 4 (2390949982743796/10^15) (2390949982743980/10^15) h1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := decimal_step 7 (2791618882559769/10^15) (2791618882561919/10^15) h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 := decimal_step 9 (1460393797990638/10^15) (1460393798001886/10^15) h3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := decimal_step 3 (1634316009519294/10^15) (1634316009645171/10^15) h4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h6 := decimal_step 4 (1678322169102400/10^15) (1678322170395065/10^15) h5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := decimal_step 4 (2189113572299117/10^15) (2189113589159948/10^15) h6 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h8 := decimal_step 7 (1155670832990642/10^15) (1155670922001883/10^15) h7 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := decimal_step 1 (1416512043964952/10^15) (1416513134980967/10^15) h8 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h10 := decimal_step 3 (1204589159994714/10^15) (1204598437929384/10^15) h9 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := decimal_step 1 (2144214615646168/10^15) (2144379772143616/10^15) h10 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h12 := decimal_step 6 (2818090860309762/10^15) (2820262225837265/10^15) h11 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have lo := (log_pos (by norm_num : (1:ℝ) < 2818090860309762/10^15)).trans h12.2.2.1
  have hi := h12.2.2.2.trans (log_lt_log (by norm_num) (by norm_num : (2820262225837265:ℝ)/10^15 < 3))
  norm_num at lo hi
  have pos := log_pos (by norm_num : (1:ℝ) < 3)
  unfold logb
  rw [lt_div_iff pos, div_lt_iff pos]
  norm_num
  constructor <;> linarith only [lo,hi]

end TritCantor.Paired
