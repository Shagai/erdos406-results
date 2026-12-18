import Cantor.Infinite

/-! The twelve displayed digits of the exponent, proved by successive
integer comparisons after each multiplication of a logarithm by ten. -/
noncomputable section
namespace TritCantor
open Erdos406Lab.Pressure Real

theorem polynomial_inc {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    x * (x-1) * (x^2-1) ≤ y * (y-1) * (y^2-1) := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  exact mul_le_mul (mul_le_mul hxy (sub_le_sub_right hxy 1) (by linarith) hy'.le)
    (sub_le_sub_right (pow_le_pow_left hx'.le hxy 2) 1) (by nlinarith)
    (mul_nonneg hy'.le (by linarith))

theorem precise_root {t : ℝ} (h : DistanceRate 2 1 t) :
    1512876396864094 / 10^15 < t ∧ t < 1512876396864095 / 10^15 := by
  constructor
  · by_contra! hf
    have he := polynomial_inc (rate_one h) hf
    rw [polynomial h] at he
    norm_num at he
  · by_contra! hf
    have he := polynomial_inc (by norm_num : (1:ℝ) < 1512876396864095 / 10^15) hf
    rw [polynomial h] at he
    norm_num at he

def Bracket (z : ℝ) (p q : ℕ) (l u : ℝ) : Prop :=
  0 < l ∧ 0 < u ∧ log l < p*z-q*log 3 ∧ p*z-q*log 3 < log u

theorem decimal_step {z l u : ℝ} {p q : ℕ} (d : ℕ) (a b : ℝ)
    (h : Bracket z p q l u) (ha : 0 < a) (hb : 0 < b)
    (hl : a*3^d < l^10) (hu : u^10 < b*3^d) :
    Bracket z (p*10) (q*10+d) a b := by
  obtain ⟨_,hu',h₁,h₂⟩ := h
  have lo := log_lt_log (by positivity) hl
  have hi := log_lt_log (by positivity) hu
  rw [log_mul ha.ne' (by positivity),log_pow,log_pow] at lo
  rw [log_mul hb.ne' (by positivity),log_pow,log_pow] at hi
  refine ⟨ha,hb,?_,?_⟩ <;> push_cast at * <;> linarith

theorem exponent_bracket {t : ℝ} (ht : DistanceRate 2 1 t) :
    376850633898 / 10^12 < logb 3 t ∧ logb 3 t < 376850633899 / 10^12 := by
  have h0 : Bracket (log t) 1 0 (1512876396864094 / 10^15) (1512876396864095 / 10^15) := by
    refine ⟨by norm_num,by norm_num,?_⟩
    simp only [Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,sub_zero]
    exact ⟨log_lt_log (by norm_num) (precise_root ht).1,log_lt_log ht.2.1 (precise_root ht).2⟩
  have h1 := decimal_step 3 (2326326718569021/10^15) (2326326718569037/10^15) h0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := decimal_step 7 (2122551830927566/10^15) (2122551830927713/10^15) h1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := decimal_step 6 (2545983080477768/10^15) (2545983080479532/10^15) h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 := decimal_step 8 (1744155067657388/10^15) (1744155067669474/10^15) h3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := decimal_step 5 (1072123135665789/10^15) (1072123135740082/10^15) h4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h6 := decimal_step 0 (2006534719562134/10^15) (2006534720952568/10^15) h5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := decimal_step 6 (1451240066457258/10^15) (1451240076513669/10^15) h6 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h8 := decimal_step 3 (1534718882570594/10^15) (1534718988919397/10^15) h7 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := decimal_step 3 (2684878277754407/10^15) (2684880138249403/10^15) h8 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h10 := decimal_step 8 (2966716003397320/10^15) (2966736561414928/10^15) h9 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := decimal_step 9 (2683295182315051/10^15) (2683481128491661/10^15) h10 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h12 := decimal_step 8 (2949269579605796/10^15) (2951313992952056/10^15) h11 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have lo := (log_pos (by norm_num : (1:ℝ) < 2949269579605796/10^15)).trans h12.2.2.1
  have hi := h12.2.2.2.trans (log_lt_log (by norm_num) (by norm_num : (2951313992952056:ℝ)/10^15 < 3))
  norm_num at lo hi
  have pos := log_pos (by norm_num : (1:ℝ) < 3)
  unfold logb
  rw [lt_div_iff pos, div_lt_iff pos]
  norm_num
  constructor <;> linarith only [lo,hi]


/-- Convert the cylinder theorem to a bound at every interval length.
The factor m uses the maximum possible number of even starts. -/
theorem rounded_starts {u v : ℕ} (hu : 0 < u) (hv : u < v) (B N : ℕ) (hn : 0 < N) :
    ((starts B N u v).card : ℝ) ≤
      (1512876396865 / 10^12) * 2 ^ depth (u/2) (v/2) *
      (((N+1)/2 : ℕ) : ℝ) ^ ((376850633899:ℝ)/10^12) := by
  obtain ⟨t,h,_⟩ := unique_distance_rate 2 (show (0:ℝ)<1 by norm_num)
  let m := (N+1)/2
  let k := Nat.log 3 m
  have hp : 1 ≤ m := by dsimp [m]; omega
  have h₁ : (3:ℝ)^k ≤ m := by exact_mod_cast Nat.pow_log_le_self 3 (show m ≠ 0 by omega)
  have h₂ : m < 3^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) m
  have hl : N ≤ 2*3^(k+1) := by dsimp [m] at h₂; omega
  have eq : ((3:ℝ)^k)^(logb 3 t) = t^k := by
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3),mul_comm,rpow_mul_natCast (by norm_num),
      rpow_logb (by norm_num) (by norm_num) h.2.1]
  have he : t^k ≤ (m:ℝ)^((376850633899:ℝ)/10^12) := by
    rw [← eq]
    exact (rpow_le_rpow (by positivity) h₁ (logb_pos (by norm_num) (rate_one h)).le).trans
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (exponent_bracket h).2.le)
  refine (starts_bound h hu hv B N _ hl).trans ?_
  rw [pow_succ, mul_assoc, mul_comm (t^k)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (root_bracket h).2.le (by positivity))
    he (pow_nonneg h.2.1.le k) (by positivity)

end TritCantor
