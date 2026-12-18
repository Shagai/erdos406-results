import Ternary.Prefix
import Ternary.Forms

/-! An empty common band would give a nonzero linear form too small
for the weighted three-logarithm estimate. -/

namespace Ternary.Forms
open Real Word Finset
variable {P Q : Finset ℕ} {f g : ℕ → ℕ} {u w z b v j d A B : ℕ}

theorem linear_ne (ha : 0 < A) (hb : 0 < B) (hsmall : B < 2^v) :
    linear v d A B ≠ 0 := by
  intro hzero
  have hl : log ((2:ℝ)^v*A) = log ((3:ℝ)^d*B) := by
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow,log_pow]
    unfold linear at hzero
    linarith
  have he := congrArg Real.exp hl
  rw [exp_log (by positivity),exp_log (by positivity)] at he
  have he' : 2^v*A = 3^d*B := by exact_mod_cast he
  have hd : 2^v ∣ 3^d*B := by rw [← he']; exact dvd_mul_right _ _
  have hc : (2^v).Coprime (3^d) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  exact hsmall.not_ge (Nat.le_of_dvd hb (hc.dvd_mul_left.mp hd))

theorem top_difference (hf : Good P f) (hg : Good Q g)
    (he : val Q g = 2^v * val P f) (hp : Top P u) (hq : Top Q w) : u ≤ w ∧ w-u ≤ v := by
  have hx := hp.bounds hf
  have hy := hq.bounds hg
  constructor
  · by_contra! h
    have ha := Nat.pow_le_pow_right (n := 3) (by decide) (show w+1 ≤ u by omega)
    have hb : val P f ≤ val Q g := by rw [he]; exact Nat.le_mul_of_pos_left _ (by positivity)
    omega
  · have hh : 3^w < 3^(v+(u+1)) := by
      rw [pow_add]
      apply lt_of_le_of_lt hy.1
      rw [he]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) v))
        (Nat.mul_lt_mul_of_pos_left hx.2 (by positivity))
    have := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<3)).mp hh
    omega

def multiplier (j : ℕ) := 2^38*(j+4)
def stop (j z : ℕ) := (multiplier j - 1)*z

theorem impossible (hz : 2 ≤ z) (hn : linear v d A B ≠ 0)
    (hl : -(260000000000 * ((j:ℝ)+4) * (z:ℝ)) < log |linear v d A B|)
    (hu : |linear v d A B| ≤ 3/(3:ℝ)^(stop j z)) : False := by
  have hr := log_le_log (abs_pos.mpr hn) hu
  rw [log_div (by norm_num) (by positivity),log_pow] at hr
  have ht : 260000000000*((j:ℝ)+4)*(z:ℝ)+2 ≤ (stop j z:ℝ) := by
    have hm : 1 ≤ multiplier j := by unfold multiplier; omega
    rw [stop,Nat.cast_mul,Nat.cast_sub hm]
    unfold multiplier
    push_cast
    have h : (2:ℝ) ≤ z := by exact_mod_cast hz
    nlinarith [show 0 ≤ (j:ℝ)*z by positivity]
  have hlog := mul_le_mul_of_nonneg_left log_three.1.le (Nat.cast_nonneg (stop j z))
  linarith [log_three.2]

theorem gap (hf : Good P f) (hg : Good Q g) (he : val Q g = 2^v * val P f)
    (hp : Top P u) (hq : Top Q w) (hz : 2 ≤ z) (hv : 2*z ≤ v)
    (hscale : (v:ℝ)/(z:ℝ) ≤ 4*(5/2:ℝ)^j)
    (hP : ∀ i ∈ P, z ≤ u-i → stop j z ≤ u-i)
    (hQ : ∀ i ∈ Q, z ≤ w-i → stop j z ≤ w-i) : False := by
  obtain ⟨A,ha,_,hau,hpa,hpa'⟩ := leading hf hp (by omega : 0 < z) hP
  obtain ⟨B,hb,hbl,hbu,hqb,hqb'⟩ := leading hg hq (by omega : 0 < z) hQ
  obtain ⟨huw,hd⟩ := top_difference hf hg he hp hq
  have hsmall : B < 2^v := by
    apply lt_of_lt_of_le hbu
    calc
      _ ≤ ((2:ℕ)^2)^z := Nat.pow_le_pow_left (by decide) _
      _ = _ := (pow_mul 2 2 z).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hv
  have hn := linear_ne (d := w-u) ha hb hsmall
  have hl := form_bound hz ha hb hau hbu (by omega) hd (by omega) hscale hn
  apply impossible hz hn hl
  have hx : 0 < val P f := lt_of_lt_of_le (by positivity : 0 < 3^u) (hp.bounds hf).1
  have hqeq : log (val Q g) = (v:ℝ)*log 2 + log (val P f) := by
    rw [he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) (by positivity),log_pow]
  unfold linear
  rw [Nat.cast_sub huw]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Ternary.Forms
