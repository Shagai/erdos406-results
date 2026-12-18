import Cantor.Visits

/-! A direct effective O(1/J) bound for the finite-visit spectrum. -/
noncomputable section
namespace TritCantor
open scoped ENNReal
open Erdos406Lab.Pressure Filter

theorem root_gap {d : ℕ} (hd : 0 < d) {t : ℝ} (h : DistanceRate d 1 t) :
    (t^2-2)*2^d ≤ Real.sqrt 2 := by
  have ht := h.2.1
  have ht' : 2 < t^2 := by linarith [h.2.2.1]
  have he : (t^2-2)*t^(2*d-1) = 1 := by
    rw [show (t:ℝ)^2-2 = t^2-1-1 by ring]; exact h.2.2.2
  have hs := Real.sqrt_pos_of_pos (show (0:ℝ) < 2 by norm_num)
  have hle : Real.sqrt 2 ≤ t := (Real.sqrt_le_left ht.le).mpr ht'.le
  have e : (2:ℝ)^d = (Real.sqrt 2)^(2*d-1) * Real.sqrt 2 := by
    rw [← pow_succ,show 2*d-1+1 = 2*d by omega,pow_mul,Real.sq_sqrt (by norm_num)]
  rw [e, ← mul_assoc]
  apply mul_le_of_le_one_left hs.le
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left hs.le hle _) (by linarith : 0 ≤ t^2-2)).trans he.le

theorem rate_excess {d : ℕ} (hd : 0 < d) {t : ℝ} (h : DistanceRate d 1 t)
    {J : ℕ} (hJ : 0 < J) (hj : J ≤ 2^d) :
    Real.logb 3 t ≤ Real.logb 3 (Real.sqrt 2) + Real.sqrt 2 / (4*J*Real.log 3) := by
  have ht := h.2.1
  have hl := Real.log_pos (by norm_num : (1:ℝ)<3)
  have hcast : (J:ℝ) ≤ 2^d := by exact_mod_cast hj
  have hp : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hg : (t^2-2)*(J:ℝ) ≤ Real.sqrt 2 :=
    (mul_le_mul_of_nonneg_left hcast (by linarith [h.2.2.1])).trans (root_gap hd h)
  have hlog := Real.log_le_sub_one_of_pos (show 0 < t^2 / 2 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at hlog
  have he : 4*(Real.log t - Real.log (Real.sqrt 2)) ≤ t^2-2 := by
    rw [Real.log_sqrt (by norm_num)]
    norm_num at hlog
    linarith
  have hc := (mul_le_mul_of_nonneg_right he hp.le).trans hg
  unfold Real.logb
  rw [add_comm,← sub_le_iff_le_add, ← sub_div, div_le_div_iff hl (by positivity)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hc hl.le)

def upperValue (J : ℕ) : ℝ :=
  Real.logb 3 (Real.sqrt 2) + Real.sqrt 2 / (4*J*Real.log 3)

theorem visits_estimate {J : ℕ} (hJ : 2 ≤ J) :
    dimH (visits J) ≤ ENNReal.ofReal (upperValue J) := by
  let d := Nat.log 2 (J-1) + 1
  have hd : 0 < d := Nat.succ_pos _
  have hlo : 2^(d-1) < J := by
    have h := Nat.pow_log_le_self 2 (show J-1 ≠ 0 by omega)
    dsimp only [d]; rw [Nat.add_sub_cancel]
    omega
  have hhi : J ≤ 2^d := by
    have he : J-1 < 2^d := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (J-1)
    omega
  obtain ⟨t,ht,_⟩ := unique_distance_rate d (show (0:ℝ)<1 by norm_num)
  exact (visits_upper hd hlo ht).trans
    (ENNReal.ofReal_le_ofReal (rate_excess hd ht (by omega) hhi))

end TritCantor
