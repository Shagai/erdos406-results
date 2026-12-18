import Cantor.PowerGap

/-! A strict bound with one constant for all intervals, for each fixed
pair of positive shifts. This includes the ratio-three case. -/
noncomputable section
namespace TritCantor.Delay
open Finset Real Erdos406Lab.Pressure
open scoped Classical

variable {t : ℝ} {a b u v : ℕ}

theorem even_bound (ha : 0 < a) (hab : a < b) (ht : DistanceRate 2 1 t) :
    ∃ C : ℝ, 0 < C ∧ ∀ B N n : ℕ, N ≤ 2*3^n →
      ((starts B N (2*a) (2*b)).card : ℝ) ≤ (Saving.improved t)^n * C := by
  obtain ⟨C,hg⟩ := all_powers (f:=powerForm 0) (g:=powerForm a) (h:=powerForm b)
    (a:=0) (b:=a) (c:=b) rfl rfl rfl ha.ne (ha.trans hab).ne hab.ne ht
  refine ⟨C,hg.1,?_⟩
  intro B N n hlen
  refine le_trans ?_ (hg.2 1 1 n)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn _ _ (period_injection B N _ _ n hlen)
  intro e he
  obtain ⟨_,h0,ha,hb⟩ := mem_filter.mp he
  have hp := hit_even h0
  refine mem_boxes.mpr ⟨(4:Z3)^(e/2),⟨?_,four_pre _⟩,rfl⟩
  simp only [mem_triple, Form.atPoint, powerForm, pow_zero, one_mul, add_zero]
  rw [← pow_add, ← pow_add]
  exact ⟨hit_four h0 hp, hit_four ha (by omega), hit_four hb (by omega)⟩

theorem all_intervals (hu : 0 < u) (hv : u < v) (ht : DistanceRate 2 1 t) :
    ∃ C : ℝ, 0 < C ∧ ∀ B N n : ℕ, N ≤ 2*3^n →
      ((starts B N u v).card : ℝ) ≤ (Saving.improved t)^n * C := by
  by_cases h : ∃ B N, (starts B N u v).Nonempty
  · obtain ⟨B,N,e,he⟩ := h
    obtain ⟨_,h0,h1,h2⟩ := mem_filter.mp he
    have := hit_even h0
    have := hit_even h1
    have := hit_even h2
    obtain ⟨C,hC,hg⟩ := even_bound (a:=u/2) (b:=v/2) (by omega) (by omega) ht
    refine ⟨C,hC,?_⟩
    intro A M n hm
    have heq : starts A M u v = starts A M (2*(u/2)) (2*(v/2)) := by
      congr 1 <;> omega
    rw [heq]
    exact hg A M n hm
  refine ⟨1,zero_lt_one,?_⟩
  intro B N n _
  have h' := not_nonempty_iff_eq_empty.mp (show ¬ (starts B N u v).Nonempty from
    fun e => h ⟨B,N,e⟩)
  rw [h',card_empty,Nat.cast_zero,mul_one]
  exact (pow_pos (zero_lt_one.trans (Saving.improved_gt_one ht)) _).le

theorem strict_count (hu : 0 < u) (hv : u < v) :
    ∃ C : ℝ, 0 < C ∧ ∀ B N : ℕ, 0 < N →
      ((starts B N u v).card : ℝ) ≤ C *
        (((N+1)/2 : ℕ) : ℝ) ^ ((37618:ℝ)/100000) := by
  obtain ⟨t,h,_⟩ := unique_distance_rate 2 (show (0:ℝ)<1 by norm_num)
  obtain ⟨C,hC,hg⟩ := all_intervals hu hv h
  have hi := Saving.improved_gt_one h
  have ht := zero_lt_one.trans hi
  refine ⟨Saving.improved t*C,mul_pos ht hC,?_⟩
  intro B N hn
  let m := (N+1)/2
  let k := Nat.log 3 m
  have hp : 1 ≤ m := by dsimp [m]; omega
  have h₁ : (3:ℝ)^k ≤ m := by exact_mod_cast Nat.pow_log_le_self 3 (show m ≠ 0 by omega)
  have h₂ : m < 3^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) m
  have hl : N ≤ 2*3^(k+1) := by dsimp [m] at h₂; omega
  have eq : ((3:ℝ)^k)^(logb 3 (Saving.improved t)) = (Saving.improved t)^k := by
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3),mul_comm,rpow_mul_natCast (by norm_num),
      rpow_logb (by norm_num) (by norm_num) ht]
  have he : (Saving.improved t)^k ≤ (m:ℝ)^((37618:ℝ)/100000) := by
    rw [← eq]
    exact (rpow_le_rpow (by positivity) h₁ (logb_pos (by norm_num) hi).le).trans
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (Saving.improved_exponent h).le)
  refine (hg B N _ hl).trans ?_
  rw [pow_succ,mul_assoc,mul_comm ((Saving.improved t)^k)]
  exact mul_le_mul_of_nonneg_left he (mul_pos ht hC).le

end TritCantor.Delay
