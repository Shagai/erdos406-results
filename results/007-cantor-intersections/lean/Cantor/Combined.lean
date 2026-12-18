import Cantor.Recoding

/-! Combine both estimates at the cut n = 125 times the defect count.
All comparisons have rational certificates. -/
noncomputable section
namespace TritCantor.Delay
open Finset Real Erdos406Lab.Pressure

theorem high : gain^125 ≤ 11/10 := by
  have h : gain^5 ≤ 10038/10000 := by unfold gain; norm_num
  rw [show 125 = 5*25 by rfl,pow_mul]
  exact (pow_le_pow_left (pow_pos apos _).le h 25).trans (by norm_num)

theorem low : (gain/recordRate)^125 ≤ loss^2*catalog := by
  have hp : 0 < gain/recordRate := by unfold gain recordRate G catalog;norm_num
  have h : (gain/recordRate)^5 ≤ 39/50 := by unfold gain recordRate G catalog;norm_num
  rw [show 125 = 5*25 by rfl,pow_mul]
  apply le_trans (pow_le_pow_left (pow_pos hp _).le h 25)
  unfold loss catalog
  norm_num

theorem both_prices (n d p : ℕ) : loss^p*gain^n ≤
    (11/10:ℝ)^d + loss^p*recordRate^n*(loss^2*catalog)^d := by
  have hp : 0 < recordRate := by unfold recordRate G catalog; norm_num
  have hl := lpos
  have hc : 0 < catalog := by unfold catalog;norm_num
  by_cases e : n ≤ 125*d
  · apply le_add_of_le_of_nonneg _ (by positivity)
    calc
      _ ≤ gain^(125*d) := (mul_le_of_le_one_left (pow_pos apos _).le
        (pow_le_one _ hl.le lle)).trans (pow_le_pow_right (by unfold gain;norm_num) e)
      _ ≤ _ := by
        rw [pow_mul]
        exact pow_le_pow_left (pow_pos apos _).le high _
  apply le_add_of_nonneg_of_le (by positivity)
  have h := (pow_le_pow_of_le_one (div_pos apos hp).le
    (show gain/recordRate ≤ 1 by unfold gain recordRate G catalog;norm_num) (le_of_not_ge e))
  rw [pow_mul] at h
  have hh := h.trans (pow_le_pow_left (by have := apos; positivity) low d)
  rw [div_pow,div_le_iff₀ (pow_pos hp _),mul_comm] at hh
  rw [mul_assoc (loss^p)]
  exact mul_le_mul_of_nonneg_left hh (pow_pos hl _).le

theorem base_lt {t : ℝ} (ht : DistanceRate 2 1 t) : K/gain ≤ Saving.improved t := by
  have he : exp (1/1350) ≤ 1/(1-1/1350) :=
    exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  rw [Saving.improved,le_div_iff₀ (exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left he (div_pos kpos apos).le)
  exact le_trans (by unfold K gain;norm_num) (root_bracket ht).1.le

def overhead (k m : ℕ) : ℝ := 2*4^k / loss^(m+2*k)

theorem overhead_pos (k m : ℕ) : 0 < overhead k m := by
  have := lpos
  unfold overhead
  positivity

variable {D : Sys} {b n : ℕ} {X : Set Z3} {S : Finset Z3}

theorem Valid.sample (v : Valid D X) (hs : ↑S ⊆ X) (hp : Within S (Ico b (b+n))) :
    (S.card : ℝ) ≤ (K/gain)^n * overhead D.k D.m := by
  have h := sum_le_sum (s:=S) (fun x _ => both_prices n
    (D.faults x (Ico b (b+n))).card (D.m+2*D.k))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  have he := h.trans (add_le_add (v.fault_sum hs hp) (v.record_sum hs hp))
  rw [← two_mul] at he
  have hpos := mul_pos (pow_pos lpos (D.m+2*D.k)) (pow_pos apos n)
  apply le_of_mul_le_mul_right _ hpos
  apply he.trans
  rw [overhead,div_pow]
  have hg := (pow_pos apos n).ne'
  have hl := (pow_pos lpos (D.m+2*D.k)).ne'
  exact le_of_eq (by field_simp;ring)

theorem Valid.growth (v : Valid D X) {t : ℝ} (ht : DistanceRate 2 1 t) :
    Growth X (Saving.improved t) (overhead D.k D.m) := by
  refine growth_of_samples (overhead_pos _ _) ?_
  intro S b n hs hp
  exact (v.sample hs (of_spans hp)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left (div_pos kpos apos).le (base_lt ht) _)
      (overhead_pos _ _).le)

end TritCantor.Delay
