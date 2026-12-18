import Cantor.Repair

/-! A uniform, strict two-distance bound at every finite scale. -/
noncomputable section
namespace TritCantor.Saving
open Finset Erdos406Lab.Pressure Real
open scoped Classical

variable {k l : ℕ} {t : ℝ}

theorem saved_pairs (hk : 0 < k) (hl : k < l) (hne : l ≠ 3*k)
    (ht : DistanceRate 2 1 t) (n : ℕ) :
    pairs (sites n) (four k l) 1 1 * exp (n * (1/675)) ≤ (t^2)^n * 2^(l+l) := by
  have hs := sorted4 hk hl
  have h : Rate 3 1 1 (t^2) := square_rate ht
  have eq : pairs (sites n) (four k l) 1 1 =
      ∑ A ∈ (sites n).powerset, mult (sites n) (four k l) A := by
    rw [pairs_sum]
    simp only [mult,one_pow,one_mul,one_add_one_eq_two]
  rw [eq]
  refine (exp_average _ _ (fun A => countBad (offsets4 k l) A (n+(l+l))) n
    (mult_nonneg _ _) (mean_bound hk hl hne n)).trans (le_trans ?_ (bumped_sum hs ht n (l+l)))
  apply sum_le_sum
  intro A hA
  have ha := mem_powerset.mp hA
  rw [prod_mul_distrib,bump_product,word_product hs h ha,offsets_these,one_pow,one_mul,
    one_add_one_eq_two]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  unfold mult
  apply pow_le_pow_right (by norm_num : (1:ℝ) ≤ 2)
  apply available_le _ ha
  intro z hz
  simp only [four,mem_insert,mem_singleton] at hz
  omega

noncomputable def double (k l : ℕ) : Finset ℤ := {(k:ℤ),(l:ℤ)}
def improved (t : ℝ) : ℝ := t / exp (1/1350)

theorem saved_single (hk : 0 < k) (hl : k < l) (hne : l ≠ 3*k)
    (ht : DistanceRate 2 1 t) (n : ℕ) :
    (((sites n).powerset.filter (fun A => avoids (double k l) A A)).card : ℝ)
      ≤ (improved t)^n * 2^l := by
  have he : signedDistances (double k l) = four k l := by
    ext
    simp [signedDistances,double,four,or_assoc,or_left_comm,or_comm]
  have hh := Cover.double_cover_directed (sites n) (signedDistances (double k l)) 1 zero_le_one
  rw [single_signed,he] at hh
  have h := (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans
    (saved_pairs hk hl hne ht n)
  have E : exp (n*(1/675)) = (exp (1/1350)^n)^2 := by
    rw [← exp_nat_mul,sq,← exp_add]
    congr 1
    ring
  rw [E,← mul_pow,← pow_mul,Nat.mul_comm 2 n,pow_mul,pow_add,← sq,← mul_pow] at h
  have hnn := mul_nonneg (pow_nonneg ht.2.1.le n) (show (0:ℝ) ≤ 2^l by positivity)
  have h' := (le_abs_self _).trans ((sq_le_sq.mp h).trans (abs_of_nonneg hnn).le)
  unfold improved
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  simpa only [single,one_pow,sum_boole] using h'


theorem improved_gt_one (ht : DistanceRate 2 1 t) : 1 < improved t := by
  unfold improved
  rw [lt_div_iff (exp_pos _),one_mul]
  apply lt_trans _ (root_bracket ht).1
  apply lt_of_le_of_lt (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  norm_num

theorem improved_exponent (ht : DistanceRate 2 1 t) :
    logb 3 (improved t) < 37618/100000 := by
  have l3 : 0 < log 3 := log_pos (by norm_num)
  have hp : log 3 < 11/10 := by
    apply (log_lt_iff_lt_exp (by norm_num : (0:ℝ)<3)).mpr
    apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [sum_range_succ,Nat.factorial]
  have hu := (exponent_bracket ht).2
  unfold logb at hu ⊢
  rw [div_lt_iff l3] at hu ⊢
  rw [improved,log_div ht.2.1.ne' (exp_pos _).ne',log_exp]
  norm_num at hu
  linarith only [hp,hu,l3]

variable {X : Set Z3} {f : Form}

theorem two_levels (hf : Works f X) (hk : 0 < k) (hl : k < l)
    (hne : l ≠ 3*k) (bk : Block X k) (bl : Block X l) (ht : DistanceRate 2 1 t) :
    Growth X (improved t) (2^l) := by
  have hd : ∀ a ∈ double k l, 0 < a ∧ Block X a.toNat := by
    intro a ha
    simp only [double,mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨by omega,by simpa⟩
    · exact ⟨by omega,by simpa⟩
  refine growth_of_samples (by positivity) ?_
  intro S m n hs hp
  have h := marking hf hs hd (fun _ h => (mem_sites.mp h).1) hp
  refine le_trans ?_ (saved_single hk hl hne ht n)
  apply Nat.cast_le.mpr
  refine h.trans (card_le_card ?_)
  intro A ha
  obtain ⟨h,_,_,havoid⟩ := mem_patterns.mp ha
  exact mem_filter.mpr ⟨mem_powerset.mpr h,havoid⟩

theorem gap_growth {g p q : Form} (hf : Works f X) (hg : Works g X)
    (hp : Works p X) (hq : Works q X) (hk : 0 < k) (hl : k < l) (hne : l ≠ 3*k)
    (hfg : Gap f g k) (hpq : Gap p q l) (ht : DistanceRate 2 1 t) :
    Growth X (improved t) (2^l) :=
  two_levels hf hk hl hne (block_pair hf hg hk hfg) (block_pair hp hq (hk.trans hl) hpq) ht

theorem gap_dimension {g p q : Form} (hf : Works f X) (hg : Works g X)
    (hp : Works p X) (hq : Works q X) (hk : 0 < k) (hl : k < l) (hne : l ≠ 3*k)
    (hfg : Gap f g k) (hpq : Gap p q l) :
    assouadDim X ≤ ENNReal.ofReal (37618/100000) := by
  obtain ⟨t,ht,_⟩ := unique_distance_rate 2 (show (0:ℝ)<1 by norm_num)
  exact ((gap_growth hf hg hp hq hk hl hne hfg hpq ht).assouad (improved_gt_one ht)).trans
    (ENNReal.ofReal_le_ofReal (improved_exponent ht).le)

end TritCantor.Saving
