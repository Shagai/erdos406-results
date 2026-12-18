import Cantor.Decimal

/-! Quantitative slack in the two-offset comparison when the two
distances are not in ratio three. We keep the forced padding sites. -/
noncomputable section
namespace TritCantor.Saving
open Finset Erdos406Lab.Pressure Erdos406Lab.Pressure.Rate Real
open scoped Classical

variable {t : ℝ}

theorem costIdentities (ht : DistanceRate 2 1 t) :
    cost 1 (t^2) 1 = t ∧ cost 1 (t^2) 0 * cost 1 (t^2) 2 = t^2 ∧
    7/4 ≤ cost 1 (t^2) 2 := by
  have h : Rate 3 1 1 (t^2) := square_rate ht
  have hm : (t^2 - 1) * cost 1 (t^2) 2 = t^2 := by
    have hd := h.cost_rec 2
    rw [show 2+1=3 by rfl,h.cost_last] at hd
    linarith only [hd]
  refine ⟨?_,by rw [h.cost_zero,hm],?_⟩
  · apply mul_right_cancel₀ (sub_pos.mpr h.gt_one).ne'
    have hd := h.cost_rec 0
    rw [h.cost_zero] at hd
    change (cost 1 (t^2) 1 - 1) * (t^2 - 1) = t^2*(t^2-1-1) at hd
    linarith only [hd,polynomial ht]
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr h.gt_one)
    rw [hm]
    have hu := (root_bracket ht).2
    have hp := pow_le_pow_left ht.2.1.le hu.le 2
    norm_num at hp
    linarith

theorem deficit (ht : DistanceRate 2 1 t) (b : ℕ → Bool)
    (h0 : b 0 = false) (h1 : b 1 = true) :
    num 1 (t^2) b 3 / den 1 (t^2) b 3 + 1 / den 1 (t^2) b 3 ≤ 19/20 * t^2 ∧
    num 1 (t^2) b 3 / den 1 (t^2) b 3 ≤ 19/20 * 2 := by
  have h : Rate 3 1 1 (t^2) := square_rate ht
  obtain ⟨hd,_,_⟩ := h.branch_invariant b 3
  obtain ⟨hfirst,hprod,hlo⟩ := costIdentities ht
  rw [← add_div,div_le_iff₀ hd,div_le_iff₀ hd]
  have ha : 151287/100000 ≤ t := by
    have := (root_bracket ht).1
    norm_num at this
    linarith
  have hl := pow_le_pow_left (by norm_num : (0:ℝ) ≤ 151287/100000) ha 3
  have hu := pow_le_pow_left ht.2.1.le (root_bracket ht).2.le 2
  have h3 := h.cost_last
  have hn : num 1 (t^2) b 3 = t^2 * (if b 2 then 2 else 1) := by
    unfold num
    rw [prod_range_succ,prod_range_succ,prod_range_succ]
    norm_num [h0,h1,h3,← mul_assoc,hprod]
  have he : den 1 (t^2) b 3 = t * (if b 2 then cost 1 (t^2) 2 else 1) := by
    unfold den
    rw [prod_range_succ,prod_range_succ,prod_range_succ]
    norm_num [h0,h1,hfirst]
  rw [hn,he]
  have htp := ht.2.1
  norm_num at hl hu
  cases b 2
  · simp only [Bool.false_eq_true,↓reduceIte,mul_one]
    constructor <;> linarith only [ha,hl,hu]
  · simp only [↓reduceIte]
    have hv := mul_le_mul_of_nonneg_left hlo htp.le
    have hx := mul_le_mul_of_nonneg_left hlo (pow_nonneg htp.le 3)
    constructor <;> linarith only [ha,hl,hu,hv,hx]


def reversal (s : ℕ → ℤ) (A : Finset ℤ) (i : ℤ) : Prop :=
  tests s A i 0 = false ∧ tests s A i 1 = true

def bump (s : ℕ → ℤ) (A : Finset ℤ) (i : ℤ) : ℝ :=
  if reversal s A i then exp (1/20) else 1

def countBad (s : ℕ → ℤ) (A : Finset ℤ) (N : ℕ) : ℕ :=
  ((sites N).filter (reversal s A)).card

theorem bump_product (s : ℕ → ℤ) (A : Finset ℤ) (N : ℕ) :
    (∏ i ∈ sites N, bump s A i) = exp (countBad s A N * (1/20)) := by
  unfold bump
  rw [← prod_filter (reversal s A) (fun _ => exp (1/20)),prod_const,exp_nat_mul]
  rfl

variable {s : ℕ → ℤ} {M : ℕ}

theorem bump_past (hs : Sorted s 3 M M) (A : Finset ℤ) {i j : ℤ} (h : i ≤ j) :
    bump s (insert j A) i = bump s A i := by
  simp only [bump,reversal,tests_insert hs A h (show 0 ∈ range 3 by decide),
    tests_insert hs A h (show 1 ∈ range 3 by decide)]
  split_ifs <;> rfl

theorem bump_pos (s : ℕ → ℤ) (A : Finset ℤ) (i : ℤ) : 0 < bump s A i :=
  ite_pos (exp_pos _) zero_lt_one

theorem inflate {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ 19/20*y) :
    x * exp (1/20) ≤ y := by
  have he : exp (1/20) ≤ 20/19 := by
    apply le_trans (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    norm_num
  exact (mul_le_mul_of_nonneg_left he hx).trans (by linarith only [h])

theorem bumped_sum (hs : Sorted s 3 M M) (ht : DistanceRate 2 1 t) (n p : ℕ) :
    (∑ A ∈ (sites n).powerset, ∏ i ∈ sites (n+p),
      weight s 3 1 (t^2) A i * bump s A i) ≤ (t^2)^n * 2^p := by
  have h : Rate 3 1 1 (t^2) := square_rate ht
  have hi (A : Finset ℤ) :
      (∏ i ∈ sites (n+p), weight s 3 1 (t^2) A i * bump s A i) =
        ∏ i ∈ range (n+p), weight s 3 1 (t^2) A (i : ℤ) * bump s A (i : ℤ) := by
    apply prod_image
    exact fun _ _ _ _ he => Int.ofNat_injective he
  have wn (A : Finset ℤ) (i : ℤ) : 0 ≤ weight s 3 1 (t^2) A i := by
    obtain ⟨hd, hn, _⟩ := h.branch_invariant (tests s A i) 3
    exact div_nonneg (ite_nonneg h.x_pos.le hn.le) hd.le
  simp_rw [hi]
  apply bound_tree (fun A i => weight s 3 1 (t^2) A (i : ℤ) * bump s A (i : ℤ))
    (t^2) 2 h.pos.le (by norm_num)
  · exact fun A i => mul_nonneg (wn A _) (bump_pos _ _ _).le
  · intro A i j hij
    rw [weight_insert hs A (by omega),bump_past hs A (by omega)]
  · intro A i hnot
    have hp := add_nonneg (wn A (i:ℤ)) (wn (insert (i:ℤ) A) (i:ℤ))
    rw [bump_past hs A le_rfl,← add_mul]
    simp only [weight,top,hnot,↓reduceIte,mem_insert_self,den_insert hs A le_rfl] at hp ⊢
    unfold bump
    split
    · rename_i rev
      exact inflate hp (deficit ht _ rev.1 rev.2).1
    · rw [mul_one]
      exact h.branch_sum _
  · intro A i hnot
    have hp := wn A (i:ℤ)
    simp only [weight,top,hnot,↓reduceIte] at hp ⊢
    unfold bump
    split
    · rename_i rev
      exact inflate hp (deficit ht _ rev.1 rev.2).2
    · rw [mul_one]
      simpa only [one_add_one_eq_two] using h.zero_branch (tests s A (i:ℤ))

end TritCantor.Saving
