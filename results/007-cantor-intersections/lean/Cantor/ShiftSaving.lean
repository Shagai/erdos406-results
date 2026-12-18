import Cantor.Saving

/-! A strict bound including the common-level case, stated directly for
ordinary integer exponents. -/
noncomputable section
namespace TritCantor.Saving
open Finset Erdos406Lab.Pressure Real
open scoped Classical

variable {k l r a b : ℕ} {t : ℝ} {f g h : Form}

theorem improved_lower (ht : DistanceRate 2 1 t) : 3/2 ≤ improved t := by
  unfold improved
  rw [le_div_iff₀ (exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left
    (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)) (by norm_num))
  exact le_trans (by norm_num) (root_bracket ht).1.le

theorem triple_strict (hk : 0 < k) (hl : 0 < l) (hr : 0 < r)
    (fg : Gap f g k) (fh : Gap f h l) (gh : Gap g h r)
    (hne : max k (max l r) ≠ 3*min k (min l r)) (ht : DistanceRate 2 1 t) :
    Growth (triple f g h) (improved t) (2^max k (max l r)) := by
  have hf : Works f (triple f g h) := fun _ hx => hx.1
  have hg : Works g (triple f g h) := fun _ hx => hx.2.1
  have hh : Works h (triple f g h) := fun _ hx => hx.2.2
  have hb (s : ℕ) (hs : s=k ∨ s=l ∨ s=r) : Block (triple f g h) s := by
    rcases hs with rfl|rfl|rfl
    · exact block_pair hf hg hk fg
    · exact block_pair hf hh hl fh
    · exact block_pair hg hh hr gh
  by_cases hd : min k (min l r) < max k (max l r)
  · exact two_levels hf (by omega) hd hne (hb _ (by omega)) (hb _ (by omega)) ht
  have e₁ : l = k := by omega
  have e₂ : r = k := by omega
  subst l r
  rw [max_self,max_self]
  refine growth_of_samples (by positivity) ?_
  intro S m n hs hp
  have ha := half_bound hf hs hp (both_triple hf hg hh hk fg fh gh)
  have ht' : 0 < improved t := zero_lt_one.trans (improved_gt_one ht)
  exact half_to_real _ _ _ ha ht'
    (le_trans (by norm_num : (2:ℝ) ≤ (3/2:ℝ)^2)
      (pow_le_pow_left (by norm_num) (improved_lower ht) 2))

def shallow (a b : ℕ) := 1 + min (padicValNat 3 a)
    (min (padicValNat 3 b) (padicValNat 3 (b-a)))

theorem power_growth (ha : 0 < a) (hab : a < b) (hne : depth a b ≠ 3*shallow a b)
    (ht : DistanceRate 2 1 t) :
    Growth (triple (powerForm 0) (powerForm a) (powerForm b)) (improved t) (2^depth a b) := by
  have hk : 0 < 1+padicValNat 3 (a-0) := by omega
  have hl : 0 < 1+padicValNat 3 (b-0) := by omega
  have hr : 0 < 1+padicValNat 3 (b-a) := by omega
  have h := triple_strict (t:=t) hk hl hr (gap_power ha) (gap_power (ha.trans hab)) (gap_power hab)
  have hm : max (1+padicValNat 3 (a-0)) (max (1+padicValNat 3 (b-0))
      (1+padicValNat 3 (b-a))) = depth a b := by
    simp only [depth,Nat.sub_zero]
    omega
  rw [hm] at h
  apply h _ ht
  simp only [Nat.sub_zero]
  unfold shallow at hne
  omega

theorem starts_strict (ha : 0 < a) (hab : a < b) (hne : depth a b ≠ 3*shallow a b)
    (ht : DistanceRate 2 1 t) (B N n : ℕ) (hlen : N ≤ 2*3^n) :
    ((starts B N (2*a) (2*b)).card : ℝ) ≤ (improved t)^n * 2^depth a b := by
  have hd := power_growth ha hab hne ht
  refine le_trans ?_ (hd.2 1 1 n)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn _ _ (period_injection B N _ _ n hlen)
  intro e he
  obtain ⟨_,h0,ha,hb⟩ := mem_filter.mp he
  have hp := hit_even h0
  refine mem_boxes.mpr ⟨(4:Z3)^(e/2),⟨?_,four_pre _⟩,rfl⟩
  simp only [mem_triple, Form.atPoint, powerForm, pow_zero, one_mul, add_zero]
  rw [← pow_add, ← pow_add]
  exact ⟨hit_four h0 hp, hit_four ha (by omega), hit_four hb (by omega)⟩


theorem rounded_strict (ha : 0 < a) (hab : a < b) (hne : depth a b ≠ 3*shallow a b)
    (B N : ℕ) (hn : 0 < N) :
    ((starts B N (2*a) (2*b)).card : ℝ) ≤
      (1512876396865 / 10^12) * 2 ^ depth a b *
      (((N+1)/2 : ℕ) : ℝ) ^ ((37618:ℝ)/100000) := by
  obtain ⟨t,h,_⟩ := unique_distance_rate 2 (show (0:ℝ)<1 by norm_num)
  let m := (N+1)/2
  let k := Nat.log 3 m
  have hp : 1 ≤ m := by dsimp [m]; omega
  have h₁ : (3:ℝ)^k ≤ m := by exact_mod_cast Nat.pow_log_le_self 3 (show m ≠ 0 by omega)
  have h₂ : m < 3^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) m
  have hl : N ≤ 2*3^(k+1) := by dsimp [m] at h₂; omega
  have hi := improved_gt_one h
  have ht : 0 < improved t := zero_lt_one.trans hi
  have hub : improved t ≤ 1512876396865/10^12 := by
    apply le_trans _ (root_bracket h).2.le
    exact div_le_self h.2.1.le (one_le_exp (by norm_num))
  have eq : ((3:ℝ)^k)^(logb 3 (improved t)) = (improved t)^k := by
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3),mul_comm,rpow_mul_natCast (by norm_num),
      rpow_logb (by norm_num) (by norm_num) ht]
  have he : (improved t)^k ≤ (m:ℝ)^((37618:ℝ)/100000) := by
    rw [← eq]
    exact (rpow_le_rpow (by positivity) h₁ (logb_pos (by norm_num) hi).le).trans
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (improved_exponent h).le)
  refine (starts_strict ha hab hne h B N _ hl).trans ?_
  rw [pow_succ, mul_assoc, mul_comm ((improved t)^k)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hub (by positivity))
    he (pow_nonneg ht.le k) (by positivity)

/-- The template of the three known hits, without a claim of uniqueness. -/
theorem known_template (B N : ℕ) (hn : 0 < N) :
    ((starts B N 2 8).card : ℝ) ≤
      (1512876396865 / 10^12) * 4 *
      (((N+1)/2 : ℕ) : ℝ) ^ ((37618:ℝ)/100000) := by
  have hv : padicValNat 3 1 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hw : padicValNat 3 4 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have hd : depth 1 4 = 2 := by
    rw [depth,hv,hw,show 4-1=3 by rfl,padicValNat.self (by decide)]
    rfl
  have hs : shallow 1 4 = 1 := by rw [shallow,hv]; simp
  have h := rounded_strict (by decide : 0 < 1) (by decide : 1 < 4)
    (by rw [hd,hs]; decide) B N hn
  rw [hd,show (2:ℝ)^2=4 by norm_num] at h
  exact h

end TritCantor.Saving
