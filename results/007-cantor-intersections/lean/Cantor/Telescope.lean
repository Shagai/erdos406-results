import Cantor.Payments

/-! Endpoint terms for the k interlaced masks and pointwise identities
for the two path products. -/
noncomputable section
namespace TritCantor.Delay
open Finset
open scoped Classical

def K : ℝ := 151288/100000
def G : ℝ := 53/50
def loss : ℝ := 3/4
def gain : ℝ := 4003/4000

theorem telescope (V : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (lo : ∀ i, c ≤ V i) (hi : ∀ i, V i ≤ 4*c) (b n k : ℕ) :
    1 ≤ 4^k * ∏ i ∈ Ico b (b+n), V (i+k) / V i := by
  have hp (i : ℕ) : 0 < V i := hc.trans_le (lo i)
  have hq (u v : ℕ) : 0 < ∏ i ∈ Ico u v, V i := prod_pos fun i _ => hp i
  rw [prod_div_distrib, ← mul_div_assoc,one_le_div (hq _ _)]
  have aux : (∏ i ∈ Ico b (b+n), V (i+k)) =
      ∏ i ∈ Ico (b+k) (b+n+k), V i := by
    rw [← prod_Ico_add]
    exact prod_congr rfl (fun i _ => by rw [Nat.add_comm])
  rw [aux]
  have hu : (∏ i ∈ Ico b (b+k), V i) ≤ 4^k * ∏ i ∈ Ico (b+n) (b+n+k), V i := by
    have h₁ : (∏ i ∈ Ico b (b+k), V i) ≤ ∏ _ ∈ Ico b (b+k), 4*c :=
      prod_le_prod (fun i _ => (hp i).le) (fun i _ => hi i)
    have h₂ : (∏ _ ∈ Ico (b+n) (b+n+k), c) ≤ ∏ i ∈ Ico (b+n) (b+n+k), V i :=
      prod_le_prod (fun _ _ => hc.le) (fun i _ => lo i)
    rw [prod_const,Nat.card_Ico,Nat.add_sub_cancel_left,mul_pow] at h₁
    rw [prod_const,Nat.card_Ico,Nat.add_sub_cancel_left] at h₂
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  apply le_of_mul_le_mul_right _ (hq (b+n) (b+n+k))
  rw [prod_Ico_consecutive V (by omega) (by omega),
    ← prod_Ico_consecutive V (show b ≤ b+k by omega) (show b+k ≤ b+n+k by omega)]
  rw [mul_comm _ (∏ i ∈ Ico (b+k) (b+n+k), V i),mul_comm ((4:ℝ)^k),mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (hq _ _).le

theorem first_eq (D : Sys) (x : Z3) (i : ℕ) :
    D.first x i = W (D.mask x (i+D.k)) / (W (D.mask x i) : ℝ) *
      (if ¬D.ok x i then (11/10:ℝ) else 1) / K := by
  unfold Sys.first pay fee K
  rw [step_mask,Nat.cast_mul]
  by_cases h : D.ok x i
  · rw [if_pos (row_ok.mpr h),if_neg (not_not.mpr h)]
    push_cast
    ring
  rw [if_neg (mt row_ok.mp h),if_pos h]
  push_cast
  ring

theorem second_eq (D : Sys) (S : Finset Z3) (N : ℕ) (x : Z3) (i : ℕ) :
    D.second S N x i = (U (D.mask x (i+D.k)) / (U (D.mask x i) : ℝ)) * G *
      (if D.debit S N x i then loss else 1) /
      (if D.credit S x i then loss else 1) / K := by
  unfold Sys.second price stepCost K G loss
  rw [step_mask,Nat.cast_mul,Nat.cast_mul]
  simp only [decide_eq_true_eq]
  split_ifs <;> push_cast <;> ring

variable {D : Sys} {x : Z3} {b n : ℕ} {X : Set Z3} {S : Finset Z3}

theorem first_path (D : Sys) (x : Z3) (b n : ℕ) :
    (11/10:ℝ) ^ (D.faults x (Ico b (b+n))).card ≤
    (4^D.k*K^n) * ∏ i ∈ Ico b (b+n), D.first x i := by
  have h := telescope (fun i => (W (D.mask x i):ℝ)) (show (0:ℝ)<1000000 by norm_num)
    (fun i => by dsimp only; exact_mod_cast (scales (D.mask x i)).1)
    (fun i => by norm_num; exact_mod_cast (scales (D.mask x i)).2.1) b n D.k
  simp_rw [first_eq]
  rw [prod_div_distrib,prod_mul_distrib,prod_const,Nat.card_Ico,Nat.add_sub_cancel_left,
    ← prod_filter,prod_const]
  have hk : K ≠ 0 := by unfold K;norm_num
  rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hk), ← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) h


theorem kpos : 0 < K := by unfold K;norm_num
theorem gpos : 0 < G := by unfold G;norm_num
theorem lpos : 0 < loss := by unfold loss;norm_num
theorem lle : loss ≤ 1 := by unfold loss;norm_num
theorem apos : 0 < gain := by unfold gain;norm_num

theorem charge_cost {d c e p : ℕ} (h : d ≤ c + (2*e+p)) {A B : ℝ}
    (ha : 1 ≤ A) (hb : 0 ≤ B) :
    loss^p * B * (loss^2)^e ≤ A*B*loss^d / loss^c := by
  rw [le_div_iff₀ (pow_pos lpos _),← pow_mul]
  have hl := pow_le_pow_of_le_one lpos.le lle h
  rw [pow_add,pow_add] at hl
  calc
    _ = B*(loss^c*(loss^(2*e)*loss^p)) := by ring
    _ ≤ B*loss^d := mul_le_mul_of_nonneg_left hl hb
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hb ha) (pow_pos lpos _).le

theorem Valid.second_path (v : Valid D X) (hs : ↑S ⊆ X)
    (hc : Common D S (Ico b (b+n))) (hx : x ∈ S) :
    loss^(D.m+2*D.k) * G^n * (loss^2)^(D.faults x (Ico b (b+n))).card ≤
    (4^D.k*K^n) * ∏ i ∈ Ico b (b+n), D.second S (b+n) x i := by
  have h := telescope (fun i => (U (D.mask x i):ℝ)) (show (0:ℝ)<10000000 by norm_num)
    (fun i => by dsimp only; exact_mod_cast (scales (D.mask x i)).2.2.1)
    (fun i => by norm_num; exact_mod_cast (scales (D.mask x i)).2.2.2) b n D.k
  simp_rw [second_eq]
  rw [prod_div_distrib,prod_const,Nat.card_Ico,Nat.add_sub_cancel_left,mul_assoc ((4:ℝ)^D.k) (K^n),
    mul_div_cancel₀ _ (pow_ne_zero n kpos.ne'),prod_div_distrib,prod_mul_distrib,
    prod_mul_distrib,prod_const,Nat.card_Ico,Nat.add_sub_cancel_left,← prod_filter,prod_const,
    ← prod_filter,prod_const,← mul_div_assoc,← mul_assoc ((4:ℝ)^D.k),← mul_assoc ((4:ℝ)^D.k)]
  exact charge_cost (v.total_charge hs hc hx) h (pow_pos gpos _).le

theorem Valid.fault_sum (v : Valid D X) (hs : ↑S ⊆ X) (hp : Within S (Ico b (b+n))) :
    (∑ x ∈ S, (11/10:ℝ)^(D.faults x (Ico b (b+n))).card) ≤ 4^D.k*K^n := by
  have h := sum_le_sum (s:=S) (fun x _ => first_path D x b n)
  rw [← mul_sum _ _ ((4:ℝ)^D.k*K^n)] at h
  have := kpos
  exact h.trans (mul_le_of_le_one_right (by positivity) (v.first_sum hs hp))

theorem Valid.fixed_sum (v : Valid D X) (hs : ↑S ⊆ X) (hp : Within S (Ico b (b+n)))
    (hc : Common D S (Ico b (b+n))) :
    (∑ x ∈ S, loss^(D.m+2*D.k) * G^n * (loss^2)^(D.faults x (Ico b (b+n))).card)
      ≤ 4^D.k*K^n := by
  have h := sum_le_sum (s:=S) (fun _ hx => v.second_path hs hc hx)
  rw [← mul_sum _ _ ((4:ℝ)^D.k*K^n)] at h
  have := kpos
  exact h.trans (mul_le_of_le_one_right (by positivity) (v.second_sum hs hp hc))

end TritCantor.Delay
