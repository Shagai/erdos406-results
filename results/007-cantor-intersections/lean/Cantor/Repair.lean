import Cantor.Deficit

/-! A repair at every site. Counting pairs after fixing the first word
avoids an explicit enumeration of the second word. -/
noncomputable section
namespace TritCantor.Saving
open Finset Erdos406Lab.Pressure Real
open scoped Classical

def offsets4 (k l : ℕ) (i : ℕ) : ℤ :=
  if i=0 then -l else if i=1 then -k else if i=2 then k else l

noncomputable def four (k l : ℕ) : Finset ℤ := {-(l:ℤ),-(k:ℤ),(k:ℤ),(l:ℤ)}
noncomputable def edits (a : ℤ) (k l : ℕ) : Finset ℤ := {a,a-2*k,a+l-3*k}
noncomputable def changeAt (A : Finset ℤ) (a : ℤ) (k l : ℕ) : Finset ℤ := insert a (A \ edits a k l)
def mult (J S A : Finset ℤ) : ℝ := 2 ^ (J \ blocked A S).card

variable {k l n : ℕ} {a : ℤ} {J S A : Finset ℤ}

theorem offsets_these (k l : ℕ) :
    offsets (offsets4 k l) (3+1) = four k l := by
  ext z
  simp only [mem_offsets,four,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,_,rfl⟩
    unfold offsets4
    split_ifs <;> omega
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨3,by decide,rfl⟩

theorem sorted4 (hk : 0 < k) (hl : k < l) : Sorted (offsets4 k l) 3 l l := by
  constructor
  · intro i j hi hj
    unfold offsets4
    split_ifs <;> omega
  · intro i _
    unfold offsets4
    split_ifs <;> omega

theorem make_bad (hk : 0 < k) (hl : l ≠ 3*k) (a : ℤ) (A : Finset ℤ) :
    reversal (offsets4 k l) (changeAt A a k l) (a+l-k) := by
  constructor
  · have h : (a+l-k)-offsets4 k l (0+1) ∈
        blocked (changeAt A a k l) (offsets (offsets4 k l) (0+1)) := by
      exact mem_blocked.mpr ⟨a,mem_insert_self _ _,_,mem_offsets.mpr ⟨0,by decide,rfl⟩,
        by simp [offsets4]⟩
    simp [tests,h]
  · apply decide_eq_true
    intro he
    obtain ⟨u,hu,v,hv,eq⟩ := mem_blocked.mp he
    obtain ⟨j,hj,rfl⟩ := mem_offsets.mp hv
    simp only [changeAt,edits,mem_insert,mem_sdiff,mem_singleton] at hu
    norm_num [offsets4] at eq
    split_ifs at eq <;> omega

theorem edits_card (a : ℤ) (k l : ℕ) : (edits a k l).card ≤ 3 := by
  unfold edits
  exact (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two))

theorem four_card (k l : ℕ) : (four k l).card ≤ 4 := by
  unfold four
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ (card_le_two))))

theorem mult_nonneg (J S A : Finset ℤ) : 0 ≤ mult J S A := by unfold mult; positivity

theorem half_total (F : Finset ℤ) :
    (F.card : ℝ)*2^F.card = 2 * ∑ A ∈ F.powerset, (A.card:ℝ) := by
  have h : (∑ A ∈ F.powerset, ((F \ A).card : ℝ)) =
      ∑ A ∈ F.powerset, (A.card:ℝ) := by
    have hsub (A : Finset ℤ) (_ : A ∈ F.powerset) : F \ A ∈ F.powerset :=
      mem_powerset.mpr sdiff_subset
    have hrev (A : Finset ℤ) (ha : A ∈ F.powerset) : F \ (F \ A) = A :=
      Finset.sdiff_sdiff_eq_self (mem_powerset.mp ha)
    exact sum_bij' (fun A _ => F \ A) (fun A _ => F \ A)
      hsub hsub hrev hrev (fun _ _ => rfl)
  rw [two_mul]
  conv_rhs => lhs; rw [← h]
  rw [← sum_add_distrib]
  have he : (∑ A ∈ F.powerset, (((F \ A).card : ℝ) + A.card)) =
      ∑ _ ∈ F.powerset, (F.card:ℝ) := by
    apply sum_congr rfl
    intro A hA
    exact_mod_cast card_sdiff_add_card_eq_card (mem_powerset.mp hA)
  rw [he,sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_comm]

theorem symmetric (k l : ℕ) (A B : Finset ℤ) :
    avoids (four k l) A B ↔ avoids (four k l) B A := by
  have swap (A B : Finset ℤ) (h : avoids (four k l) A B) : avoids (four k l) B A := by
    intro b hb a ha e
    have hn := h a ha b hb
    simp only [four,mem_insert,mem_singleton] at e hn
    omega
  exact ⟨swap _ _,swap _ _⟩

theorem balance (J : Finset ℤ) (k l : ℕ) :
    (∑ A ∈ J.powerset, ((J \ blocked A (four k l)).card : ℝ) * mult J (four k l) A)
      = 2 * ∑ A ∈ J.powerset, (A.card:ℝ) * mult J (four k l) A := by
  have partners (A : Finset ℤ) :
      J.powerset.filter (avoids (four k l) A) = (J \ blocked A (four k l)).powerset := by
    ext B
    rw [mem_filter,mem_powerset,mem_powerset,available]
  simp only [mult,half_total]
  rw [← mul_sum]
  congr 1
  simp_rw [← partners,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  have he : (∑ A ∈ J.powerset, if avoids (four k l) A B then (B.card:ℝ) else 0)
      = ∑ A ∈ J.powerset, if avoids (four k l) B A then (B.card:ℝ) else 0 := by
    apply sum_congr rfl
    intro A _
    rw [symmetric k l A B]
  rw [he,← sum_filter,partners,sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,
    Nat.cast_ofNat,mul_comm]

theorem occupancy (J : Finset ℤ) (k l : ℕ) :
    (J.card:ℝ)*(∑ A ∈ J.powerset, mult J (four k l) A) ≤
    6 * ∑ A ∈ J.powerset, (A.card:ℝ)*mult J (four k l) A := by
  have h (A : Finset ℤ) : J.card ≤ (J \ blocked A (four k l)).card + 4*A.card := by
    apply card_le_card_sdiff_add_card.trans
    apply Nat.add_le_add_left
    apply card_image_le.trans
    rw [card_product,mul_comm]
    exact Nat.mul_le_mul_right _ (four_card _ _)
  have hc (A : Finset ℤ) : (J.card:ℝ) ≤ ((J \ blocked A (four k l)).card:ℝ) + 4*A.card := by
    exact_mod_cast h A
  have he := sum_le_sum (s:=J.powerset) (fun A _ => mul_le_mul_of_nonneg_right (hc A)
    (mult_nonneg J (four k l) A))
  simp_rw [add_mul,mul_assoc (4:ℝ)] at he
  rw [sum_add_distrib,← mul_sum,← mul_sum (a:=4),balance] at he
  linarith only [he]


theorem mult_change (k l : ℕ) (a : ℤ) (J A : Finset ℤ) (h : a ∈ A) :
    mult J (four k l) A ≤ mult J (four k l) (changeAt A a k l) := by
  have sub : changeAt A a k l ⊆ A := insert_subset h sdiff_subset
  unfold mult
  apply pow_le_pow_right (by norm_num)
  apply card_le_card
  intro i hi
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hi
  refine mem_sdiff.mpr ⟨hj,?_⟩
  intro he
  obtain ⟨u,hu,v,hv,e⟩ := mem_blocked.mp he
  exact hn (mem_blocked.mpr ⟨u,sub hu,v,hv,e⟩)

theorem weighted_embedding {α β : Type} [DecidableEq α] [DecidableEq β]
    (X G : Finset α) (Y : Finset β) (V : α → ℝ) (f : α → α × β)
    (hi : Set.InjOn f ↑X) (sub : X.image f ⊆ G ×ˢ Y)
    (small : (Y.card : ℝ) ≤ 4) (hv : ∀ x, 0 ≤ V x)
    (hf : ∀ x ∈ X, V x ≤ V (f x).1) :
    (∑ a ∈ X, V a) ≤ 4 * ∑ a ∈ G, V a := by
  let W := fun p : α × β => V p.1
  calc
    _ ≤ ∑ x ∈ X, W (f x) := sum_le_sum hf
    _ = ∑ p ∈ X.image f, W p := (sum_image (f:=W) hi).symm
    _ ≤ ∑ p ∈ G ×ˢ Y, W p := sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => hv p.1)
    _ = (Y.card : ℝ) * ∑ x ∈ G, V x := by
      rw [sum_product,mul_sum]
      apply sum_congr rfl
      intro x _
      dsimp only [W]
      rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right small (sum_nonneg fun x _ => hv x)

theorem one_site (hk : 0 < k) (hl : l ≠ 3*k) (ha : a ∈ J) :
    (∑ A ∈ J.powerset, if a ∈ A then mult J (four k l) A else 0) ≤
    4 * (∑ A ∈ J.powerset, if reversal (offsets4 k l) A (a+l-k) then
      mult J (four k l) A else 0) := by
  let E := (edits a k l).erase a
  let V := fun A => mult J (four k l) A
  let X := J.powerset.filter (fun A => a ∈ A)
  let G := J.powerset.filter fun A => reversal (offsets4 k l) A (a+l-k)
  let f := fun A : Finset ℤ => (changeAt A a k l,A ∩ E)
  have sub : X.image f ⊆ G ×ˢ E.powerset := by
    intro p hp
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hp
    have hh := mem_powerset.mp (mem_filter.mp hA).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset ha (sdiff_subset.trans hh)),make_bad hk hl a A⟩,
      mem_powerset.mpr inter_subset_right⟩
  have small : (E.powerset.card : ℝ) ≤ 4 := by
    have bound : E.powerset.card ≤ 4 := by
      rw [card_powerset]
      have h : a ∈ edits a k l := mem_insert_self _ _
      have e := card_erase_add_one h
      have := edits_card a k l
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (show E.card ≤ 2 by dsimp [E];omega)
    exact_mod_cast bound
  have hin : Set.InjOn f ↑X := by
    intro A hA B hB h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    ext i
    by_cases hi : i = a
    · subst i
      exact iff_of_true (mem_filter.mp hA).2 (mem_filter.mp hB).2
    by_cases he : i ∈ edits a k l
    · have hi' : i ∈ E := mem_erase.mpr ⟨hi,he⟩
      simpa only [mem_inter,hi',and_true] using
        (show i ∈ A ∩ E ↔ i ∈ B ∩ E by rw [h2])
    simpa only [changeAt,mem_insert,hi,false_or,mem_sdiff,he,not_false_eq_true,and_true] using
      (show i ∈ changeAt A a k l ↔ i ∈ changeAt B a k l by rw [h1])
  rw [← sum_filter,← sum_filter]
  exact weighted_embedding X G E.powerset V f hin sub small (mult_nonneg J (four k l))
    (fun A hA => mult_change k l a J A (mem_filter.mp hA).2)
theorem shift_count (hl : k < l) (A : Finset ℤ) (n : ℕ) :
    ((sites n).filter (fun a => reversal (offsets4 k l) A (a+l-k))).card ≤
      countBad (offsets4 k l) A (n+(l+l)) := by
  apply card_le_card_of_injOn (fun a : ℤ => a+l-k)
  · intro a ha
    obtain ⟨h,hb⟩ := mem_filter.mp ha
    have := mem_sites.mp h
    exact mem_filter.mpr ⟨mem_sites.mpr (by omega),hb⟩
  intro a _ b _ h
  change a + (l:ℤ) - k = b + (l:ℤ) - k at h
  omega


theorem mean_bound (hk : 0 < k) (hl : k < l) (hne : l ≠ 3*k) (n : ℕ) :
    (n:ℝ) * (∑ A ∈ (sites n).powerset, mult (sites n) (four k l) A) ≤
    24 * (∑ A ∈ (sites n).powerset,
      countBad (offsets4 k l) A (n+(l+l)) * mult (sites n) (four k l) A) := by
  let V := mult (sites n) (four k l)
  have h := sum_le_sum (s:=sites n) (fun _ ha => one_site hk hne ha)
  rw [sum_comm,← mul_sum] at h
  have e : (∑ A ∈ (sites n).powerset, ∑ a ∈ sites n, if a ∈ A then V A else 0) =
      ∑ A ∈ (sites n).powerset, (A.card:ℝ)*V A := by
    apply sum_congr rfl
    intro A hA
    rw [sum_ite_mem,inter_eq_right.mpr (mem_powerset.mp hA),sum_const,nsmul_eq_mul]
  rw [e] at h
  have occ := occupancy (sites n) k l
  rw [card_sites] at occ
  refine (occ.trans (mul_le_mul_of_nonneg_left h (by norm_num))).trans ?_
  rw [← mul_assoc,show (6:ℝ)*4=24 by norm_num,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro A _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (shift_count hl A n)) (mult_nonneg _ _ _)

theorem exp_average {α : Type} (J : Finset α) (V : α → ℝ) (L : α → ℕ) (n : ℕ)
    (hv : ∀ a, 0 ≤ V a) (hm : (n:ℝ) * (∑ a ∈ J, V a) ≤ 24 * ∑ a ∈ J, L a * V a) :
    (∑ a ∈ J, V a) * exp (n * (1/675)) ≤
      ∑ a ∈ J, V a * exp (L a * (1/20)) := by
  let x : ℝ := n * (1/675)
  have h : (∑ a ∈ J, V a) ≤ ∑ a ∈ J, ((L a * (1/20) - x) + 1) * V a := by
    simp_rw [add_mul,one_mul,sub_mul,mul_assoc]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum]
    have he : (∑ a ∈ J, L a * ((1:ℝ)/20 * V a)) = 1/20 * (∑ a ∈ J, L a * V a) := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    rw [he]
    dsimp [x]
    have hn : 0 ≤ (n:ℝ) * (∑ a ∈ J, V a) :=
      mul_nonneg (by positivity) (sum_nonneg (fun a _ => hv a))
    linarith only [hm,hn]
  refine (mul_le_mul_of_nonneg_right h (exp_pos x).le).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro a _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_one_le_exp _) (hv a)) (exp_pos x).le).trans ?_
  rw [mul_comm (exp _) (V a),mul_assoc,← exp_add,sub_add_cancel]


end TritCantor.Saving
