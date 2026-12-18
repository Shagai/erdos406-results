import Cantor.Charge

/-! Sum of path weights without a measurability assumption. At a fork we
bound every pair of continuations, so the maxima in its two children may
be taken independently. -/
noncomputable section
namespace TritCantor.Delay
open Finset Erdos406Lab.Pressure
open scoped Classical

def Within (S : Finset Z3) (I : Finset ℕ) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i ∈ I, dist x y = rad i

variable {S T : Finset Z3} {X : Set Z3} {f : Form} {I : Finset ℕ}
  {b n : ℕ} {w : Z3 → ℕ → ℝ}

theorem Within.mono (hs : T ⊆ S) (h : Within S I) : Within T I :=
  fun x hx y hy => h x (hs hx) y (hs hy)

theorem of_spans (hp : Spans S b (sites n)) : Within S (Ico b (b+n)) := by
  intro x hx y hy h
  obtain ⟨i,hi,e⟩ := hp x hx y hy h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have := mem_range.mp hj
  exact ⟨idx b (j:ℤ),mem_Ico.mpr (by simp [idx,this]),e⟩

theorem weighted_part (w : Z3 → ℕ → ℝ) (T : Finset Z3) (I : Finset ℕ) (i : ℕ)
    (wn : ∀ x ∈ T, ∀ a ∈ insert i I, 0 ≤ w x a)
    (h : (∑ x ∈ T, ∏ j ∈ I, w x j) ≤ 1) (hi : i ∉ I)
    (u : ℝ) (hu : 0 ≤ u) (hm : ∀ x ∈ T, w x i ≤ u) :
    (∑ x ∈ T, ∏ j ∈ insert i I, w x j) ≤ u := by
  refine le_trans ?_ (mul_le_of_le_one_right hu h)
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rw [prod_insert hi]
  exact mul_le_mul_of_nonneg_right (hm x hx)
    (prod_nonneg (fun j hj => wn x hx j (mem_insert_of_mem hj)))

theorem mass (hf : Works f X) (hs : ↑S ⊆ X) (hp : Within S I)
    (hn : ∀ x ∈ S, ∀ i ∈ I, 0 ≤ w x i ∧ w x i ≤ 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, ∀ i ∈ I, dist x y = rad i → w x i+w y i ≤ 1) :
    (∑ x ∈ S, ∏ j ∈ I, w x j) ≤ 1 := by
  induction I using Finset.induction_on_min generalizing S with
  | h0 =>
    have h : S.card ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy => by_contra fun ne => ?_
      obtain ⟨i,hi,_⟩ := hp x hx y hy ne
      simp at hi
    simpa using (Nat.cast_le.mpr h : (S.card:ℝ) ≤ (↑(1:ℕ):ℝ))
  | step i I hm ih =>
    let z := fun x => trit (f x) i = 0
    let L := S.filter z
    let R := S.filter (fun x => ¬ z x)
    have hL : L ⊆ S := filter_subset _ _
    have hR : R ⊆ S := filter_subset _ _
    have hi : i ∉ I := fun h => lt_irrefl _ (hm i h)
    have split (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
        dist x y = rad i ↔ ¬(z x ↔ z y) := by
      have hle : dist (f x) (f y) ≤ rad i := by
        rw [f.iso]
        by_cases e : x = y
        · rw [e,dist_self]; exact (rad_pos _).le
        obtain ⟨j,hj,h⟩ := hp x hx y hy e
        rw [h]
        apply rad_decreasing.antitone
        rcases mem_insert.mp hj with rfl|hj
        · exact le_rfl
        exact (hm _ hj).le
      rw [← f.iso x y,split_iff hle]
      have := hf x (hs hx) i
      have := hf y (hs hy) i
      dsimp [z]
      omega
    have part (T) (ht : T ⊆ S) (hz : ∀ x ∈ T, ∀ y ∈ T, z x ↔ z y)
        (u : ℝ) (hu : 0 ≤ u) (hb : ∀ x ∈ T, w x i ≤ u) :
        (∑ x ∈ T, ∏ j ∈ insert i I, w x j) ≤ u := by
      have hpt : Within T I := by
        intro x hx y hy ne
        obtain ⟨j,hj,eq⟩ := hp x (ht hx) y (ht hy) ne
        rcases mem_insert.mp hj with rfl|h
        · exact False.elim ((split x (ht hx) y (ht hy)).mp eq (hz x hx y hy))
        exact ⟨j,h,eq⟩
      exact weighted_part w T I i (fun x hx j hj => (hn x (ht hx) j hj).1)
        (ih (fun _ h => hs (ht h)) hpt (fun x hx j hj => hn x (ht hx) j (mem_insert_of_mem hj))
          (fun x hx y hy j hj => hc x (ht hx) y (ht hy) j (mem_insert_of_mem hj))) hi u hu hb
    have left := part L hL (fun _ hx _ hy => iff_of_true (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    have right := part R hR (fun _ hx _ hy => iff_of_false (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    rw [← sum_filter_add_sum_filter_not S z]
    by_cases hl : L.Nonempty
    · obtain ⟨x,hx,hmx⟩ := L.exists_max_image (fun t => w t i) hl
      by_cases hr : R.Nonempty
      · obtain ⟨y,hy,hmy⟩ := R.exists_max_image (fun t => w t i) hr
        have he := (split x (hL hx) y (hR hy)).mpr
          (fun e => (mem_filter.mp hy).2 (e.mp (mem_filter.mp hx).2))
        exact le_trans (add_le_add (left (w x i) (hn x (hL hx) i (mem_insert_self _ _)).1 hmx)
          (right (w y i) (hn y (hR hy) i (mem_insert_self _ _)).1 hmy))
            (hc x (hL hx) y (hR hy) i (mem_insert_self _ _) he)
      rw [show S.filter (fun x => ¬ z x) = ∅ from not_nonempty_iff_eq_empty.mp hr,
        sum_empty,add_zero]
      exact left 1 zero_le_one fun x h => (hn x (hL h) i (mem_insert_self _ _)).2
    rw [show S.filter z = ∅ from not_nonempty_iff_eq_empty.mp hl,sum_empty,zero_add]
    exact right 1 zero_le_one fun x h => (hn x (hR h) i (mem_insert_self _ _)).2

end TritCantor.Delay
