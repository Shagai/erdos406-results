import Cantor.Patterns

/-! The three-way slope split gives a stronger bound, by the number of
branching levels seen from each individual leaf. -/
noncomputable section
namespace TritCantor
open Finset Erdos406Lab.Pressure
open scoped Classical

def path (S : Finset Z3) (m : ℕ) (I : Finset ℤ) (x : Z3) : Finset ℤ :=
  I.filter (fun i => ∃ y ∈ S, dist x y = rad (idx m i))

variable {X : Set Z3} {S T L R : Finset Z3} {m n b k : ℕ} {I : Finset ℤ}
  {f : Form} {x : Z3} {i : ℤ}

theorem path_mono (hs : T ⊆ S) : path T m I x ⊆ path S m (insert i I) x := by
  intro j hj
  obtain ⟨h,y,hy,e⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_insert_of_mem h,y,hs hy,e⟩

theorem path_drop (ht : T ⊆ S) (h : ∀ j ∈ I, i < j)
    (he : ∃ y ∈ S, dist x y = rad (idx m i)) :
    (path T m I x).card < (path S m (insert i I) x).card := by
  have hl : insert i (path T m I x) ⊆ path S m (insert i I) x :=
    insert_subset (mem_filter.mpr ⟨mem_insert_self _ _,he⟩) (path_mono ht)
  have hni : i ∉ path T m I x := fun hi => lt_irrefl i (h _ (mem_filter.mp hi).1)
  have hc := card_le_card hl
  rw [card_insert_of_not_mem hni] at hc
  exact hc

theorem tree_capacity (hf : Works f X) (hs : ↑S ⊆ X)
    (hn : ∀ i ∈ I, 0 ≤ i) (hp : Spans S m I)
    (hc : ∀ x ∈ S, (path S m I x).card ≤ b) : S.card ≤ 2^b := by
  induction I using Finset.induction_on_min generalizing S b with
  | h0 => exact (singleton_case hp).trans (Nat.one_le_pow _ _ (by decide))
  | step i I hm ih =>
    have hi := hn _ (mem_insert_self i I)
    have hn' : ∀ j ∈ I, 0 ≤ j := fun j hj => hn _ (mem_insert_of_mem hj)
    obtain ⟨L,R,hl,hr,eq,hL,hR,cr⟩ := partition_sample hf hs hi hm hp
    rw [eq]
    by_cases le : L.Nonempty
    · by_cases re : R.Nonempty
      · obtain ⟨u,hu⟩ := le
        obtain ⟨v,hv⟩ := re
        have dl (x) (hx : x ∈ L) : (path L m I x).card < b :=
          (path_drop hl hm ⟨v,hr hv,cr x hx v hv⟩).trans_le (hc x (hl hx))
        have dr (x) (hx : x ∈ R) : (path R m I x).card < b :=
          (path_drop hr hm ⟨u,hl hu,(dist_comm _ _).trans (cr u hu x hx)⟩).trans_le (hc x (hr hx))
        cases b with
        | zero => exact False.elim (Nat.not_lt_zero _ (dl u hu))
        | succ b =>
          rw [pow_succ, Nat.mul_two]
          exact Nat.add_le_add (ih (fun _ h => hs (hl h)) hn' hL (fun x hx => Nat.le_of_lt_succ (dl x hx)))
            (ih (fun _ h => hs (hr h)) hn' hR (fun x hx => Nat.le_of_lt_succ (dr x hx)))
      · rw [not_nonempty_iff_eq_empty.mp re, card_empty, Nat.add_zero]
        exact ih (fun _ h => hs (hl h)) hn' hL
          (fun x hx => (card_le_card (path_mono hl)).trans (hc x (hl hx)))
    · rw [not_nonempty_iff_eq_empty.mp le, card_empty, Nat.zero_add]
      exact ih (fun _ h => hs (hr h)) hn' hR
        (fun x hx => (card_le_card (path_mono hr)).trans (hc x (hr hx)))

theorem path_half (hs : ↑S ⊆ X) (hb : Both X k) (hx : x ∈ S) :
    (path S m (sites n) x).card ≤ (n+k)/2 := by
  let A := path S m (sites n) x
  let f := fun a : ℤ => a + (k:ℤ)
  have ha (i) (hi : i ∈ A) := mem_sites.mp (mem_filter.mp hi).1
  have hd : Disjoint A (A.image f) := by
    apply disjoint_left.mpr
    intro i hi he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    obtain ⟨y,hy,ey⟩ := (mem_filter.mp hj).2
    obtain ⟨z,hz,ez⟩ := (mem_filter.mp hi).2
    apply hb (hs hx) (hs hy) (hs hz) ey
    rw [ez]
    unfold idx
    dsimp only [f]
    rw [Int.toNat_add (ha j hj).1 (by omega), Int.toNat_natCast, Nat.add_assoc]
  have hc : A ∪ A.image f ⊆ sites (n+k) := by
    intro i hi
    rw [mem_sites]
    rcases mem_union.mp hi with h | h
    · have := ha i h
      omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := ha j hj
    dsimp only [f]
    omega
  have ht := card_le_card hc
  rw [card_union_of_disjoint hd, card_image_of_injective _ (show Function.Injective f from
      fun _ _ h => add_right_cancel h), card_sites] at ht
  change A.card ≤ (n+k)/2
  omega

theorem half_bound (hf : Works f X) (hs : ↑S ⊆ X) (hp : Spans S m (sites n))
    (hb : Both X k) : S.card ≤ 2^((n+k)/2) :=
  tree_capacity hf hs (fun _ h => (mem_sites.mp h).1) hp (fun _ h => path_half hs hb h)

theorem half_to_real (a n k : ℕ) (ha : a ≤ 2^((n+k)/2))
    {t : ℝ} (ht : 0 < t) (ht2 : 2 ≤ t^2) :
    (a:ℝ) ≤ t^n * 2^k := by
  have hp : (0:ℝ) < t^n * 2^k := by positivity
  refine le_trans (le_abs_self _) ?_
  rw [← abs_of_nonneg hp.le]
  apply sq_le_sq.mp
  calc
    (a : ℝ)^2 ≤ ((2 : ℝ)^((n+k)/2))^2 :=
      pow_le_pow_left (by positivity) (by exact_mod_cast ha) 2
    _ ≤ 2^(n+k) := by rw [← pow_mul]; exact pow_le_pow_right (by norm_num) (by omega)
    _ ≤ (t^n * 2^k)^2 := by
      rw [pow_add, mul_pow, ← pow_mul, Nat.mul_comm n, pow_mul, ← pow_mul (2:ℝ) k 2, Nat.mul_comm k, pow_mul (2:ℝ) 2 k]
      exact mul_le_mul (pow_le_pow_left (by norm_num) ht2 n)
        (pow_le_pow_left (by norm_num) (by norm_num : (2:ℝ) ≤ 2^2) k)
        (by positivity) (by positivity)

end TritCantor
