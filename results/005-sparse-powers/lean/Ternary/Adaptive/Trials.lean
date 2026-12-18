import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# First successful trials

Separate points by the first trial at which they satisfy a predicate P.
No global bound on the number of trials or on the diameter is needed.
-/

namespace Ternary.Adaptive

open Finset

/-- The exceptional set B consists of the points that never succeed. The
nonempty fibers of first successful trials are indexed by the finite set J.
The pair hypothesis forces separation in every such fiber. -/
theorem first_success (E : Finset ℕ) (D : ℕ → ℕ) (P : ℕ → ℕ → Prop)
    (hmono : Monotone D)
    (hcover : ∀ d, D 0 ≤ d → ∃ j, D j ≤ d ∧ d < D (j + 1))
    (hsep : ∀ x ∈ E, ∀ y ∈ E, x < y → D 0 ≤ y - x)
    (hpair : ∀ j, ∀ x ∈ E, ∀ y ∈ E, x < y → D j ≤ y - x →
      y - x < D (j + 1) → P x j ∨ P y j) :
    ∃ (B J : Finset ℕ) (F : ℕ → Finset ℕ),
      E.card = B.card + ∑ j ∈ J, (F j).card ∧ B.card ≤ 1 ∧
      (∀ x, x ∈ B ↔ x ∈ E ∧ ¬∃ j, P x j) ∧
      (∀ j, j ∈ J ↔ (F j).Nonempty) ∧
      (∀ j x, x ∈ F j ↔ x ∈ E ∧ P x j ∧ ∀ i, P x i → j ≤ i) ∧
      (∀ j, ∀ x ∈ F j, ∀ y ∈ F j, x < y → D j ≤ y - x) := by
  classical
  let good (x : ℕ) := ∃ j, P x j
  let B := E.filter (fun x => ¬good x)
  let G := E.filter good
  let f (x : ℕ) := if h : good x then Nat.find h else 0
  let J := G.image f
  let F (j : ℕ) := G.filter (fun x => f x = j)
  have hit (x) (hx : good x) : P x (f x) ∧ ∀ i, P x i → f x ≤ i := by
    simp only [f, dite_eq_left hx]
    exact ⟨Nat.find_spec hx, fun _ hi => Nat.find_min' hx hi⟩
  have memF (j x : ℕ) : x ∈ F j ↔ x ∈ E ∧ P x j ∧ ∀ i, P x i → j ≤ i := by
    constructor
    · intro hx
      obtain ⟨hg, rfl⟩ := mem_filter.mp hx
      exact ⟨(mem_filter.mp hg).1, hit x (mem_filter.mp hg).2⟩
    · rintro ⟨hx, hp, hfirst⟩
      have hg : good x := ⟨j, hp⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx, hg⟩,
        le_antisymm ((hit x hg).2 j hp) (hfirst _ (hit x hg).1)⟩
  have pair (x) (hx : x ∈ E) (y) (hy : y ∈ E) (hlt : x < y) :
      ∃ i, D i ≤ y - x ∧ (P x i ∨ P y i) := by
    obtain ⟨i, hlo, hhi⟩ := hcover _ (hsep x hx y hy hlt)
    exact ⟨i, hlo, hpair i x hx y hy hlt hlo hhi⟩
  refine ⟨B, J, F, ?_, ?_, fun _ => mem_filter, ?_, memF, ?_⟩
  · have count : G.card = ∑ j ∈ J, (F j).card :=
      card_eq_sum_card_fiberwise (f := f) (fun _ hx => mem_image_of_mem f hx)
    rw [← count, Nat.add_comm]
    exact (card_filter_add_card_filter_not good).symm
  · have impossible (x) (hx : x ∈ B) (y) (hy : y ∈ B) (hlt : x < y) : False := by
      obtain ⟨hx, hx'⟩ := mem_filter.mp hx
      obtain ⟨hy, hy'⟩ := mem_filter.mp hy
      obtain ⟨i, _, hp | hp⟩ := pair x hx y hy hlt
      · exact hx' ⟨i, hp⟩
      · exact hy' ⟨i, hp⟩
    apply card_le_one.mpr
    intro x hx y hy
    rcases lt_trichotomy x y with h | h | h
    · exact (impossible x hx y hy h).elim
    · exact h
    · exact (impossible y hy x hx h).elim
  · intro j
    constructor
    · intro hj
      obtain ⟨x, hx, he⟩ := mem_image.mp hj
      exact ⟨x, mem_filter.mpr ⟨hx, he⟩⟩
    · rintro ⟨x, hx⟩
      exact mem_image.mpr ⟨x, mem_filter.mp hx⟩
  · intro j x hx y hy hlt
    obtain ⟨hx, _, hx'⟩ := (memF j x).mp hx
    obtain ⟨hy, _, hy'⟩ := (memF j y).mp hy
    obtain ⟨i, hi, hp⟩ := pair x hx y hy hlt
    exact (hmono (hp.elim (hx' i) (hy' i))).trans hi

end Ternary.Adaptive
