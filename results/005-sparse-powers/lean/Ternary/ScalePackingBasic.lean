import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Packing positions on a line

The distance threshold is strict. The sets in a union can overlap.
For a well-separated family of centers we join optimal fine packings
of the individual neighborhoods by disjoint union.
-/

namespace Ternary.Scale

open Finset

/-- Distinct positions of the set are more than `d` apart. -/
def Separated (d : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x < y → x + d < y

/-- Maximum cardinality of a separated subset. -/
noncomputable def packing (S : Finset ℕ) (d : ℕ) : ℕ :=
  let : DecidablePred (Separated d) := fun T => by unfold Separated; infer_instance
  (S.powerset.filter (Separated d)).sup card

theorem packing_attained (S : Finset ℕ) (d : ℕ) :
    ∃ T : Finset ℕ, T ⊆ S ∧ Separated d T ∧ packing S d = T.card := by
  let : DecidablePred (Separated d) := fun T => by unfold Separated; infer_instance
  have h : (S.powerset.filter (Separated d)).Nonempty := by
    exact ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Separated]⟩⟩
  obtain ⟨T, hT, he⟩ := exists_mem_eq_sup _ h card
  exact ⟨T, mem_powerset.mp (mem_filter.mp hT).1, (mem_filter.mp hT).2, he⟩

theorem card_le_packing {S T : Finset ℕ} {d : ℕ} (ht : T ⊆ S) (hd : Separated d T) :
    T.card ≤ packing S d := by
  let : DecidablePred (Separated d) := fun T => by unfold Separated; infer_instance
  exact le_sup (mem_filter.mpr ⟨mem_powerset.mpr ht, hd⟩)

theorem packing_antitone (S : Finset ℕ) : Antitone (packing S) := by
  intro d e h
  obtain ⟨T, ht, he, heq⟩ := packing_attained S e
  rw [heq]
  exact card_le_packing ht fun x hx y hy hxy =>
    lt_of_le_of_lt (Nat.add_le_add_left h x) (he x hx y hy hxy)

theorem packing_pos {S : Finset ℕ} (h : S.Nonempty) (d : ℕ) : 0 < packing S d := by
  obtain ⟨x, hx⟩ := h
  have hh := card_le_packing (singleton_subset_iff.mpr hx)
    (show Separated d {x} by simp [Separated])
  exact Nat.lt_of_succ_le (by simpa only [card_singleton] using hh)

theorem packing_le_card (S : Finset ℕ) (d : ℕ) : packing S d ≤ S.card := by
  obtain ⟨T, ht, _, heq⟩ := packing_attained S d
  rw [heq]
  exact card_le_card ht

theorem packing_zero (S : Finset ℕ) : packing S 0 = S.card :=
  Nat.le_antisymm (packing_le_card S 0)
    (card_le_packing (Subset.refl S) (fun _ _ _ _ h => h))

theorem packing_mono {S T : Finset ℕ} (h : S ⊆ T) (d : ℕ) : packing S d ≤ packing T d := by
  obtain ⟨U, hu, hd, heq⟩ := packing_attained S d
  rw [heq]
  exact card_le_packing (Subset.trans hu h) hd

theorem packing_union_le (P Q : Finset ℕ) (d : ℕ) :
    packing (P ∪ Q) d ≤ packing P d + packing Q d := by
  obtain ⟨T, ht, hd, heq⟩ := packing_attained (P ∪ Q) d
  have hleft : (T ∩ P).card ≤ packing P d :=
    card_le_packing inter_subset_right fun x hx y hy =>
      hd x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  have hright : (T ∩ Q).card ≤ packing Q d :=
    card_le_packing inter_subset_right fun x hx y hy =>
      hd x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  rw [heq]
  calc
    T.card = ((T ∩ P) ∪ (T ∩ Q)).card := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr ht]
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add hleft hright)

theorem packing_two {S : Finset ℕ} {x y d : ℕ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x + d < y) : 2 ≤ packing S d := by
  have hc : ({x, y} : Finset ℕ).card = 2 :=
    card_eq_two.mpr ⟨x, y, by omega, rfl⟩
  rw [← hc]
  apply card_le_packing
  · exact insert_subset hx (singleton_subset_iff.mpr hy)
  · intro i hi j hj hij
    simp only [mem_insert, mem_singleton] at hi hj
    omega

theorem packing_three {S : Finset ℕ} {x y z d : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x + d < y) (hyz : y + d < z) : 3 ≤ packing S d := by
  have hc : ({x, y, z} : Finset ℕ).card = 3 :=
    card_eq_three.mpr ⟨x, y, z, by omega, by omega, by omega, rfl⟩
  rw [← hc]
  apply card_le_packing
  · exact insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  · intro i hi j hj hij
    simp only [mem_insert, mem_singleton] at hi hj
    omega

/-- Asymmetric closed neighborhood, truncated at zero. -/
noncomputable def near (S : Finset ℕ) (x l r : ℕ) : Finset ℕ :=
  S.filter fun i => x ≤ i + l ∧ i ≤ x + r

theorem near_order {S T : Finset ℕ} {x y i j l r a : ℕ} (hxy : x + (l+r+a) < y)
    (hi : i ∈ near S x l r) (hj : j ∈ near T y l r) : i + a < j := by
  have := (mem_filter.mp hi).2.2
  have := (mem_filter.mp hj).2.1
  omega

/-- An arbitrary fine packing in each neighborhood gives a global packing. -/
theorem sum_near_le {C : Finset ℕ} {l r a : ℕ} (hC : Separated (l+r+a) C) (S : Finset ℕ) :
    ∑ x ∈ C, packing (near S x l r) (a) ≤ packing S (a) := by
  choose U hU hd hcard using fun x => packing_attained (near S x l r) (a)
  have hdis : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (U x) (U y) := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro i hi hj
    rcases lt_or_gt_of_ne hxy with h | h
    · have := near_order (hC x hx y hy h) (hU x hi) (hU y hj)
      omega
    · have := near_order (hC y hy x hx h) (hU y hj) (hU x hi)
      omega
  calc
    _ = ∑ x ∈ C, (U x).card := sum_congr rfl fun x _ => hcard x
    _ = (C.biUnion U).card := (card_biUnion hdis).symm
    _ ≤ _ := by
      apply card_le_packing
      · intro i hi
        obtain ⟨x, _, hix⟩ := mem_biUnion.mp hi
        exact (mem_filter.mp (hU x hix)).1
      · intro i hi j hj hij
        obtain ⟨x, hx, hix⟩ := mem_biUnion.mp hi
        obtain ⟨y, hy, hjy⟩ := mem_biUnion.mp hj
        rcases lt_trichotomy x y with h | rfl | h
        · exact near_order (hC x hx y hy h) (hU x hix) (hU y hjy)
        · exact hd x i hix j hjy hij
        · have := near_order (hC y hy x hx h) (hU y hjy) (hU x hix)
          omega

end Ternary.Scale
