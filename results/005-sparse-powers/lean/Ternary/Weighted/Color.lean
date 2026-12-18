import Ternary.Adaptive.Thinning
import Ternary.Adaptive.Trials
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq

/-!
An L-separated finite set on the natural line splits into C subsets
with gaps at least C L, by coloring consecutive points in cyclic order.
This preserves arbitrary point weights without a dyadic decomposition.
-/

namespace Ternary.Weighted
open Finset

/-- Two separated points of the same ordinal residue are C gaps apart. -/
theorem residue_gap (E : Finset ℕ) (L C : ℕ) (hL : 0 < L)
    (sep : ∀ x ∈ E, ∀ y ∈ E, x < y → L ≤ y-x)
    {x y : ℕ} (hx : x ∈ E) (hy : y ∈ E) (lt : x < y)
    (he : (E.filter (· < x)).card % C = (E.filter (· < y)).card % C) :
    C * L ≤ y-x := by
  by_contra! small
  let T := E.filter (· < y)
  let U := T.filter (fun u => ¬ u < x)
  have hsub : insert y U ⊆ E := by
    apply insert_subset hy
    exact Subset.trans (filter_subset _ _) (filter_subset _ _)
  have hcount : (insert y U).card ≤ C := by
    apply Adaptive.card_le_width _ x L C hL
    · exact fun a ha b hb => sep a (hsub ha) b (hsub hb)
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨lt.le, small⟩
      obtain ⟨ht, lo⟩ := mem_filter.mp hu
      have hi := (mem_filter.mp ht).2
      omega
  have hny : y ∉ U := fun hu => lt_irrefl _ (mem_filter.mp (mem_filter.mp hu).1).2
  rw [card_insert_of_notMem hny] at hcount
  have hpos : 0 < U.card :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_filter.mpr ⟨hx,lt⟩, lt_irrefl x⟩⟩
  have hbefore : T.filter (· < x) = E.filter (· < x) := by
    ext u
    simp only [T, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans lt⟩,h.2⟩⟩
  have htotal : (E.filter (· < x)).card + U.card = (E.filter (· < y)).card := by
    rw [← hbefore]
    exact card_filter_add_card_filter_not (· < x)
  have hd : C ∣ (E.filter (· < y)).card - (E.filter (· < x)).card :=
    (Nat.modEq_iff_dvd' (by omega)).mp he
  have := Nat.le_of_dvd (by omega) hd
  omega

/-- Transfer a common bound on all thinned subsets to a weighted sum. -/
theorem sum_thin (E : Finset ℕ) (L C : ℕ) (hL : 0 < L) (hC : 0 < C)
    (sep : ∀ x ∈ E, ∀ y ∈ E, x < y → L ≤ y-x)
    (w : ℕ → ℝ) (B : ℝ)
    (bound : ∀ F ⊆ E, (∀ x ∈ F, ∀ y ∈ F, x < y → C * L ≤ y-x) →
      ∑ x ∈ F, w x ≤ B) :
    ∑ x ∈ E, w x ≤ C * B := by
  let f (x : ℕ) := (E.filter (· < x)).card % C
  have hf : ∀ x ∈ E, f x ∈ range C := fun _ _ => mem_range.mpr (Nat.mod_lt _ hC)
  rw [← sum_fiberwise_of_maps_to hf w]
  calc
    _ ≤ ∑ _ ∈ range C, B := by
      apply sum_le_sum
      intro i _
      apply bound _ (filter_subset _ _)
      intro x hx y hy lt
      obtain ⟨hx, ex⟩ := mem_filter.mp hx
      obtain ⟨hy, ey⟩ := mem_filter.mp hy
      exact residue_gap E L C hL sep hx hy lt (ex.trans ey.symm)
    _ = C * B := by rw [sum_const,card_range,nsmul_eq_mul]

end Ternary.Weighted
