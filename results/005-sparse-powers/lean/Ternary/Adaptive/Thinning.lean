import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas

/-!
# Separated points on the natural line

From a finite set with gaps at least L, select a subset with gaps at least C L.
The selected points start half-open intervals of width C L covering the input.
-/

namespace Ternary.Adaptive

open Finset

/-- At most C separated points fit in one half-open block, with a possible
point at the left endpoint. -/
theorem card_le_width (E : Finset ℕ) (a L C : ℕ) (hL : 0 < L)
    (hsep : ∀ x ∈ E, ∀ y ∈ E, x < y → L ≤ y - x)
    (hblock : ∀ y ∈ E, a ≤ y ∧ y - a < C * L) : E.card ≤ C := by
  have step (x) (hx : x ∈ E) (y) (hy : y ∈ E) (hlt : x < y) :
      (x - a) / L < (y - a) / L := by
    apply (Nat.le_div_iff_mul_le hL).mpr
    rw [Nat.succ_mul]
    have hdiv := Nat.div_mul_le_self (x - a) L
    have hgap := hsep x hx y hy hlt
    have hmin := (hblock x hx).1
    omega
  calc
    E.card ≤ (range C).card := by
      apply card_le_card_of_injOn (fun x => (x - a) / L)
      · exact fun x hx => mem_range.mpr ((Nat.div_lt_iff_lt_mul hL).mpr (hblock x hx).2)
      · intro x hx y hy he
        rcases lt_trichotomy x y with h | h | h
        · exact ((step x hx y hy h).ne he).elim
        · exact h
        · exact ((step y hy x hx h).ne he.symm).elim
    _ = C := card_range C

/-- Greedy thinning with the exact factor C and an accompanying rightward cover. -/
theorem exists_packing (E : Finset ℕ) (L C : ℕ) (hL : 0 < L) (hC : 0 < C)
    (hsep : ∀ x ∈ E, ∀ y ∈ E, x < y → L ≤ y - x) :
    ∃ F ⊆ E, (∀ x ∈ F, ∀ y ∈ F, x < y → C * L ≤ y - x) ∧
      (∀ y ∈ E, ∃ x ∈ F, x ≤ y ∧ y - x < C * L) ∧ E.card ≤ C * F.card := by
  have hCL := Nat.mul_pos hC hL
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl | hE
    · exact ⟨∅, by simp⟩
    let a := E.min' hE
    have ha : a ∈ E := min'_mem E hE
    have hmin : ∀ y ∈ E, a ≤ y := fun y hy => min'_le E y hy
    let far (y : ℕ) := C * L ≤ y - a
    let G := E.filter far
    have hg : G ⊂ E := filter_ssubset.mpr ⟨a, ha, by simp [far, hCL.ne']⟩
    obtain ⟨F, hF, hgap, hcover, hcard⟩ := ih G hg
      (fun x hx y hy => hsep x (hg.1 hx) y (hg.1 hy))
    have hd : ∀ x ∈ F, C * L ≤ x - a := fun x hx => (mem_filter.mp (hF hx)).2
    have haF : a ∉ F := by
      intro h
      have := hd a h
      omega
    refine ⟨insert a F, insert_subset ha (Subset.trans hF hg.1), ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx
      · exact hd y ((mem_insert.mp hy).resolve_left hxy.ne')
      rcases mem_insert.mp hy with rfl | hy
      · have := hd x hx
        omega
      exact hgap x hx y hy hxy
    · intro y hy
      by_cases h : C * L ≤ y - a
      · obtain ⟨x, hx, hx'⟩ := hcover y (mem_filter.mpr ⟨hy, h⟩)
        exact ⟨x, mem_insert_of_mem hx, hx'⟩
      · exact ⟨a, mem_insert_self _ _, hmin y hy, lt_of_not_ge h⟩
    · have hnear : (E.filter (fun y => ¬far y)).card ≤ C := by
        apply card_le_width _ a L C hL
        · exact fun x hx y hy => hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
        · intro y hy
          obtain ⟨h, h'⟩ := mem_filter.mp hy
          exact ⟨hmin y h, lt_of_not_ge h'⟩
      rw [card_insert_of_notMem haF, Nat.mul_succ,
        ← card_filter_add_card_filter_not far]
      exact Nat.add_le_add hcard hnear

end Ternary.Adaptive
