import Ternary.Weighted.Color

/-!
An arbitrary nonnegative weighting can be bounded by the first-success
partition. Each successful update controls all trial costs at the next state.
-/

namespace Ternary.Weighted
open Finset

/-- The fibers produced by the trial lemma also partition a weighted sum. -/
theorem sum_partition (E B J : Finset ℕ) (F : ℕ → Finset ℕ)
    (P : ℕ → ℕ → Prop) (w : ℕ → ℝ)
    (hB : ∀ x, x ∈ B ↔ x ∈ E ∧ ¬∃ j, P x j)
    (hJ : ∀ j, j ∈ J ↔ (F j).Nonempty)
    (hF : ∀ j x, x ∈ F j ↔ x ∈ E ∧ P x j ∧ ∀ i, P x i → j ≤ i) :
    ∑ x ∈ E, w x = (∑ x ∈ B, w x) + ∑ j ∈ J, ∑ x ∈ F j, w x := by
  classical
  have hU : E = B ∪ J.biUnion F := by
    ext x
    rw [mem_union, mem_biUnion]
    constructor
    · intro hx
      by_cases h : ∃ j, P x j
      · have hmem : x ∈ F (Nat.find h) :=
          (hF _ _).mpr ⟨hx,Nat.find_spec h,fun i hi => Nat.find_min' h hi⟩
        exact Or.inr ⟨_, (hJ _).mpr ⟨x,hmem⟩, hmem⟩
      · exact Or.inl ((hB _).mpr ⟨hx,h⟩)
    · rintro (hb | ⟨i,_,hi⟩)
      · exact ((hB _).mp hb).1
      · exact ((hF i x).mp hi).1
  have hd : Disjoint B (J.biUnion F) := by
    apply disjoint_left.mpr
    intro x hb hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact ((hB x).mp hb).2 ⟨i,((hF i x).mp hi).2.1⟩
  have hpair : (↑J : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨_,pi,li⟩ := (hF i x).mp hi
    obtain ⟨_,pj,lj⟩ := (hF j x).mp hj
    exact ne (le_antisymm (li _ pj) (lj _ pi))
  rw [hU, sum_union hd, sum_biUnion hpair]

/-- Combining the possible singleton with the sum of the successful trial costs. -/
theorem sum_fibers (B J : Finset ℕ) (F : ℕ → Finset ℕ)
    (C : ℕ → ℕ) (w p : ℕ → ℝ) (A M : ℝ)
    (hB : B.card ≤ 1) (hM : 0 ≤ M) (hwB : ∀ x ∈ B, w x ≤ M)
    (hsum : 1 + A * (∑ j ∈ J, (C j : ℝ) * p j) ≤ A)
    (hf : ∀ j ∈ J, ∑ x ∈ F j, w x ≤ (C j : ℝ) * (A * (p j * M))) :
    (∑ x ∈ B, w x) + ∑ j ∈ J, ∑ x ∈ F j, w x ≤ A * M := by
  have h : ∑ x ∈ B, w x ≤ M := by
    have hcard : (B.card : ℝ) ≤ 1 := by exact_mod_cast hB
    refine (sum_le_card_nsmul B w M hwB).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_of_le_one_left hM hcard
  calc
    _ ≤ M + ∑ j ∈ J, (C j : ℝ) * (A * (p j * M)) := add_le_add h (sum_le_sum hf)
    _ = (1 + A * (∑ j ∈ J, (C j : ℝ) * p j)) * M := by
      rw [add_mul, one_mul, mul_sum, sum_mul]
      exact congrArg (M + ·) (sum_congr rfl (fun _ _ => by ac_rfl))
    _ ≤ A * M := mul_le_mul_of_nonneg_right hsum hM

end Ternary.Weighted
