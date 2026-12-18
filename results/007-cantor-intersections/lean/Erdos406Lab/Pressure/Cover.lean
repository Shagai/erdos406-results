import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-! Weighted double-cover inequality for a finite set of integers. -/

namespace Erdos406Lab.Pressure

open Finset
def avoids (S A B : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a - b ∉ S

noncomputable def single (J S : Finset ℤ) (z : ℝ) : ℝ := by
  classical
  exact ∑ A ∈ J.powerset, if avoids S A A then z ^ A.card else 0

noncomputable def pairs (J S : Finset ℤ) (x y : ℝ) : ℝ := by
  classical
  exact ∑ A ∈ J.powerset, ∑ B ∈ J.powerset,
    if avoids S A B then x ^ A.card * y ^ B.card else 0

namespace Cover

/-- Positions occupied on exactly one side. -/
noncomputable def diff (p : Finset ℤ × Finset ℤ) : Finset ℤ :=
  (p.1 ∪ p.2) \ (p.1 ∩ p.2)

/-- Choose one side of a bipartition using only the difference set and the
forbidden distances. On inputs without a bipartition any fixed choice works. -/
noncomputable def part (S U : Finset ℤ) : Finset ℤ :=
  Classical.epsilon (fun C : Finset ℤ =>
    C ⊆ U ∧ avoids S C C ∧ avoids S (U \ C) (U \ C))

/-- Exchange membership precisely on the chosen part. -/
noncomputable def exchange (S : Finset ℤ) (p : Finset ℤ × Finset ℤ) :
    Finset ℤ × Finset ℤ :=
  let C := part S (diff p)
  ((p.1 \ C) ∪ (p.2 ∩ C), (p.2 \ C) ∪ (p.1 ∩ C))

variable (S : Finset ℤ) (p : Finset ℤ × Finset ℤ)

theorem union_exchange : (exchange S p).1 ∪ (exchange S p).2 = p.1 ∪ p.2 := by
  ext a
  by_cases h : a ∈ part S (diff p) <;> simp [exchange, h, or_comm]

theorem inter_exchange : (exchange S p).1 ∩ (exchange S p).2 = p.1 ∩ p.2 := by
  ext a
  by_cases h : a ∈ part S (diff p) <;> simp [exchange, h, and_comm]

theorem card_exchange :
    (exchange S p).1.card + (exchange S p).2.card = p.1.card + p.2.card := by
  rw [← card_union_add_card_inter, union_exchange, inter_exchange,
    card_union_add_card_inter]

theorem exchange_twice : exchange S (exchange S p) = p := by
  have hd : diff (exchange S p) = diff p := by
    rw [diff, union_exchange, inter_exchange, diff]
  rw [exchange, hd]
  apply Prod.ext <;> ext a <;> by_cases h : a ∈ part S (diff p) <;> simp [exchange, h]

theorem exchange_mem {J : Finset ℤ} (hp : p ∈ J.powerset ×ˢ J.powerset) :
    exchange S p ∈ J.powerset ×ˢ J.powerset := by
  simp only [mem_product, mem_powerset, ← union_subset_iff] at hp ⊢
  rw [union_exchange]
  exact hp

theorem part_spec (hA : avoids S p.1 p.1) (hB : avoids S p.2 p.2) :
    avoids S (part S (diff p)) (part S (diff p)) ∧
    avoids S (diff p \ part S (diff p)) (diff p \ part S (diff p)) := by
  have h₁ : p.1 \ p.2 ⊆ diff p := by
    intro a ha
    obtain ⟨ha₁, ha₂⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨mem_union.mpr (.inl ha₁), fun h => ha₂ (mem_inter.mp h).2⟩
  have h₂ : diff p \ (p.1 \ p.2) ⊆ p.2 := by
    intro a ha
    obtain ⟨hd, hn⟩ := mem_sdiff.mp ha
    rcases mem_union.mp (mem_sdiff.mp hd).1 with ha₁ | ha₂
    · exact by_contra (fun ha₂ => hn (mem_sdiff.mpr ⟨ha₁, ha₂⟩))
    · exact ha₂
  have h : ∃ C : Finset ℤ, C ⊆ diff p ∧ avoids S C C ∧
      avoids S (diff p \ C) (diff p \ C) :=
    ⟨p.1 \ p.2, h₁,
      fun a ha b hb => hA a (sdiff_subset ha) b (sdiff_subset hb),
      fun a ha b hb => hB a (h₂ ha) b (h₂ hb)⟩
  exact (Classical.epsilon_spec h).2

/-- A forbidden output edge with both endpoints unswapped would lie in the
second part. An edge with both swapped would lie in the first part. A single
swap would place both original endpoints on the same side. -/
theorem avoids_exchange (hA : avoids S p.1 p.1) (hB : avoids S p.2 p.2) :
    avoids S (exchange S p).1 (exchange S p).2 := by
  obtain ⟨hC, hD⟩ := part_spec S p hA hB
  intro a ha b hb hab
  simp only [exchange, mem_union, mem_sdiff, mem_inter] at ha hb
  rcases ha with ⟨ha₁, haC⟩ | ⟨ha₂, haC⟩ <;>
    rcases hb with ⟨hb₂, hbC⟩ | ⟨hb₁, hbC⟩
  · have had : a ∈ diff p := mem_sdiff.mpr
      ⟨mem_union.mpr (.inl ha₁), fun h => hB a (mem_inter.mp h).2 b hb₂ hab⟩
    have hbd : b ∈ diff p := mem_sdiff.mpr
      ⟨mem_union.mpr (.inr hb₂), fun h => hA a ha₁ b (mem_inter.mp h).1 hab⟩
    exact hD a (mem_sdiff.mpr ⟨had, haC⟩) b (mem_sdiff.mpr ⟨hbd, hbC⟩) hab
  · exact hA a ha₁ b hb₁ hab
  · exact hB a ha₂ b hb₂ hab
  · exact hC a haC b hbC hab

open scoped Classical in
theorem weight_le (z : ℝ) (hz : 0 ≤ z) :
    (if avoids S p.1 p.1 then z ^ p.1.card else 0) *
      (if avoids S p.2 p.2 then z ^ p.2.card else 0) ≤
    if avoids S (exchange S p).1 (exchange S p).2 then
      z ^ (exchange S p).1.card * z ^ (exchange S p).2.card else 0 := by
  rw [← pow_add, card_exchange]
  by_cases h : avoids S p.1 p.1 ∧ avoids S p.2 p.2
  · rw [if_pos h.1, if_pos h.2, if_pos (avoids_exchange S p h.1 h.2), pow_add]
  · have hzero :
        (if avoids S p.1 p.1 then z ^ p.1.card else 0) *
        (if avoids S p.2 p.2 then z ^ p.2.card else 0) = 0 := by
      rcases not_and_or.mp h with h₁ | h₂
      · rw [if_neg h₁, zero_mul]
      · rw [if_neg h₂, mul_zero]
    rw [hzero]
    split
    · exact pow_nonneg hz _
    · exact le_rfl

/-- The swap proof preserves edge orientation, so it also applies to a
forbidden difference set without any symmetry requirement. -/
theorem double_cover_directed (J S : Finset ℤ) (z : ℝ) (hz : 0 ≤ z) :
    single J S z ^ 2 ≤ pairs J S z z := by
  classical
  let w (q : Finset ℤ × Finset ℤ) :=
    if avoids S q.1 q.2 then z ^ q.1.card * z ^ q.2.card else 0
  have hsum : (∑ q ∈ J.powerset ×ˢ J.powerset, w (exchange S q)) = pairs J S z z := by
    have hreindex : (∑ q ∈ J.powerset ×ˢ J.powerset, w (exchange S q)) =
        ∑ q ∈ J.powerset ×ˢ J.powerset, w q :=
      sum_nbij' (exchange S) (exchange S)
        (fun q => exchange_mem S q) (fun q => exchange_mem S q)
        (fun q _ => exchange_twice S q) (fun q _ => exchange_twice S q)
        (fun _ _ => rfl)
    rw [hreindex, sum_product]
    rfl
  rw [← hsum, single, pow_two, sum_mul_sum, ← sum_product']
  exact sum_le_sum (fun q _ => weight_le S q z hz)

end Cover

/-- The weighted double-cover bound for symmetric forbidden differences. -/
theorem double_cover (J S : Finset ℤ) (hs : ∀ s ∈ S, -s ∈ S)
    (z : ℝ) (hz : 0 ≤ z) : single J S z ^ 2 ≤ pairs J S z z := by
  clear hs
  exact Cover.double_cover_directed J S z hz

end Erdos406Lab.Pressure
