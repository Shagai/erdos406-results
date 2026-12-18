import Erdos406Lab.Pressure.Cover

/-! The same swap gives equality on a bipartite distance graph. -/

namespace Erdos406Lab.Pressure

open Finset Cover

def TwoColors (S : Finset ℤ) : Prop :=
  ∃ c : ℤ → Bool, ∀ a b : ℤ, a - b ∈ S → c a ≠ c b

variable {S : Finset ℤ}

theorem TwoColors.parts (hc : TwoColors S) (U : Finset ℤ) :
    avoids S (part S U) (part S U) ∧ avoids S (U \ part S U) (U \ part S U) := by
  obtain ⟨c, h⟩ := hc
  have hh : ∃ C : Finset ℤ, C ⊆ U ∧ avoids S C C ∧ avoids S (U \ C) (U \ C) := by
    refine ⟨U.filter (fun i => c i), filter_subset _ _, ?_, ?_⟩
    · intro a ha b hb he
      exact h a b he ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    · intro a ha b hb he
      have hn (u : ℤ) (hu : u ∈ U \ U.filter (fun i => c i)) : c u = false := by
        obtain ⟨hu, hnu⟩ := mem_sdiff.mp hu
        exact Bool.eq_false_iff.mpr (fun h' => hnu (mem_filter.mpr ⟨hu, h'⟩))
      exact h a b he ((hn a ha).trans (hn b hb).symm)
  exact (Classical.epsilon_spec hh).2

theorem avoids_side (A B C : Finset ℤ) (hab : avoids S A B) (hba : avoids S B A)
    (hc : avoids S C C) (hd : avoids S (diff (A,B) \ C) (diff (A,B) \ C)) :
    avoids S ((A \ C) ∪ (B ∩ C)) ((A \ C) ∪ (B ∩ C)) := by
  intro a ha b hb he
  simp only [mem_union, mem_sdiff, mem_inter] at ha hb
  rcases ha with ⟨ha,hna⟩ | ⟨ha, hca⟩ <;> rcases hb with ⟨hb,hnb⟩ | ⟨hb,hcb⟩
  · have hsub : A \ B ⊆ diff (A,B) := by
      intro u hu
      obtain ⟨hu, hnu⟩ := mem_sdiff.mp hu
      exact mem_sdiff.mpr ⟨mem_union_left _ hu, fun hs => hnu (mem_inter.mp hs).2⟩
    have ha' := hsub (mem_sdiff.mpr ⟨ha, fun ha' => hba a ha' b hb he⟩)
    have hb' := hsub (mem_sdiff.mpr ⟨hb, fun hb' => hab a ha b hb' he⟩)
    exact hd a (mem_sdiff.mpr ⟨ha',hna⟩) b (mem_sdiff.mpr ⟨hb',hnb⟩) he
  · exact hab a ha b hb he
  · exact hba a ha b hb he
  · exact hc a hca b hcb he

theorem reverse_exchange (hc : TwoColors S) (hs : ∀ s ∈ S, -s ∈ S)
    (p : Finset ℤ × Finset ℤ) :
    avoids S p.1 p.2 ↔
      avoids S (exchange S p).1 (exchange S p).1 ∧ avoids S (exchange S p).2 (exchange S p).2 := by
  constructor
  · intro hp
    have hr : avoids S p.2 p.1 := by
      intro a ha b hb he
      apply hp b hb a ha
      simpa using hs _ he
    obtain ⟨h1, h2⟩ := hc.parts (diff p)
    have hswap : diff (p.2, p.1) = diff p := by
      simp only [diff, union_comm p.2, inter_comm p.2]
    exact ⟨avoids_side p.1 p.2 _ hp hr h1 h2,
      avoids_side p.2 p.1 _ hr hp h1 (by rw [hswap]; exact h2)⟩
  · rintro ⟨h1,h2⟩
    have hh := avoids_exchange S (exchange S p) h1 h2
    rwa [exchange_twice] at hh

theorem bipartite_cover (hc : TwoColors S) (hs : ∀ s ∈ S, -s ∈ S)
    (J : Finset ℤ) (z : ℝ) : pairs J S z z = single J S z ^ 2 := by
  classical
  rw [pairs, ← sum_product', single, pow_two, sum_mul_sum, ← sum_product']
  apply sum_nbij' (exchange S) (exchange S)
    (fun q => exchange_mem S q) (fun q => exchange_mem S q)
    (fun q _ => exchange_twice S q) (fun q _ => exchange_twice S q)
  intro p _
  by_cases h : avoids S p.1 p.2
  · obtain ⟨h1,h2⟩ := (reverse_exchange hc hs p).mp h
    rw [if_pos h, if_pos h1, if_pos h2, ← pow_add, ← pow_add, card_exchange]
  · rw [if_neg h]
    rcases not_and_or.mp (mt (reverse_exchange hc hs p).mpr h) with h1 | h2
    · rw [if_neg h1, zero_mul]
    · rw [if_neg h2, mul_zero]

end Erdos406Lab.Pressure
