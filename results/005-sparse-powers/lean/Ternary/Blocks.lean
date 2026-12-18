import Ternary.Strips

/-! A local alternative. The only extra hypothesis in a positive tier is
a lower bound for the total packing of a whole nonzero pair of words. -/

namespace Ternary.Scale
open Finset Word

def Block (v a t : ℕ) : Prop :=
  ∀ (P Q : Finset ℕ) (f g : ℕ → ℕ), Good P f → Good Q g →
  val Q g = 2^v * val P f → P.Nonempty → t+3 ≤ packing P a + packing Q a

variable {P Q S : Finset ℕ} {f g : ℕ → ℕ} {v a t z k h m l r : ℕ}

theorem high_point (hg : Good Q g) (hz : 3^z ≤ val Q g) : ∃ i ∈ Q, z ≤ i := by
  by_contra! hn
  exact (ceiling hg hn).not_ge hz

theorem far (hf : Good P f) (hg : Good Q g) (he : val Q g = 2^v * val P f)
    (ha : 3^(a+1) ≤ 2^v) (hp : P.Nonempty) : 2 ≤ packing Q a := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨u,hu,hu',-⟩ := common_low hf hg he (mem_union_left _ hi)
  have hlow : 3^(u+a+1) ≤ val Q g := by
    rw [he,add_assoc,add_comm u,pow_add]
    exact Nat.mul_le_mul ha (lower hf hu)
  obtain ⟨w,hw,huw⟩ := high_point hg hlow
  exact packing_two hu' hw huw

theorem block_zero (ha : 3^(a+1) ≤ 2^v) : Block v a 0 := by
  intro P Q f g hf hg he hp
  change 1+2 ≤ _
  exact Nat.add_le_add (packing_pos hp _) (far hf hg he ha hp)

theorem left_point (hf : Good P f) (hg : Good Q g) (he : val Q g = 2^v * val P f)
    (hz : z ∈ P ∪ Q) (hh : 2^v * 3 ≤ 3^h) (hc : Cut (P ∪ Q) k h)
    (hk : z ≤ k+l) (hk' : k ≤ z) :
    ∃ i, i ∈ near P z l r ∧ i ∈ near Q z l r ∧ i ≤ z := by
  have hm : z ∈ above P k ∪ above Q k := by
    simp only [mem_union, mem_above]
    exact (mem_union.mp hz).imp (fun hp => ⟨hp,hk'⟩) (fun hq => ⟨hq,hk'⟩)
  obtain ⟨i,hi,hj,le,-⟩ := common_low (hf.mono (above_sub _ _)) (hg.mono (above_sub _ _))
    (cut_high hf hg he hh hc) hm
  obtain ⟨hi,hi'⟩ := mem_above.mp hi
  exact ⟨i,mem_filter.mpr ⟨hi,by omega,by omega⟩,mem_filter.mpr
    ⟨(mem_above.mp hj).1,by omega,by omega⟩,le⟩

theorem right_point (hf : Good P f) (hg : Good Q g) (he : val Q g = 2^v * val P f)
    (hz : z ∈ P ∪ Q) (hh : 2^v * 3 ≤ 3^h) (hc : Cut (P ∪ Q) k h)
    (hk : z < k) (hk' : k ≤ z+r) : 0 < packing (near Q z l r) a := by
  apply packing_pos
  rcases mem_union.mp hz with hz|hz
  · have hb : 3^z ≤ val (below Q k) g := by
      rw [cut_low hf hg he hh hc]
      exact (lower (hf.mono (below_sub _ _)) (mem_below.mpr ⟨hz,hk⟩)).trans
        (Nat.le_mul_of_pos_left _ (by positivity))
    obtain ⟨i,hi,hi'⟩ := high_point (hg.mono (below_sub _ _)) hb
    obtain ⟨hi,hj⟩ := mem_below.mp hi
    exact ⟨i,mem_filter.mpr ⟨hi,by omega,by omega⟩⟩
  · exact ⟨z,mem_filter.mpr ⟨hz,by omega,by omega⟩⟩

theorem both (hf : Good P f) (hg : Good Q g) (he : val Q g = 2^v * val P f)
    (hz : z ∈ P ∪ Q) (ha : 3^(a+1) ≤ 2^v) (hh : 2^v * 3 ≤ 3^h) (hb : Block v a t)
    (hl : ∃ i, z ≤ i+l ∧ i ≤ z ∧ Cut (P ∪ Q) i h)
    (hr : ∃ k, z < k ∧ k ≤ z+r ∧ Cut (P ∪ Q) k h) :
    1 ≤ packing (near P z l r) a ∧ 2 ≤ packing (near Q z l r) a ∧
    t+3 ≤ packing (near P z l r) a + packing (near Q z l r) a := by
  obtain ⟨i,hi,hi',hc⟩ := hl
  obtain ⟨k,hk,hk',hd⟩ := hr
  let F := fun S => below (above S i) k
  have sub (S : Finset ℕ) : F S ⊆ near S z l r := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_below.mp hx
    obtain ⟨hx,hx''⟩ := mem_above.mp hx
    exact mem_filter.mpr ⟨hx,by omega,by omega⟩
  have hd' : Cut (above P i ∪ above Q i) k h :=
    fun j hj => hd _ ((union_subset_union (above_sub _ _) (above_sub _ _)) hj)
  have hf' := hf.mono (above_sub P i)
  have hg' := hg.mono (above_sub Q i)
  have hmul : val (F Q) g = 2^v * val (F P) f :=
    cut_low hf' hg' (cut_high hf hg he hh hc) hh hd'
  have hmem : z ∈ F P ∪ F Q := by
    simp only [F,mem_union,mem_below,mem_above]
    exact (mem_union.mp hz).imp (fun hp => ⟨⟨hp,hi'⟩,hk⟩) (fun hq => ⟨⟨hq,hi'⟩,hk⟩)
  have hu : Good (F P) f := hf'.mono (below_sub _ _)
  have hw : Good (F Q) g := hg'.mono (below_sub _ _)
  obtain ⟨u,hu',-⟩ := common_low hu hw hmul hmem
  have hp : (F P).Nonempty := ⟨u,hu'⟩
  exact ⟨packing_pos (hp.mono (sub _)) _,(far hu hw hmul ha hp).trans (packing_mono (sub _) _),
    (hb _ _ _ _ hu hw hmul hp).trans (Nat.add_le_add (packing_mono (sub _) _) (packing_mono (sub _) _))⟩

end Ternary.Scale
