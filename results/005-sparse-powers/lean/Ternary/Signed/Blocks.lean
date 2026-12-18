import Ternary.Signed.Cuts
import Ternary.Local

/-! A local alternative. The only extra hypothesis in a positive tier is
a lower bound for the total packing of a whole nonzero pair of words. -/

namespace Ternary.Signed
open Finset Word Scale

def Whole (W v a t : ℕ) : Prop :=
  ∀ (P Q : Finset ℕ) (f g : ℕ → ℤ), Admissible W P f → Admissible W Q g →
  total Q g = 2^v * total P f → P.Nonempty → t+3 ≤ packing P a + packing Q a

variable {P Q S : Finset ℕ} {f g : ℕ → ℤ} {W v a t z k h m l r : ℕ}

theorem high_point (hg : Admissible W Q g) (hz : 3^(W+z) ≤ 2*size Q g) : ∃ i ∈ Q, z ≤ i := by
  by_contra! hn
  exact (hg.upper hn).not_ge hz

theorem product_high (hf : Admissible W P f) (hg : Admissible W Q g)
    (he : total Q g = 2^v * total P f) (ha : 3^(a+W+1) ≤ 2^v) (hz : z ∈ P) :
    ∃ i ∈ Q, z+a+1 ≤ i := by
  apply high_point hg
  rw [size_eq he,mul_left_comm,show W+(z+a+1) = a+W+1+z by omega,pow_add]
  exact Nat.mul_le_mul ha (hf.lower hz).le

theorem far (hf : Admissible W P f) (hg : Admissible W Q g) (he : total Q g = 2^v * total P f)
    (ha : 3^(a+W+1) ≤ 2^v) (hp : P.Nonempty) : 2 ≤ packing Q a := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨u,hu,hu',-⟩ := common hf hg he (mem_union_left _ hi)
  obtain ⟨w,hw,huw⟩ := product_high hf hg he ha hu
  exact packing_two hu' hw huw

theorem block_zero (ha : 3^(a+W+1) ≤ 2^v) : Whole W v a 0 := by
  intro P Q f g hf hg he hp
  change 1+2 ≤ _
  exact Nat.add_le_add (packing_pos hp _) (far hf hg he ha hp)

theorem left_point (hf : Admissible W P f) (hg : Admissible W Q g) (he : total Q g = 2^v * total P f)
    (hz : z ∈ P ∪ Q) (hh : 2^v * 3^(W+1) ≤ 3^h) (hc : Cut (P ∪ Q) k h)
    (hk : z ≤ k+l) (hk' : k ≤ z) :
    ∃ i, i ∈ near P z l r ∧ i ∈ near Q z l r ∧ i ≤ z := by
  have hm : z ∈ above P k ∪ above Q k := by
    simp only [mem_union, mem_above]
    exact (mem_union.mp hz).imp (fun hp => ⟨hp,hk'⟩) (fun hq => ⟨hq,hk'⟩)
  obtain ⟨i,hi,hj,le,-⟩ := common (hf.mono (above_sub _ _)) (hg.mono (above_sub _ _))
    (cut_high hf hg he hh hc) hm
  obtain ⟨hi,hi'⟩ := mem_above.mp hi
  exact ⟨i,mem_filter.mpr ⟨hi,by omega,by omega⟩,mem_filter.mpr
    ⟨(mem_above.mp hj).1,by omega,by omega⟩,le⟩

theorem right_point (hf : Admissible W P f) (hg : Admissible W Q g) (he : total Q g = 2^v * total P f)
    (hz : z ∈ P ∪ Q) (ha : 3^(a+W+1) ≤ 2^v) (hh : 2^v * 3^(W+1) ≤ 3^h) (hc : Cut (P ∪ Q) k h)
    (hk : z < k) (hk' : k ≤ z+r) : 0 < packing (near Q z l r) a := by
  apply packing_pos
  rcases mem_union.mp hz with hz|hz
  · obtain ⟨i,hi,hi'⟩ := product_high (hf.mono (below_sub _ _)) (hg.mono (below_sub _ _))
      (cut_low hf hg he hh hc) ha (mem_below.mpr ⟨hz,hk⟩)
    obtain ⟨hi,hj⟩ := mem_below.mp hi
    exact ⟨i,mem_filter.mpr ⟨hi,by omega,by omega⟩⟩
  · exact ⟨z,mem_filter.mpr ⟨hz,by omega,by omega⟩⟩

theorem both (hf : Admissible W P f) (hg : Admissible W Q g) (he : total Q g = 2^v * total P f)
    (hz : z ∈ P ∪ Q) (ha : 3^(a+W+1) ≤ 2^v) (hh : 2^v * 3^(W+1) ≤ 3^h) (hb : Whole W v a t)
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
  have hmul : total (F Q) g = 2^v * total (F P) f :=
    cut_low hf' hg' (cut_high hf hg he hh hc) hh hd'
  have hmem : z ∈ F P ∪ F Q := by
    simp only [F,mem_union,mem_below,mem_above]
    exact (mem_union.mp hz).imp (fun hp => ⟨⟨hp,hi'⟩,hk⟩) (fun hq => ⟨⟨hq,hi'⟩,hk⟩)
  have hu : Admissible W (F P) f := hf'.mono (below_sub _ _)
  have hw : Admissible W (F Q) g := hg'.mono (below_sub _ _)
  obtain ⟨u,hu',-⟩ := common hu hw hmul hmem
  have hp : (F P).Nonempty := ⟨u,hu'⟩
  exact ⟨packing_pos (hp.mono (sub _)) _,(far hu hw hmul ha hp).trans (packing_mono (sub _) _),
    (hb _ _ _ _ hu hw hmul hp).trans (Nat.add_le_add (packing_mono (sub _) _) (packing_mono (sub _) _))⟩

theorem ready (hf : Admissible W P f) (hg : Admissible W Q g) (he : total Q g = 2^v * total P f)
    (ha : 3^(a+W+1) ≤ 2^v) (hh : 2^v * 3^(W+1) ≤ 3^h) (hb : Whole W v a t) :
    Ready P Q a h t := by
  have hpos : 0 < h := by
    by_contra! e
    rw [show h = 0 by omega,pow_zero,pow_succ,← mul_assoc] at hh
    have : 0 < 2^v * 3^W := by positivity
    omega
  exact ⟨hpos,fun _ hz _ _ => ⟨fun _ hi hj hc => left_point hf hg he hz hh hc hi hj,
    fun _ hi hj hc => right_point hf hg he hz ha hh hc hi hj, both hf hg he hz ha hh hb⟩⟩

end Ternary.Signed
