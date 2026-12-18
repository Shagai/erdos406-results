import Ternary.Weighted.Tenth

/-!
Statement on the integer line. The order and the attached profiles are
translated together. The coordinate-change proof is adapted from the
earlier degree-twelve checks by the translation argument for the adaptive bound.
-/

namespace Ternary.Weighted
open Finset

def IntGrowth (X : Finset ℤ) (b : ℕ) (N : ℤ → ℝ → ℕ) : Prop :=
  ∀ s : ℝ, 256 * b ≤ s → ∀ j : ℕ, ∀ a : ℝ, s ≤ a →
    a ≤ (5/2:ℝ)^j * s → a ≤ 85 * s →
    ∀ x ∈ X, ∀ y ∈ X, x < y → width s j ≤ ((y-x:ℤ):ℝ) →
    ((y-x:ℤ):ℝ) < width s (j+1) →
    Success b s a j (N x) ∨ Success b s a j (N y)

theorem translate {Y : Finset ℕ} {z : ℤ} {b : ℕ} {N : ℤ → ℝ → ℕ}
    (hc : IntGrowth (Y.image fun n : ℕ => z + n) b N) :
    PairGrowth Y b (fun n => N (z+n)) := by
  intro s hs j a ha hu hv x hx y hy hxy lo hi
  have hx' := mem_image_of_mem (f := fun n : ℕ => z + n) hx
  have hy' := mem_image_of_mem (f := fun n : ℕ => z + n) hy
  have hit := hc s hs j a ha hu hv _ hx' _ hy' (show z+(x:ℤ) < z+y by omega)
  rw [show z+(y:ℤ)-(z+x) = ↑(y-x:ℕ) by omega, Int.cast_natCast] at hit
  exact hit lo hi

theorem shift_exists (X : Finset ℤ) :
    ∃ (z : ℤ) (Y : Finset ℕ), Y.image (fun n : ℕ => z + n) = X ∧ Y.card = X.card := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · exact ⟨0, ∅, by simp⟩
  let z := X.min' hX
  let encode := fun a : ℤ => (a-z).toNat
  let Y := X.image encode
  have inverse (a : ℤ) (ha : a ∈ X) : z + (encode a:ℤ) = a := by
    have hz : z ≤ a := min'_le X a ha
    dsimp only [encode]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hz)]
    omega
  have eq : Y.image (fun n : ℕ => z + n) = X := by
    ext a
    constructor
    · intro ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
      rwa [inverse c hc]
    · intro ha
      exact mem_image.mpr ⟨encode a, mem_image_of_mem _ ha, inverse a ha⟩
  refine ⟨z,Y,eq,le_antisymm card_image_le ?_⟩
  exact eq ▸ (show (Y.image fun n : ℕ => z+n).card ≤ Y.card from card_image_le)

theorem integer_moment (X : Finset ℤ) (b : ℕ) (N : ℤ → ℝ → ℕ) (k : ℤ → ℕ) (hb : 0 < b)
    (hn : ∀ x ∈ X, ∀ a : ℝ, 256 * b ≤ a → 0 < N x a)
    (hm : ∀ x ∈ X, ∀ s a : ℝ, 256 * b ≤ s → s ≤ a → N x a ≤ N x s)
    (hp : IntGrowth X b N) (hi : ∀ x ∈ X, N x (256 * b) ≤ k x) :
    ∑ x ∈ X, 1 / (k x:ℝ)^10 ≤ 41000 * (b:ℝ) := by
  obtain ⟨z,Y,rfl,-⟩ := shift_exists X
  rw [sum_image (by intro i _ j _ heq; exact Int.ofNat_inj.mp (add_left_cancel heq))]
  exact (tenth_moment Y b (fun n => N (z+n)) (fun n => k (z+n)) hb
    (fun _ h => hn _ (mem_image_of_mem _ h)) (fun _ h => hm _ (mem_image_of_mem _ h))
    (translate hp) (fun _ h => hi _ (mem_image_of_mem _ h))).1

theorem integer_cover (X : Finset ℤ) (b K : ℕ) (N : ℤ → ℝ → ℕ) (hb : 0 < b) (hK : 0 < K)
    (hn : ∀ x ∈ X, ∀ a : ℝ, 256 * b ≤ a → 0 < N x a)
    (hm : ∀ x ∈ X, ∀ s a : ℝ, 256 * b ≤ s → s ≤ a → N x a ≤ N x s)
    (hp : IntGrowth X b N) (hi : ∀ x ∈ X, N x (256 * b) ≤ K) :
    ∃ F ⊆ X, F.card ≤ 100 * K^10 ∧
      (∀ y ∈ X, ∃ x ∈ F, 0 ≤ y-x ∧ y-x < 410 * (b:ℤ)) ∧ X.card ≤ 41000*b*K^10 := by
  obtain ⟨z,Y,rfl,hcard⟩ := shift_exists X
  obtain ⟨G,hG,hsize,hcov,hcnt⟩ :=
    tenth_cover Y b K (fun n => N (z+n)) hb hK
      (fun _ h => hn _ (mem_image_of_mem _ h)) (fun _ h => hm _ (mem_image_of_mem _ h))
      (translate hp) (fun _ h => hi _ (mem_image_of_mem _ h))
  refine ⟨G.image (fun n : ℕ => z+n), image_subset_image hG, card_image_le.trans hsize, ?_, ?_⟩
  · intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨u,hu,uv,gap⟩ := hcov v hv
    exact ⟨z+u, mem_image_of_mem _ hu, by omega⟩
  · exact hcard ▸ hcnt

end Ternary.Weighted
