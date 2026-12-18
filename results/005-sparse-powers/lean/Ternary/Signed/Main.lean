import Ternary.Signed.Orbit
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Choose

/-! The full signed, bounded-height orbit theorem. -/
namespace Ternary.Signed
open Finset Scale Weighted

variable {u : ℝ} {W : ℕ}

theorem profiles (hu : u ≠ 0) (hw : 0 < W) (X : Finset ℤ) (hX : ↑X ⊆ orbit u W) :
    ∃ N : ℤ → ℝ → ℕ, (∀ x ∈ X, ∀ a, 0 < N x a) ∧ (∀ x ∈ X, Antitone (N x)) ∧
      IntGrowth X W N ∧ ∀ x ∈ X, N x (256*W) ≤ least u W x := by
  choose! C P f hm using fun n (hn : n ∈ X) => make_model hu hw (least_spec (hX hn)).1
  refine ⟨fun n => profile (P n),?_,?_,?_,?_⟩
  · intro n hn a
    exact packing_pos (hm n hn).2.2.2.2.1 _
  · exact fun n _ => (packing_antitone (P n)).comp_monotone Nat.floor_mono
  · intro s hs j a hsa ha hu' x hx y hy hxy hv hv'
    let v := (y-x).toNat
    have hv0 : (v:ℤ) = y-x := Int.toNat_of_nonneg (by omega)
    obtain ⟨p,q,hp,hq,he⟩ :=
      model_pair (v := v) (hm x hx) (hm y hy) (by omega)
    have hc : (v:ℝ) = ↑(y-x:ℤ) := by rw [← hv0]; norm_cast
    exact choose_endpoint hw hp hq he hs hsa ha hu' (by rwa [hc]) (by rwa [hc])
  · exact fun n hn => (hm n hn).2.2.2.2.2.1

theorem finite_moment (hu : u ≠ 0) (hw : 0 < W) (X : Finset ℤ) (hX : ↑X ⊆ orbit u W) :
    ∑ n ∈ X, 1/(least u W n:ℝ)^10 ≤ 41000 * (W:ℝ) := by
  obtain ⟨N,hp,hm,hg,hi⟩ := profiles hu hw X hX
  exact integer_moment X W N _ hw (fun x hx a _ => hp x hx a)
    (fun x hx _ _ _ h => hm x hx h) hg hi

theorem moment (hu : u ≠ 0) (hw : 0 < W) :
    Summable (fun n : orbit u W => 1/(least u W n:ℝ)^10) ∧
    (∑' n : orbit u W, 1/(least u W n:ℝ)^10) ≤ 41000 * (W:ℝ) := by
  have bound (Y : Finset (orbit u W)) :
      ∑ n ∈ Y, 1/(least u W n:ℝ)^10 ≤ 41000 * (W:ℝ) := by
    have hY : (↑(Y.image Subtype.val) : Set ℤ) ⊆ orbit u W := by
      intro n hn
      obtain ⟨y,_,rfl⟩ := mem_image.mp (show n ∈ Y.image Subtype.val from hn)
      exact y.property
    have h := finite_moment hu hw _ hY
    rwa [sum_image Subtype.val_injective.injOn] at h
  have hs : Summable (fun n : orbit u W => 1/(least u W n:ℝ)^10) :=
    summable_of_sum_le (by intro n; dsimp; positivity) bound
  exact ⟨hs,le_of_tendsto hs.hasSum (Filter.Eventually.of_forall bound)⟩

theorem finite_cover (hu : u ≠ 0) (hw : 0 < W) (K : ℕ) (X : Finset ℤ)
    (hX : ↑X ⊆ few u W K) :
    ∃ F ⊆ X, F.card ≤ 100 * K^10 ∧
      (∀ y ∈ X, ∃ x ∈ F, 0 ≤ y-x ∧ y-x < 410 * (W:ℤ)) ∧ X.card ≤ 41000*W*K^10 := by
  by_cases hk : K = 0
  · have he : X = ∅ := by
      refine eq_empty_of_forall_notMem fun n hn => ?_
      obtain ⟨k,hk',hr⟩ := hX hn
      have := hr.1
      omega
    exact ⟨∅,by simp [he]⟩
  have ho : ↑X ⊆ orbit u W := by
    intro n hn
    obtain ⟨k,_,hr⟩ := hX hn
    exact ⟨k,hr⟩
  obtain ⟨N,hp,hm,hg,hi⟩ := profiles hu hw X ho
  refine integer_cover X W K N hw (by omega) (fun x hx a _ => hp x hx a)
    (fun x hx _ _ _ h => hm x hx h) hg ?_
  intro n hn
  obtain ⟨k,hk',hr⟩ := hX hn
  exact (hi n hn).trans (((least_spec (ho hn)).2 _ hr).trans hk')

theorem covering (hu : u ≠ 0) (hw : 0 < W) (K : ℕ) :
    (few u W K).Finite ∧ (few u W K).ncard ≤ 41000*W*K^10 ∧
    ∃ F : Finset ℤ, (↑F : Set ℤ) ⊆ few u W K ∧ F.card ≤ 100*K^10 ∧
      ∀ y ∈ few u W K, ∃ x ∈ F, 0 ≤ y-x ∧ y-x < 410*(W:ℤ) := by
  have hf : (few u W K).Finite := by
    by_contra h
    obtain ⟨X,hX,eq⟩ := Set.Infinite.exists_subset_card_eq h (41000*W*K^10+1)
    obtain ⟨_,_,_,_,bound⟩ := finite_cover hu hw K X hX
    omega
  have hs : (↑hf.toFinset : Set ℤ) = few u W K := hf.coe_toFinset
  obtain ⟨F,hF,hsize,hcover,hcard⟩ := finite_cover hu hw K hf.toFinset hs.subset
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact ⟨hf,hcard,F,fun _ hn => hs.subset (hF hn),hsize,fun y hy => hcover y (hs.symm.subset hy)⟩

theorem width_cover (hu : u ≠ 0) (hw : 0 < W) (K : ℕ) :
    ∃ G : Finset ℤ, G.card ≤ 41000*K^10 ∧
      ∀ y ∈ few u W K, ∃ x ∈ G, 0 ≤ y-x ∧ y-x < (W:ℤ) := by
  obtain ⟨F,_,hsize,hcover⟩ := (covering hu hw K).2.2
  let origin (p : ℤ × ℕ) := p.1 + (↑(p.2 * W):ℤ)
  refine ⟨(F ×ˢ range 410).image origin, ?_, ?_⟩
  · apply card_image_le.trans
    rw [card_product, card_range]
    omega
  intro y hy
  obtain ⟨x,hx,nonneg,gap⟩ := hcover y hy
  let d := (y-x).toNat
  have hd : (d:ℤ) = y-x := Int.toNat_of_nonneg nonneg
  have lt : d / W < 410 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
  refine ⟨origin (x,d / W), mem_image_of_mem _ (mem_product.mpr ⟨hx,mem_range.mpr lt⟩), ?_⟩
  dsimp only [origin]
  have hlo := Nat.div_mul_le_self d W
  have hhi : d < d / W * W + W := Nat.lt_div_mul_add hw
  omega

end Ternary.Signed
