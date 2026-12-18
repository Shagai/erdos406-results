import Ternary.Distances
import Ternary.Sizes

/-! Combine the separated bands with the three reserved trits. -/
namespace Ternary.Scale
open Word Finset Forms

theorem interior {v a j t u w : ℕ} {P Q : Finset ℕ} {f g : ℕ → ℕ}
    (hf : Good P f) (hg : Good Q g) (he : val Q g = 2^v * val P f)
    (hp : Top P u) (hq : Top Q w) (ha : 1 ≤ a) (hv : 2*((a+1)*(multiplier j)^t) ≤ v)
    (hscale : (v:ℝ)/↑(a+1:ℕ) ≤ 4*(5/2:ℝ)^j) :
    let x := (a+1)*(multiplier j)^t
    t ≤ packing (inside P u a x ∪ inside Q w a x) a := by
  let z := fun i : ℕ => (a+1)*(multiplier j)^i
  have hm : 1 ≤ multiplier j := by unfold multiplier; omega
  have hz : Monotone z :=
    fun _ _ hij => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm hij)
  have lo (i) : a+1 ≤ z i := by simpa [z] using hz (Nat.zero_le i)
  have hi (i) : stop j (z i) + z i = z (i+1) := by
    rw [stop, ← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hm]
    unfold z
    rw [pow_succ]
    ring
  change t ≤ packing (inside P u a (z t) ∪ inside Q w a (z t)) a
  apply Scale.strips (fun i y => z i ≤ y ∧ y < stop j (z i))
  · intro i hi'
    have hl := lo i
    have hu := hz (show i+1 ≤ t from hi')
    have heq := hi i
    have hv' : 2*z i ≤ v := (Nat.mul_le_mul_left _ (hz hi'.le)).trans hv
    have hc : (v:ℝ)/(z i:ℝ) ≤ 4*(5/2:ℝ)^j :=
      le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Nat.cast_le.mpr hl)) hscale
    by_contra! hn
    apply gap hf hg he hp hq (by omega : 2 ≤ z i) hv' hc
    · intro p hmem hlow
      by_contra! hsmall
      apply (hn (u-p) _ hlow).not_gt hsmall
      exact mem_union_left _ (mem_filter.mpr
        ⟨mem_image.mpr ⟨p,hmem,rfl⟩,by omega,by omega⟩)
    · intro q hmem hlow
      by_contra! hsmall
      apply (hn (w-q) _ hlow).not_gt hsmall
      exact mem_union_right _ (mem_filter.mpr
        ⟨mem_image.mpr ⟨q,hmem,rfl⟩,by omega,by omega⟩)
  · intro i k hik x y hx hy
    have := hz (show i+1 ≤ k from hik)
    have := lo i
    have := hi i
    left
    omega

theorem long : Long := by
  intro s hs j ht u hu hu' v hv hv'
  obtain ⟨ha,hv1,hv2,hscale⟩ := band_parameters hs ht hu hu' hv hv'
  intro P Q f g hf hg he hP
  obtain ⟨r,hr⟩ := hP
  obtain ⟨i,_,hi,_⟩ := common_low hf hg he (mem_union_left _ hr)
  obtain ⟨p,hp⟩ := top_exists (show P.Nonempty from ⟨r,hr⟩)
  obtain ⟨q,hq⟩ := top_exists (show Q.Nonempty from ⟨i,hi⟩)
  obtain ⟨k,hk,hfar⟩ := far_top hf hg he hp hq hv2 hv1
  let x := (⌊u⌋₊+1)*(multiplier j)^(Weighted.tier j)
  have upper := packing_union_le (inside P p ⌊u⌋₊ x) (inside Q q ⌊u⌋₊ x) ⌊u⌋₊
  have lower := interior hf hg he hp hq ha hv2 hscale
  have cnt := le_trans lower upper
  have first := reserve_one hp ⌊u⌋₊ x
  have second := reserve_two hq hk hfar
  change 1 + packing (inside Q q ⌊u⌋₊ x) ⌊u⌋₊ + 1 ≤ packing Q ⌊u⌋₊ at second
  omega

end Ternary.Scale
