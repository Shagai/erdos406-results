import Ternary.Distances
import Ternary.Sizes
import Ternary.Signed.Gap
import Ternary.Signed.Blocks

/-! Combine the separated bands with the three reserved trits. -/
namespace Ternary.Signed
open Word Finset Forms Scale

theorem interior {W v a j t u w : ℕ} {P Q : Finset ℕ} {f g : ℕ → ℤ}
    (hf : Admissible W P f) (hg : Admissible W Q g) (he : total Q g = 2^v * total P f)
    (hp : Top P u) (hq : Top Q w) (hw : 0 < W) (ha : 256*W ≤ a) (hv : 2*((a+1)*(multiplier j)^t) ≤ v)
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
    have hv' : 4*z i ≤ v := by
      have hx : 2*z i ≤ z (i+1) := by
        have h2 : 2 ≤ multiplier j := by unfold multiplier; omega
        apply le_trans (Nat.mul_le_mul_right _ h2)
        unfold z
        rw [pow_succ]
        exact le_of_eq (by ring)
      change 2*z t ≤ v at hv
      omega
    have hc : (v:ℝ)/(z i:ℝ) ≤ 4*(5/2:ℝ)^j :=
      le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Nat.cast_le.mpr hl)) hscale
    by_contra! hn
    apply Signed.gap hf hg he hp hq hw (by omega : 256*W ≤ z i) hv' hc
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

theorem far_top {W a x v u w : ℕ} {P Q : Finset ℕ} {f g : ℕ → ℤ}
    (hf : Admissible W P f) (hg : Admissible W Q g) (he : total Q g = 2^v * total P f)
    (hp : Top P u) (hq : Top Q w) (hx : 2*x ≤ v)
    (ha : 10*(a+1) ≤ v) (hW : 256*W ≤ a) :
    ∃ r ∈ Q, x+a+1 ≤ w-r := by
  obtain ⟨r,hr,hr',-⟩ := common hf hg he (mem_union_left _ hp.1)
  have hratio : (3:ℕ)^(W+x+a+1) ≤ 2^v := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (8:ℕ) ≠ 0 by decide)).mp
    rw [← pow_mul,← pow_mul, mul_comm v]
    apply le_trans (Nat.pow_le_pow_right (by decide) (show (W+x+a+1)*8 ≤ 5*v by omega))
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hh : (3:ℕ)^(W+x+a+1+r) < 3^(W+(w+1)) := by
    rw [pow_add]
    apply lt_of_le_of_lt _ (hg.upper (fun i hi => Nat.lt_succ_of_le (hq.2 i hi)))
    rw [size_eq he,mul_left_comm]
    exact Nat.mul_le_mul hratio (hf.lower hr).le
  have := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<3)).mp hh
  exact ⟨r,hr',by omega⟩

theorem long {s u : ℝ} {j v W : ℕ} (hw : 0 < W) (hs : 256*(W:ℝ) ≤ s)
    (ht : 0 < Weighted.tier j) (hu : s ≤ u) (hu' : u ≤ 85*s)
    (hv : Weighted.width s j ≤ (v:ℝ)) (hv' : (v:ℝ) < Weighted.width s (j+1)) :
    Whole W v ⌊u⌋₊ (Weighted.tier j) := by
  have h1 : (1:ℝ) ≤ W := by exact_mod_cast hw
  have ha : 256*W ≤ ⌊u⌋₊ := Nat.le_floor (by push_cast; linarith)
  obtain ⟨_,hv1,hv2,hscale⟩ := band_parameters (by linarith : 256 ≤ s) ht hu hu' hv hv'
  intro P Q f g hf hg he hP
  obtain ⟨r,hr⟩ := hP
  obtain ⟨i,_,hi,_⟩ := common hf hg he (mem_union_left _ hr)
  obtain ⟨p,hp⟩ := top_exists (show P.Nonempty from ⟨r,hr⟩)
  obtain ⟨q,hq⟩ := top_exists (show Q.Nonempty from ⟨i,hi⟩)
  obtain ⟨k,hk,hfar⟩ := far_top hf hg he hp hq hv2 hv1 ha
  let x := (⌊u⌋₊+1)*(multiplier j)^(Weighted.tier j)
  have upper := packing_union_le (inside P p ⌊u⌋₊ x) (inside Q q ⌊u⌋₊ x) ⌊u⌋₊
  have lower := interior hf hg he hp hq hw ha hv2 hscale
  have cnt := le_trans lower upper
  have first := reserve_one hp ⌊u⌋₊ x
  have second := reserve_two hq hk hfar
  change 1 + packing (inside Q q ⌊u⌋₊ x) ⌊u⌋₊ + 1 ≤ packing Q ⌊u⌋₊ at second
  omega

end Ternary.Signed
