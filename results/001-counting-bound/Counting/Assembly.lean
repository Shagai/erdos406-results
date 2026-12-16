import Counting.BlockArc
import Counting.Fejer
import Mathlib.Data.ZMod.Basic

/-! # From block Fourier sums to the interval count

The arithmetic interface consists of a translated interval covered by block
samples and low-frequency sums for those same samples.
-/

namespace Erdos406.Counting

open Finset

private theorem fejer_rearrange {a U F K : ℝ} {h : ℕ} (hK : 0 < K)
    (he : a * (2 / Real.pi * K) ^ 2 ≤ U * K + 2 * K * F)
    (hs : F ≤ U * (4 * K ^ (1 - delta) * L ^ h)) :
    a ≤ U * (Real.pi ^ 2 / 4 * (1 / K + 8 * L ^ h * K ^ (-delta))) := by
  have hp : K ^ (1 - delta) = K * K ^ (-delta) := by
    rw [sub_eq_add_neg, Real.rpow_add hK, Real.rpow_one]
  rw [hp] at hs
  calc
    a ≤ (U * K + 2 * K * (U * (4 * (K * K ^ (-delta)) * L ^ h))) /
        (2 / Real.pi * K) ^ 2 := by
      apply (le_div_iff₀ (by positivity : 0 < (2 / Real.pi * K) ^ 2)).2
      exact he.trans (add_le_add_left (mul_le_mul_of_nonneg_left hs (by positivity)) _)
    _ = _ := by field_simp [Real.pi_ne_zero, hK.ne']; ring

theorem count_of_block_sums {ι : Type*} [Fintype ι] {N X h : ℕ}
    (hX : 9 ≤ X) (hh : h = scale (X : ℝ)) (g : ι → ZMod (3 ^ h))
    (hcard : Fintype.card ι = 4 ^ h)
    (hcover : ∃ e : ℕ, ∀ (P : ZMod (3 ^ h) → Prop) [DecidablePred P],
      (∀ s < X, P (((e + s) / 3 ^ h : ℕ) : ZMod (3 ^ h))) →
      N ≤ (univ.filter (fun w : ι => P (g w))).card)
    (hspectrum : ∀ r ≤ h,
      (∑ j ∈ range (3 ^ r - 1), Complex.abs (∑ w : ι,
        phase (2 * Real.pi * ((g w).val : ℝ) / (3 : ℝ) ^ h) ^ (j + 1))) ≤
      (4 : ℝ) ^ h * (4 * ((3 : ℝ) ^ r) ^ (1 - delta) * L ^ h)) :
    (N : ℝ) ≤ 200 * (X : ℝ) ^ beta := by
  classical
  let q : ℕ := 3 ^ h
  let Δ := blockWidth X q
  let r := cutoffHeight Δ
  let K : ℕ := 3 ^ r
  have hq : 0 < q := pow_pos (by decide : 0 < (3 : ℕ)) h
  have hK : 0 < K := pow_pos (by decide : 0 < (3 : ℕ)) r
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  have hqcast : (q : ℝ) = (3 : ℝ) ^ h := by simp [q]
  have hKcast : (K : ℝ) = (3 : ℝ) ^ r := by simp [K]
  have hXr : (9 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨_, hqX, hscale, _⟩ := scale_bounds hXr
  rw [← hh, ← hqcast] at hqX
  rw [← hh] at hscale
  obtain ⟨hΔ, hΔ1⟩ := blockWidth_bounds (X := X) hq
  have hsmall : Δ ≤ 3 * gamma ^ h := by
    apply normalized_width hscale
    rw [← hqcast]
    exact blockWidth_le hq (by exact_mod_cast hqX)
  obtain ⟨hlo, hhi⟩ := cutoff_bounds hΔ hΔ1
  change (3 : ℝ) ^ r ≤ 1 / Δ at hlo
  change 1 / (3 * Δ) < (3 : ℝ) ^ r at hhi
  rw [← hKcast] at hlo hhi
  have hwidth : Δ / 2 ≤ 1 / (2 * (K : ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * (K : ℝ))).2
    linarith only [(le_div_iff₀ hΔ).1 hlo]
  obtain ⟨e, he⟩ := hcover
  obtain ⟨b, hb⟩ := wrapped_block_arc e X hq
  let P := fun m : ZMod (3 ^ h) => OnArc ((m.val : ℝ) / q) b (1 / (2 * K))
  let A := univ.filter (fun w : ι => P (g w))
  have hn : N ≤ A.card := by
    apply he P
    intro s hs
    obtain ⟨n, hw⟩ := hb (e + s) (by omega) (by omega)
    refine ⟨n, ?_⟩
    rw [sq, Nat.mod_mul_right_div_self] at hw
    simpa only [ZMod.val_natCast] using hw.trans hwidth
  let u := fun w : ι => ((g w).val : ℝ) / q
  have henergy := arc_count_le univ A u b K hK A.subset_univ
    (fun i hi => (mem_filter.1 hi).2)
  simp only [card_univ, hcard, Nat.cast_pow, Nat.cast_ofNat] at henergy
  have hs := hspectrum r (block_cutoff_height_le h X)
  rw [← hKcast, ← hqcast] at hs
  simp only [u, ← mul_div_assoc] at henergy
  have hout := fejer_rearrange hKr henergy hs
  have hconst := arc_constant hΔ hhi hsmall
  apply count_from_scale hXr
  rw [← hh]
  exact (show (N : ℝ) ≤ A.card by exact_mod_cast hn).trans
    (hout.trans (mul_le_mul_of_nonneg_left hconst (by positivity)))

end Erdos406.Counting
