import Ternary.Shifted

/-! Runs of ones in powers omitting 2, and shifts that can vary with
the exponent. Both sets of intervals have anchors in the stated set. -/
namespace Ternary.Changes

open Finset Signed

def fewChanges (W K : ℕ) : Set ℕ :=
  {n | ∃ p, 0 < p ∧ p ≤ W ∧ count p n ≤ K}

def fewRuns (K : ℕ) : Set ℕ := {n | clean n ∧ runs n ≤ K}

theorem fixed_cover {p : ℕ} (hp : 0 < p) (K : ℕ) :
    {n | count p n ≤ K}.Finite ∧ {n | count p n ≤ K}.ncard ≤ 41000*K^10 ∧
      ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ {n | count p n ≤ K} ∧ F.card ≤ 100*K^10 ∧
        ∀ y : ℕ, count p y ≤ K → ∃ x ∈ F, x ≤ y ∧ y-x < 410 := by
  have h := restricted (K := K) (fixed_pos hp) (by decide : 0 < 1) {n | count p n ≤ K}
    (fun n hn => ⟨_,hn,fixed hp n⟩)
  simpa only [mul_one, Set.mem_ofPred_eq] using h

theorem variable_cover {W : ℕ} (hw : 0 < W) (K : ℕ) :
    (fewChanges W K).Finite ∧ (fewChanges W K).ncard ≤ 41000*W*K^10 ∧
      ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ fewChanges W K ∧ F.card ≤ 100*K^10 ∧
        ∀ y ∈ fewChanges W K, ∃ x ∈ F, x ≤ y ∧ y-x < 410*W := by
  refine restricted (u := 1) (K := K) one_ne_zero hw _ ?_
  rintro n ⟨p,hp,hb,hc⟩
  exact ⟨_,hc,varying hp hb n⟩

theorem twice_runs {n : ℕ} (hn : clean n) : count 1 n = 2 * runs n :=
  twice _ _ hn

theorem runs_pos {n : ℕ} (hn : clean n) : 0 < runs n := by
  have h := nonzero (by decide : 0 < 1) n
  rw [twice_runs hn] at h
  omega

theorem runs_cover (K : ℕ) :
    (fewRuns K).Finite ∧ (fewRuns K).ncard ≤ 41000*(2*K)^10 ∧
      ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ fewRuns K ∧ F.card ≤ 100*(2*K)^10 ∧
        ∀ y ∈ fewRuns K, ∃ x ∈ F, x ≤ y ∧ y-x < 410 := by
  have sub : ∀ n ∈ fewRuns K, (n:ℤ) ∈ few 1 1 (2*K) := by
    rintro n ⟨hn,hk⟩
    have h : count 1 n ≤ 2*K := (twice_runs hn).le.trans (Nat.mul_le_mul_left _ hk)
    exact ⟨_,h,varying (by decide : 0 < 1) le_rfl n⟩
  simpa only [mul_one] using restricted one_ne_zero (by decide : 0 < 1) _ sub

theorem runs_moment :
    Summable (fun n : {n : ℕ // clean n} => 1/(runs n:ℝ)^10) ∧
    (∑' n : {n : ℕ // clean n}, 1/(runs n:ℝ)^10) ≤ 41984000 := by
  have bound (E : Finset {n : ℕ // clean n}) :
      (∑ n ∈ E, 1/(runs n:ℝ)^10) ≤ 41984000 := by
    have h := finite_weight (by decide : 0 < 1) (E.image Subtype.val)
    rw [sum_image Subtype.val_injective.injOn] at h
    calc
      _ = 2^10 * (∑ n ∈ E, 1/(count 1 n:ℝ)^10) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        rw [twice_runs n.property,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
        ring_nf
      _ ≤ 2^10 * (41000:ℝ) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by norm_num
  have hs : Summable (fun n : {n : ℕ // clean n} => 1/(runs n:ℝ)^10) :=
    summable_of_sum_le (by intro n; dsimp; positivity) bound
  exact ⟨hs,le_of_tendsto hs.hasSum (Filter.Eventually.of_forall bound)⟩

theorem runs_limit :
    Filter.Tendsto (fun K : ℕ => ((fewRuns K).ncard:ℝ)/(K:ℝ)^10)
      Filter.atTop (nhds 0) := by
  classical
  let S (K : ℕ) : Set {n : ℕ // clean n} := {n | runs n ≤ K}
  have im (K : ℕ) : Subtype.val '' S K = fewRuns K := by
    ext n
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
    · rintro ⟨hn,hk⟩
      exact ⟨⟨n,hn⟩,hk,rfl⟩
  have hf (K) : (S K).Finite := by
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    rw [im K]
    exact (runs_cover K).1
  have hc : ∀ K, (fewRuns K).ncard = (S K).ncard := fun K => by
    rw [← im K,Set.ncard_image_of_injective _ Subtype.val_injective]
  simp_rw [hc]
  apply threshold_limit S hf runs_moment.1 (fun _ => by positivity)
  intro K n hn
  have h : (0:ℝ) < runs n := Nat.cast_pos.mpr (runs_pos n.property)
  exact one_div_le_one_div_of_le (pow_pos h 10)
    (pow_le_pow_left₀ h.le (Nat.cast_le.mpr (show runs n ≤ K from hn)) _)

end Ternary.Changes
