import Ternary.Weighted.Step

/-!
Consequences of the local covering comparison for an arbitrary finite
sample. The positivity and monotonicity of the profile are explicit
inputs. The arithmetic origin of these hypotheses is outside this file.
-/

namespace Ternary.Weighted
open Finset

theorem tenth_moment (E : Finset ℕ) (b : ℕ) (N : ℕ → ℝ → ℕ) (k : ℕ → ℕ)
    (hb : 0 < b)
    (hn : ∀ x ∈ E, ∀ a : ℝ, 256 * b ≤ a → 0 < N x a)
    (hm : ∀ x ∈ E, ∀ s a : ℝ, 256 * b ≤ s → s ≤ a → N x a ≤ N x s)
    (hp : PairGrowth E b N) (hi : ∀ x ∈ E, N x (256 * b) ≤ k x) :
    (∑ x ∈ E, 1 / (k x:ℝ)^10 ≤ 41000 * (b:ℝ)) ∧
    ((∀ x ∈ E, ∀ y ∈ E, x < y → 410*b ≤ y-x) →
      ∑ x ∈ E, 1 / (k x:ℝ)^10 ≤ 100) := by
  refine local_weight E b N hb hn hm hp _ (by intros; positivity) ?_
  intro x hx
  have hx' : 0 < k x := (hn x hx _ le_rfl).trans_le (hi x hx)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), one_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hi x hx)) _

theorem tenth_cover (E : Finset ℕ) (b K : ℕ) (N : ℕ → ℝ → ℕ)
    (hb : 0 < b) (hK : 0 < K)
    (hn : ∀ x ∈ E, ∀ a : ℝ, 256 * b ≤ a → 0 < N x a)
    (hm : ∀ x ∈ E, ∀ s a : ℝ, 256 * b ≤ s → s ≤ a → N x a ≤ N x s)
    (hp : PairGrowth E b N) (hi : ∀ x ∈ E, N x (256 * b) ≤ K) :
    ∃ F ⊆ E, F.card ≤ 100 * K^10 ∧
      (∀ y ∈ E, ∃ x ∈ F, x ≤ y ∧ y-x < 410 * b) ∧
      E.card ≤ 41000 * b * K^10 := by
  obtain ⟨F,hF,sep,cov,cnt⟩ := Adaptive.exists_packing E 1 (410*b) (by decide)
    (by positivity) (by intros; omega)
  simp only [mul_one] at sep cov
  have hG : PairGrowth F b N := fun s hs j a ha hu hv x hx y hy =>
    hp s hs j a ha hu hv x (hF hx) y (hF hy)
  have h := (tenth_moment F b N (fun _ => K) hb
    (fun x hx => hn x (hF hx)) (fun x hx => hm x (hF hx)) hG
    (fun x hx => hi x (hF hx))).2 sep
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    div_le_iff₀ (by positivity)] at h
  have hc : F.card ≤ 100 * K^10 := by exact_mod_cast h
  refine ⟨F,hF,hc,cov,?_⟩
  calc
    _ ≤ (410*b) * (100*K^10) := cnt.trans (Nat.mul_le_mul_left _ hc)
    _ = _ := by ring

end Ternary.Weighted
