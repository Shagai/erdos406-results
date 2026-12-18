import Ternary.Weighted.Partition

/-!
Weighted packing with trial-dependent costs. The credit from any success
has to work for every trial in the resulting state, at the same endpoint.
-/

namespace Ternary.Weighted
open Finset

/-- First-success induction for a separated sample. -/
theorem sum_separated {S : Type*} (E : Finset ℕ) (L : S → ℕ → ℕ) (t : S → ℕ → S)
    (C : ℕ → ℕ) (R : ℕ → S → ℕ) (V : ℕ → S → ℕ → ℝ) (p w : ℕ → ℝ) (A : ℝ)
    (hL : ∀ s, 0 < L s 0) (hmono : ∀ s, Monotone (L s))
    (hcover : ∀ s d, L s 0 ≤ d → ∃ j, L s j ≤ d ∧ d < L s (j + 1))
    (hC : ∀ j, 0 < C j) (ht : ∀ s j, L (t s j) 0 ≤ C j * L s j)
    (hR : ∀ x ∈ E, ∀ s, 0 < R x s) (hV : ∀ x ∈ E, ∀ s, ∃ i, 1 ≤ V x s i)
    (hp : ∀ j, 0 ≤ p j) (hw : ∀ x ∈ E, 0 ≤ w x)
    (hpair : ∀ s j, ∀ x ∈ E, ∀ y ∈ E, x < y → L s j ≤ y - x → y - x < L s (j + 1) →
      (R x (t s j) < R x s ∧ ∀ i, V x (t s j) i ≤ p j * V x s j) ∨
      (R y (t s j) < R y s ∧ ∀ i, V y (t s j) i ≤ p j * V y s j))
    (hA : 1 ≤ A) (hsum : ∀ J : Finset ℕ, 1 + A * (∑ j ∈ J, (C j : ℝ) * p j) ≤ A)
    (s₀ : S) (M : ℝ) (hM : 0 ≤ M)
    (hinit : ∀ x ∈ E, ∀ i, w x * V x s₀ i ≤ M)
    (hsep : ∀ x ∈ E, ∀ y ∈ E, x < y → L s₀ 0 ≤ y - x) :
    ∑ x ∈ E, w x ≤ A * M := by
  let P (s : S) (x j : ℕ) := R x (t s j) < R x s ∧ ∀ i, V x (t s j) i ≤ p j * V x s j
  have bound (k : ℕ) (T : Finset ℕ) (hT : T ⊆ E) (s : S) (m : ℝ)
      (hm : 0 ≤ m) (hgap : ∀ x ∈ T, ∀ y ∈ T, x < y → L s 0 ≤ y - x)
      (hcost : ∀ x ∈ T, ∀ i, w x * V x s i ≤ m) (hcap : ∀ x ∈ T, R x s ≤ k) :
      ∑ x ∈ T, w x ≤ A * m := by
    induction k generalizing T s m with
    | zero =>
      have he : T = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun x hx => Nat.not_le.mpr (hR x (hT hx) s) (hcap x hx))
      rw [he, sum_empty]
      exact mul_nonneg (zero_le_one.trans hA) hm
    | succ k ih =>
      obtain ⟨B,J,F,_,hB,hbad,hJ,hF,hdist⟩ :=
        Adaptive.first_success T (L s) (P s) (hmono s) (hcover s) hgap
          (fun j x hx y hy => hpair s j x (hT hx) y (hT hy))
      rw [sum_partition T B J F (P s) w hbad hJ hF]
      apply sum_fibers B J F C w p A m hB hm _ (hsum J)
      · intro j _
        have sub : F j ⊆ T := fun x hx => ((hF j x).mp hx).1
        have wins (x) (hx : x ∈ F j) : P s x j := ((hF j x).mp hx).2.1
        have hpos : 0 < L s j := (hL s).trans_le (hmono s (Nat.zero_le j))
        apply sum_thin (F j) (L s j) (C j) hpos (hC j) (hdist j)
        intro U hU uGap
        apply ih U (Subset.trans hU (Subset.trans sub hT)) (t s j) (p j * m)
          (mul_nonneg (hp j) hm)
        · exact fun x hx y hy hlt => (ht s j).trans (uGap x hx y hy hlt)
        · intro x hx i
          have hit := wins x (hU hx)
          have hxT := sub (hU hx)
          calc
            _ ≤ w x * (p j * V x s j) :=
              mul_le_mul_of_nonneg_left (hit.2 i) (hw x (hT hxT))
            _ = p j * (w x * V x s j) := mul_left_comm _ _ _
            _ ≤ p j * m := mul_le_mul_of_nonneg_left (hcost x hxT j) (hp j)
        · intro x hx
          exact Nat.le_of_lt_succ ((wins x (hU hx)).1.trans_le (hcap x (sub (hU hx))))
      · intro x hx
        have hxT := ((hbad x).mp hx).1
        obtain ⟨i,hi⟩ := hV x (hT hxT) s
        exact (le_mul_of_one_le_right (hw x (hT hxT)) hi).trans (hcost x hxT i)
  exact bound (E.sup (fun x => R x s₀)) E (Subset.refl E) s₀ M hM hsep hinit
    (fun _ hx => le_sup (f := fun x => R x s₀) hx)

/-- A sample with arbitrary integral spacings costs at most the initial width
times the bound for a separated one. -/
theorem sum_all {S : Type*} (E : Finset ℕ) (L : S → ℕ → ℕ) (t : S → ℕ → S)
    (C : ℕ → ℕ) (R : ℕ → S → ℕ) (V : ℕ → S → ℕ → ℝ) (p w : ℕ → ℝ) (A : ℝ)
    (hL : ∀ s, 0 < L s 0) (hmono : ∀ s, Monotone (L s))
    (hcover : ∀ s d, L s 0 ≤ d → ∃ j, L s j ≤ d ∧ d < L s (j + 1))
    (hC : ∀ j, 0 < C j) (ht : ∀ s j, L (t s j) 0 ≤ C j * L s j)
    (hR : ∀ x ∈ E, ∀ s, 0 < R x s) (hV : ∀ x ∈ E, ∀ s, ∃ i, 1 ≤ V x s i)
    (hp : ∀ j, 0 ≤ p j) (hw : ∀ x ∈ E, 0 ≤ w x)
    (hpair : ∀ s j, ∀ x ∈ E, ∀ y ∈ E, x < y → L s j ≤ y - x → y - x < L s (j + 1) →
      (R x (t s j) < R x s ∧ ∀ i, V x (t s j) i ≤ p j * V x s j) ∨
      (R y (t s j) < R y s ∧ ∀ i, V y (t s j) i ≤ p j * V y s j))
    (hA : 1 ≤ A) (hsum : ∀ J : Finset ℕ, 1 + A * (∑ j ∈ J, (C j : ℝ) * p j) ≤ A)
    (s₀ : S) (M : ℝ) (hM : 0 ≤ M)
    (hinit : ∀ x ∈ E, ∀ i, w x * V x s₀ i ≤ M) :
    ∑ x ∈ E, w x ≤ L s₀ 0 * (A * M) := by
  apply sum_thin E 1 (L s₀ 0) (by decide) (hL s₀) (by intros; omega)
  intro T hT hsep
  simp only [mul_one] at hsep
  exact sum_separated T L t C R V p w A hL hmono hcover hC ht
    (fun x hx => hR x (hT hx)) (fun x hx => hV x (hT hx)) hp
    (fun x hx => hw x (hT hx))
    (fun s j x hx y hy => hpair s j x (hT hx) y (hT hy))
    hA hsum s₀ M hM (fun x hx => hinit x (hT hx)) hsep

end Ternary.Weighted
