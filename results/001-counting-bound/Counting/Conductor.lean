import Counting.Prefix
import Counting.TransferRows
import Counting.Scale
import Counting.ConductorRows

/-! Reindexing the nonzero frequencies by their ternary conductor, with the
primitive row bound applied only through the actual cutoff height. -/
noncomputable section
namespace Erdos406.Counting
open Finset

/-- Above the cutoff the two primitive branches are empty. This extends a
finite set of rows to the full domain of the conductor summation lemma. -/
private def extendRows (F : ℕ → ℕ → ℝ) (r : ℕ) : ℕ → ℕ → ℝ
  | 0, t => F 0 t
  | j+1, t => if j < r then F (j+1) t else
      if t%3 = 0 then extendRows F r j (t/3) else 0

private theorem extended_agrees (F : ℕ → ℕ → ℝ) {r j : ℕ} (hj : j ≤ r) (t : ℕ) :
    extendRows F r j t = F j t := by
  cases j with
  | zero => rfl
  | succ j => simp [extendRows, show j < r by omega]

private theorem finite_conductor_sum (F : ℕ → ℕ → ℝ) (r : ℕ) (a C : ℝ)
    (ha : 1<a) (hC : 0≤C) (hz : F 0 0 = 0)
    (hd : ∀ j t, F (j+1) (3*t) = F j t)
    (hp : ∀ j < r, (∑ t ∈ range (3^j), (F (j+1) (3*t+1) + F (j+1) (3*t+2))) ≤ C*a^(j+1)) :
    (∑ t ∈ range (3^r), F r t) ≤ C*a^(r+1)/(a-1) := by
  let G := extendRows F r
  have hzero : G 0 0 = 0 := hz
  have hdown : ∀ j t, G (j+1) (3*t) = G j t := by
    intro j t
    by_cases hj : j<r
    · rw [show G (j+1) (3*t) = F (j+1) (3*t) from extended_agrees F hj (3*t),
        show G j t = F j t from extended_agrees F hj.le t, hd]
    · simp [G, extendRows, hj]
  have hprim : ∀ j, (∑ t ∈ range (3^j), (G (j+1) (3*t+1)+G (j+1) (3*t+2))) ≤ C*a^(j+1) := by
    intro j
    by_cases hj : j<r
    · simpa only [G, extended_agrees F hj] using hp j hj
    · have h₁ (t : ℕ) : (3*t+1)%3 ≠ 0 := by omega
      have h₂ (t : ℕ) : (3*t+2)%3 ≠ 0 := by omega
      simp [G, extendRows, hj, h₁, h₂, mul_nonneg hC (pow_nonneg (by linarith : 0≤a) (j+1))]
  simpa only [G, extended_agrees F (le_refl r)] using
    Erdos406.CountAudit.bound_after_conductor_sum G a C ha hC hzero hdown hprim r

/-- A bound for the sum of the raw cosine products, conditional only on
the displayed primitive branch estimates. -/
theorem conductor_from_primitive (h b r : ℕ) (hbr : b+r=h)
    (hp : ∀ j < r, (∑ t ∈ range (3^j),
       ((∑ d : Word h, Transfer.R (b+j+1) ((3*t+1)*(slope d : ZMod (3^h)).val)) +
        (∑ d : Word h, Transfer.R (b+j+1) ((3*t+2)*(slope d : ZMod (3^h)).val)))) ≤
        (2:ℝ)^h * (25/16) * L^b * (3*S)^(j+1)) :
    (∑ t ∈ range (3^r-1), ∑ d : Word h, Transfer.R h ((t+1)*(slope d : ZMod (3^h)).val)) ≤
       (2:ℝ)^h * (4*((3:ℝ)^r)^(1-delta)*L^h) := by
  let F := fun j t : ℕ => if t=0 then (0:ℝ) else
    ∑ d : Word h, Transfer.R (b+j) (t*(slope d : ZMod (3^h)).val)
  have hd : ∀ j t, F (j+1) (3*t) = F j t := by
    intro j t
    cases t with
    | zero => simp [F]
    | succ t =>
      simp only [F, Nat.mul_eq_zero, OfNat.ofNat_ne_zero, Nat.succ_ne_zero,
        or_self, if_false, ← Nat.add_assoc, Nat.mul_assoc, Transfer.R_descent]
  have hprim : ∀ j < r, (∑ t ∈ range (3^j), (F (j+1) (3*t+1)+F (j+1) (3*t+2))) ≤
      ((2:ℝ)^h * (25/16) * L^b)*(3*S)^(j+1) := by
    intro j hj
    simpa [F, ← Nat.add_assoc] using hp j hj
  have hbound := finite_conductor_sum F r (3*S) ((2:ℝ)^h*(25/16)*L^b)
    (by norm_num [S]) (by have := L_pos; positivity) (by simp [F]) hd hprim
  have hn : 3^r-1+1 = 3^r := by
    have hp₀ : 0 < 3^r := by positivity
    omega
  have hleft : (∑ t ∈ range (3^r), F r t) =
      ∑ t ∈ range (3^r-1), ∑ d : Word h, Transfer.R h ((t+1)*(slope d : ZMod (3^h)).val) := by
    conv_lhs => rw [← hn, sum_range_succ']
    simp only [F, Nat.add_one_ne_zero, if_false, hbr, if_true, add_zero]
  rw [hleft] at hbound
  refine hbound.trans ?_
  calc
    _ = (2:ℝ)^h * (((25/16)*L^b)*(3*S)^(r+1)/(3*S-1)) := by ring
    _ ≤ _ := by
      rw [← hbr]
      exact mul_le_mul_of_nonneg_left (conductor_constant b r) (by positivity)

end Erdos406.Counting
