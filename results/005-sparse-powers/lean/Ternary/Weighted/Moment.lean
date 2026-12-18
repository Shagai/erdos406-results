import Ternary.Weighted.Budget
import Ternary.Weighted.Packing
import Ternary.Adaptive.Bands

/-!
A uniform inverse tenth moment. A recorded trial may be evaluated at
many next fine scales. The same member of the pair supplies all of them.
-/

namespace Ternary.Weighted
open Finset

theorem gain_large (g : ℕ) : 4/3 < gain g := by
  unfold gain
  split_ifs <;> norm_num1
  have h : (6:ℝ) ≤ g := by exact_mod_cast (show 6 ≤ g by omega)
  linarith

/-- Conversion of the deterministic lookahead comparison to the two
inputs of the first-success induction. -/
theorem credit_step (N M : ℕ → ℕ) (d : ℕ → ℝ) (j g : ℕ)
    (hM : ∀ i, 0 < M i) (hN : N j ≤ N 0)
    (hd : ∀ i, 3/4 ≤ d i ∧ d i ≤ 1)
    (h : ∀ i, gain g * (d i * M i) ≤ d j * N j) :
    M 0 < N 0 ∧ ∀ i, (d i * M i)^10 ≤ price g * (d j * N j)^10 := by
  have hpos (i) : 0 < d i := lt_of_lt_of_le (by norm_num) (hd i).1
  constructor
  · have gm : 1 < gain g * d 0 := by
      calc
        (1:ℝ) = 4/3 * (3/4) := by norm_num
        _ < gain g * (3/4) := mul_lt_mul_of_pos_right (gain_large g) (by norm_num)
        _ ≤ gain g * d 0 := mul_le_mul_of_nonneg_left (hd 0).1 (gain_pos g).le
    apply (Nat.cast_lt (α := ℝ)).mp
    calc
      (M 0:ℝ) < gain g * d 0 * M 0 :=
        lt_mul_of_one_lt_left (Nat.cast_pos.mpr (hM 0)) gm
      _ = gain g * (d 0 * M 0) := mul_assoc _ _ _
      _ ≤ d j * N j := h 0
      _ ≤ N j := mul_le_of_le_one_left (Nat.cast_nonneg _) (hd j).2
      _ ≤ (N 0:ℝ) := Nat.cast_le.mpr hN
  · intro i
    unfold price
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (pow_pos (gain_pos g) _), ← mul_pow,
      mul_comm _ (gain g)]
    exact pow_le_pow_left₀ (mul_nonneg (gain_pos g).le
      (mul_nonneg (hpos i).le (Nat.cast_nonneg _))) (h i) _

/-- Condition on the endpoint at each distance, with the credited gain
including the loss associated to the current trial. -/
def PairCredit {S : Type*} (E : Finset ℕ) (a : S → ℝ) (r : ℝ)
    (t : S → ℕ → S) (g : ℕ → ℕ) (N : ℕ → S → ℕ → ℕ) (d : ℕ → ℝ) : Prop :=
  ∀ s j, ∀ x ∈ E, ∀ y ∈ E, x < y →
    a s * r ^ j ≤ ((y-x : ℕ):ℝ) → ((y-x : ℕ):ℝ) < a s * r ^ (j+1) →
    (∀ i, gain (g j) * (d i * N x (t s j) i) ≤ d j * N x s j) ∨
    (∀ i, gain (g j) * (d i * N y (t s j) i) ≤ d j * N y s j)

theorem tenth_weight {S : Type*} (E : Finset ℕ) (a : S → ℝ) (r : ℝ)
    (t : S → ℕ → S) (C g : ℕ → ℕ) (N : ℕ → S → ℕ → ℕ) (d : ℕ → ℝ)
    (ha : ∀ s, 0 < a s) (hr : 1 < r)
    (hC : ∀ j, 0 < C j) (hb : ClassBudget g C)
    (ht : ∀ s j, a (t s j) ≤ C j * (a s * r ^ j))
    (hn : ∀ x ∈ E, ∀ s i, 0 < N x s i)
    (hc : ∀ x ∈ E, ∀ s i, N x s i ≤ N x s 0)
    (hd : ∀ i, 3/4 ≤ d i ∧ d i ≤ 1) (h1 : ∃ i, d i = 1)
    (hp : PairCredit E a r t g N d) (s₀ : S) (w : ℕ → ℝ)
    (hw : ∀ x ∈ E, 0 ≤ w x) (hinit : ∀ x ∈ E, w x * (N x s₀ 0 : ℝ)^10 ≤ 1) :
    (∑ x ∈ E, w x ≤ (⌈a s₀⌉₊:ℝ) * 100) ∧
    ((∀ x ∈ E, ∀ y ∈ E, x < y → a s₀ ≤ ((y-x : ℕ):ℝ)) → ∑ x ∈ E, w x ≤ 100) := by
  let R (x : ℕ) (s : S) := N x s 0
  let V (x : ℕ) (s : S) (j : ℕ) := (d j * N x s j)^10
  let L := Adaptive.edge a r
  let p j := price (g j)
  have pos : ∀ x ∈ E, ∀ s, 0 < R x s := fun x hx s => hn x hx s 0
  have val : ∀ x ∈ E, ∀ s, ∃ i, 1 ≤ V x s i := by
    intro x hx s
    obtain ⟨i, hi⟩ := h1
    refine ⟨i, ?_⟩
    simp only [V,hi,one_mul]
    exact one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt (hn x hx s i))
  have init : ∀ x ∈ E, ∀ i, w x * V x s₀ i ≤ 1 := by
    intro x hx i
    apply le_trans _ (hinit x hx)
    apply mul_le_mul_of_nonneg_left _ (hw x hx)
    exact pow_le_pow_left₀ (mul_nonneg (le_trans (by norm_num) (hd i).1) (Nat.cast_nonneg _))
      ((mul_le_of_le_one_left (Nat.cast_nonneg _) (hd i).2).trans
        (Nat.cast_le.mpr (hc x hx s₀ i))) _
  have pair : ∀ s j, ∀ x ∈ E, ∀ y ∈ E, x < y → L s j ≤ y-x → y-x < L s (j+1) →
      (R x (t s j) < R x s ∧ ∀ i, V x (t s j) i ≤ p j * V x s j) ∨
      (R y (t s j) < R y s ∧ ∀ i, V y (t s j) i ≤ p j * V y s j) := by
    intro s j x hx y hy hxy lo hi
    obtain ⟨lo',hi'⟩ := (Adaptive.edge_iff s j (y-x)).mp ⟨lo,hi⟩
    exact (hp s j x hx y hy hxy lo' hi').imp
      (credit_step _ _ _ _ _ (hn x hx _) (hc x hx _ _) hd)
      (credit_step _ _ _ _ _ (hn y hy _) (hc y hy _ _) hd)
  have reset : ∀ s j, L (t s j) 0 ≤ C j * L s j := fun s j => Adaptive.edge_reset (ht s j)
  constructor
  · have h := sum_all E L t C R V p w 100 (Adaptive.edge_pos ha r)
      (Adaptive.edge_mono ha hr) (Adaptive.edge_cover ha hr) hC reset pos val
      (fun _ => price_nonneg _) hw pair (by norm_num) (budget_sum hb) s₀ 1 zero_le_one init
    simpa only [L, Adaptive.edge_zero, mul_one] using h
  · intro hsep
    have h := sum_separated E L t C R V p w 100 (Adaptive.edge_pos ha r)
      (Adaptive.edge_mono ha hr) (Adaptive.edge_cover ha hr) hC reset pos val
      (fun _ => price_nonneg _) hw pair (by norm_num) (budget_sum hb) s₀ 1 zero_le_one init
      (fun x hx y hy lt => by
        rw [show L s₀ 0 = ⌈a s₀⌉₊ from Adaptive.edge_zero s₀, Nat.ceil_le]
        exact hsep x hx y hy lt)
    simpa only [mul_one] using h

end Ternary.Weighted
