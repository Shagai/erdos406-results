import Erdos406Lab.Pressure.Cost
import Erdos406Lab.Pressure.Offsets

/-! Strict-past tests. Their products along a word telescope at the boundary. -/

namespace Erdos406Lab.Pressure

open Finset Rate

noncomputable def tests (s : ℕ → ℤ) (A : Finset ℤ) (i : ℤ) (t : ℕ) : Bool :=
  decide (i - s (t+1) ∉ blocked A (offsets s (t+1)))

noncomputable def top (s : ℕ → ℤ) (k : ℕ) (x R : ℝ) (A : Finset ℤ) (i : ℤ) : ℝ :=
  if i ∈ A then x else num x R (tests s A i) k

noncomputable def weight (s : ℕ → ℤ) (k : ℕ) (x R : ℝ) (A : Finset ℤ) (i : ℤ) : ℝ :=
  top s k x R A i / den x R (tests s A i) k

variable {s : ℕ → ℤ} {k L U n : ℕ} {x y R : ℝ}

theorem tests_insert (hs : Sorted s k L U) (A : Finset ℤ) {i a : ℤ} (hia : i ≤ a)
    {t : ℕ} (ht : t ∈ range k) : tests s (insert a A) i t = tests s A i t := by
  unfold tests
  simp only [hs.past A i a hia (t+1) (mem_range.mp ht)]

theorem den_insert (hs : Sorted s k L U) (A : Finset ℤ) {i a : ℤ} (hia : i ≤ a) :
    den x R (tests s (insert a A) i) k = den x R (tests s A i) k := by
  apply prod_congr rfl
  intro t ht
  rw [tests_insert hs A hia ht]

theorem weight_insert (hs : Sorted s k L U) (A : Finset ℤ) {i a : ℤ} (hia : i < a) :
    weight s k x R (insert a A) i = weight s k x R A i := by
  have hn : num x R (tests s (insert a A) i) k = num x R (tests s A i) k := by
    unfold num
    congr 1
    apply prod_congr rfl
    intro t ht
    rw [tests_insert hs A hia.le ht]
  simp only [weight, den_insert hs A hia.le, top, hn, mem_insert, hia.ne, false_or]

theorem sum_weights (hs : Sorted s k L U) (h : Rate k x y R) (n p : ℕ) :
    (∑ A ∈ (sites n).powerset, ∏ i ∈ sites (n + p), weight s k x R A i) ≤
      R ^ n * (1 + y) ^ p := by
  have hi (A : Finset ℤ) :
      (∏ i ∈ sites (n+p), weight s k x R A i) =
        ∏ i ∈ range (n+p), weight s k x R A (i : ℤ) := by
    apply prod_image
    exact fun _ _ _ _ he => Int.ofNat_injective he
  simp_rw [hi]
  apply bound_tree (fun A i => weight s k x R A (i : ℤ)) R (1+y)
    h.pos.le (add_pos zero_lt_one h.y_pos).le
  · intro A i
    obtain ⟨hd, hn, _⟩ := h.branch_invariant (tests s A i) k
    exact div_nonneg (ite_nonneg h.x_pos.le hn.le) hd.le
  · intro A i j hij
    exact weight_insert hs A (by omega)
  · intro A i hi'
    simp only [weight, top, hi', ↓reduceIte, mem_insert_self, den_insert hs A le_rfl]
    exact h.branch_sum _
  · intro A i hi'
    simp only [weight, top, hi', ↓reduceIte]
    exact h.zero_branch _

theorem top_eq (s : ℕ → ℤ) (k : ℕ) (x R : ℝ) (A : Finset ℤ) (i : ℤ) :
    top s k x R A i = (if i ∈ A then x else 1) *
      ∏ j ∈ range (k+1), if i - s j ∉ blocked A (offsets s (j+1)) then cost x R j else 1 := by
  by_cases hi : i ∈ A
  · simp [top, next_free, hi]
  · have he : i - s 0 ∉ blocked A (offsets s 0) := by simp [blocked, offsets]
    rw [prod_range_succ']
    simp only [top, hi, ↓reduceIte, one_mul, next_free, not_false_eq_true, true_and,
      he, num, tests, decide_eq_true_eq]
    rw [mul_comm]

/-- Over the padded word, a denominator test omits offset j+1. A numerator
test includes its current offset. These cardinalities agree at every inner step. -/
theorem word_product (hs : Sorted s k L U) (h : Rate k x y R)
    {A : Finset ℤ} (ha : A ⊆ sites n) :
    (∏ i ∈ sites (n + (L+U)), weight s k x R A i) =
      x ^ A.card * (1+y) ^ (n + (L+U) - (blocked A (offsets s (k+1))).card) := by
  let N := n + (L+U)
  let term (j : ℕ) := cost x R j ^ (N - (blocked A (offsets s (j+1))).card)
  have hsub : A ⊆ sites N := by
    intro i hi
    have hm := mem_sites.mp (ha hi)
    rw [mem_sites]
    change 0 ≤ i ∧ i < ((n+(L+U) : ℕ) : ℤ)
    omega
  have hpow : (∏ i ∈ sites N, if i ∈ A then x else 1) = x ^ A.card := by
    rw [prod_ite_mem, inter_eq_right.mpr hsub, prod_const]
  have hd : (∏ i ∈ sites N, den x R (tests s A i) k) = ∏ j ∈ range k, term j := by
    simp only [den, tests, decide_eq_true_eq]
    rw [prod_comm]
    apply prod_congr rfl
    intro j hj
    exact hs.prod_free ha _ (j+1) (j+1) (mem_range.mp hj) (by omega)
  have hn : (∏ i ∈ sites N, top s k x R A i) =
      x ^ A.card * ∏ j ∈ range (k+1), term j := by
    simp_rw [top_eq]
    rw [prod_mul_distrib, hpow, prod_comm]
    congr 1
    apply prod_congr rfl
    intro j hj
    exact hs.prod_free ha _ j (j+1) (Nat.le_of_lt_succ (mem_range.mp hj)) le_rfl
  have hp : 0 < ∏ j ∈ range k, term j := by
    exact prod_pos (fun j _ => pow_pos (h.cost_pos j) _)
  have hk : term k = (1+y) ^ (N - (blocked A (offsets s (k+1))).card) := by
    change cost x R k ^ (N - (blocked A (offsets s (k+1))).card) = _
    rw [h.cost_last]
  unfold weight
  rw [prod_div_distrib, hd, hn, prod_range_succ, hk, div_eq_iff hp.ne']
  ring

end Erdos406Lab.Pressure
