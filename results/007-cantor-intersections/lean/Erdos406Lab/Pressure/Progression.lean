import Erdos406Lab.Pressure.Pairs

/-! Equality of the two-branch sum for arithmetic progressions yields
a matching lower bound up to a factor independent of the length. -/

namespace Erdos406Lab.Pressure

open Finset Rate

/-- The first k+1 offsets form an arithmetic progression. -/
def Progression (s : ℕ → ℤ) (k : ℕ) : Prop :=
  ∃ b q : ℤ, ∀ j ≤ k, s j = b + q * (j : ℤ)

theorem tests_initial {s : ℕ → ℤ} {k : ℕ} (h : Progression s k)
    (A : Finset ℤ) (i : ℤ) (t j : ℕ) (ht : t < j) (hj : j < k) :
    tests s A i j = true → tests s A i t = true := by
  obtain ⟨b, q, hs⟩ := h
  simp only [tests, decide_eq_true_eq]
  intro h1 h2
  obtain ⟨a, ha, w, hw, he⟩ := mem_blocked.mp h2
  obtain ⟨l, hl, rfl⟩ := mem_offsets.mp hw
  have hlt : l+(j-t) ≤ j := by omega
  apply h1
  apply mem_blocked.mpr
  refine ⟨a, ha, s (l+(j-t)), mem_offsets.mpr ⟨_, by omega, rfl⟩, ?_⟩
  rw [hs l (by omega), hs (t+1) (by omega)] at he
  rw [hs _ (by omega), hs _ hj, Nat.cast_add, Nat.cast_sub ht.le]
  simp only [Nat.cast_succ] at he ⊢
  linarith only [he]

variable {x y R : ℝ} {k : ℕ}

theorem Rate.den_le_num (h : Rate k x y R) (b : ℕ → Bool) (j : ℕ) :
    den x R b j ≤ num x R b j := by
  induction j with
  | zero => simpa [den, num] using (h.cost_gt 0).le
  | succ j ih =>
    have hd := (h.branch_invariant b j).1
    simp only [den, num, prod_range_succ, ← mul_assoc]
    cases b j
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      exact ih
    · simp only [↓reduceIte]
      exact mul_le_mul ih (h.cost_step j).le (h.cost_pos _).le (hd.le.trans ih)

theorem Rate.num_full (x R : ℝ) (b : ℕ → Bool) (j : ℕ) (hb : ∀ t < j, b t = true) :
    num x R b j = cost x R j * den x R b j := by
  induction j with
  | zero => simp [den, num]
  | succ j ih =>
    have hstep := ih (fun t ht => hb t (by omega))
    simp only [num, den, prod_range_succ, hb _ (lt_add_one j), ↓reduceIte, ← mul_assoc]
    change num x R b j * cost x R (j+1) = cost x R (j+1) * den x R b j * cost x R j
    rw [hstep]
    ring

theorem Rate.exact_sum (h : Rate k x y R) (b : ℕ → Bool)
    (hb : ∀ t j, t < j → j < k → b j = true → b t = true) :
    num x R b k / den x R b k + x / den x R b k = R := by
  rw [← add_div, div_eq_iff (h.branch_invariant b k).1.ne']
  suffices hh : ∀ j ≤ k, num x R b j + x = R * den x R b j from hh _ le_rfl
  intro j hj
  induction j with
  | zero =>
    simp only [num, den, range_zero, prod_empty, mul_one, h.cost_zero, sub_add_cancel]
  | succ j ih =>
    have he := ih (by omega)
    simp only [den, num, prod_range_succ, ← mul_assoc]
    cases hbj : b j
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      exact he
    · have hu := num_full x R b j (fun t ht => hb t j ht hj hbj)
      have hm := congrArg (fun a => a * den x R b j) (h.cost_rec j)
      dsimp only at hm
      simp only [↓reduceIte]
      change num x R b j * cost x R (j+1) + x = R * den x R b j * cost x R j
      rw [hu] at he ⊢
      linarith only [he, hm]

variable {s : ℕ → ℤ} {L U : ℕ}

theorem prefix_sum (hs : Sorted s k L U) (hp : Progression s k) (h : Rate k x y R)
    (n : ℕ) :
    (∑ A ∈ (sites n).powerset, ∏ i ∈ range n, weight s k x R A (i : ℤ)) = R ^ n := by
  induction n with
  | zero => simp [sites]
  | succ n ih =>
    rw [sum_fork, pow_succ, ← ih, sum_mul]
    refine sum_congr rfl ?_
    intro A hA
    have hn : (n : ℤ) ∉ A := fun ha =>
      lt_irrefl _ (mem_sites.mp (mem_powerset.mp hA ha)).2
    have he : (∏ i ∈ range n, weight s k x R (insert (n : ℤ) A) (i : ℤ)) =
        ∏ i ∈ range n, weight s k x R A (i : ℤ) := by
      apply prod_congr rfl
      intro i hi
      have := mem_range.mp hi
      exact weight_insert hs A (by omega)
    rw [prod_range_succ, prod_range_succ, he, ← mul_add]
    congr 1
    simp only [weight, top, hn, ↓reduceIte, mem_insert_self, den_insert hs A le_rfl]
    exact h.exact_sum _ (tests_initial hp A n)

theorem prefix_le (hs : Sorted s k L U) (h : Rate k x y R)
    {n : ℕ} {A : Finset ℤ} (ha : A ⊆ sites n) :
    (∏ i ∈ range n, weight s k x R A (i : ℤ)) ≤
      x ^ A.card * (1+y) ^ (n + (L+U) - (blocked A (offsets s (k+1))).card) := by
  rw [← word_product hs h ha, sites, prod_image, prod_range_add]
  · apply le_mul_of_one_le_right
    · apply prod_nonneg
      intro i _
      obtain ⟨hd, hn, _⟩ := h.branch_invariant (tests s A i) k
      exact div_nonneg (ite_nonneg h.x_pos.le hn.le) hd.le
    · have he : (1 : ℝ) ≤ ∏ _j ∈ range (L+U), (1 : ℝ) := by simp
      refine he.trans (prod_le_prod (fun _ _ => zero_le_one) ?_)
      intro j _
      have hn : ((n+j : ℕ) : ℤ) ∉ A := by
        intro ha'
        have := (mem_sites.mp (ha ha')).2
        omega
      simp only [weight, top, hn, ↓reduceIte]
      exact (one_le_div (h.branch_invariant _ k).1).mpr (h.den_le_num _ k)
  · exact fun _ _ _ _ he => Int.ofNat_injective he

/-- Same exponential rate for every arithmetic progression of k+1 offsets.
The missing endpoints change the lower bound by at most a fixed factor. -/
theorem progression_lower (hs : Sorted s k L U) (hp : Progression s k)
    (h : Rate k x y R) (n : ℕ) :
    R ^ n ≤ pairs (sites n) (offsets s (k+1)) x y * (1+y) ^ (L+U) := by
  rw [← prefix_sum hs hp h n, pairs_sum, sum_mul]
  apply sum_le_sum
  intro A hA
  refine le_trans (prefix_le hs h (mem_powerset.mp hA)) ?_
  rw [mul_assoc, ← pow_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg h.x_pos.le _)
  apply pow_le_pow_right (le_add_of_nonneg_right h.y_pos.le)
  have hu := card_sdiff_add_card (sites n) (blocked A (offsets s (k+1)))
  have hc := card_le_card (subset_union_left :
    sites n ⊆ sites n ∪ blocked A (offsets s (k+1)))
  rw [card_sites] at hc
  omega

end Erdos406Lab.Pressure
