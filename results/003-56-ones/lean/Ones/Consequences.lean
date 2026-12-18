import Ones.Cover

/-! The ordinary digit sum, the count of ones, and sums of distinct
powers of three. Coverage is discharged in Main by the generated proof. -/
namespace Ones
set_option autoImplicit false
noncomputable section

theorem sum_word (x L : Nat) : (word x L).sum = s3 x L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    unfold word at *
    rw [List.range_succ, List.map_append, List.sum_append_nat, ih, s3_cons,
      Nat.add_comm, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero]

theorem prefix_of_cover (cover : Interval 0 H) {n L : Nat} (hn : 8 < n)
    (low : Clean (2^n) 19) (hL : 2^n < 3^L) : 56 ≤ s3 (2^n) L := by
  have large : 31 ≤ n := by
    by_cases lt : n < 31
    · have := clean_small low lt
      omega
    · omega
  have even : 2^n % 2 = 0 := by
    obtain ⟨m,he⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
    rw [he, Nat.pow_add, Nat.pow_one, Nat.mul_mod_right]
  have hp := s3_parity (2^n) L
  rw [Nat.div_eq_of_lt hL, Nat.add_zero, even] at hp
  by_cases h : 56 ≤ s3 (2^n) L
  · exact h
  · have scarce : s3 (2^n) (n+1) ≤ 54 := by rw [s3_width (fits n) hL]; omega
    exact False.elim (no_counter cover n ⟨large,low,scarce⟩)

theorem ones_of_cover (cover : Interval 0 H) {n L : Nat} (hn : 8 < n)
    (clean : ∀ i, digit (2^n) i ≠ 2) (hL : 2^n < 3^L) :
    56 ≤ (word (2^n) L).count 1 := by
  rw [clean_count (fun i _ => clean i)]
  exact prefix_of_cover cover hn (fun i _ => clean i) hL

theorem first_three {n : Nat} (hn : n = 0 ∨ n = 2 ∨ n = 8) :
    (∀ i, digit (2^n) i ≠ 2) ∧ (word (2^n) (n+1)).count 1 ≤ 55 := by
  have h : cleanBool (2^n) 19 = true ∧ (word (2^n) (n+1)).count 1 ≤ 55 := by
    rcases hn with rfl|rfl|rfl <;> decide +kernel
  refine ⟨fun i => ?_,h.2⟩
  by_cases hi : i < 19
  · exact (cleanBool_iff _ _).mp h.1 i hi
  · have e : 2^n < 3^19 := by rcases hn with rfl|rfl|rfl <;> decide
    rw [digit_zero (Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) (by omega)))]
    decide

theorem classify_of_cover (cover : Interval 0 H) (n : Nat) :
    ((∀ i, digit (2^n) i ≠ 2) ∧ (word (2^n) (n+1)).count 1 ≤ 55) ↔
      n = 0 ∨ n = 2 ∨ n = 8 := by
  refine ⟨?_,first_three⟩
  rintro ⟨h,g⟩
  by_cases hn : 8 < n
  · have := ones_of_cover cover hn h (fits n)
    omega
  · exact clean_small (fun i _ => h i) (by omega)

/- Direct bridge to the distinct-summand problem. No sorting is required. -/
def powerSum (xs : List Nat) := (xs.map fun t => 3^t).sum

theorem digit_put {x t : Nat} (zero : digit x t = 0) (i : Nat) :
    digit (3^t+x) i = if i = t then 1 else digit x i := by
  by_cases h : i = t
  · subst i
    rw [if_pos rfl, digit, Nat.add_div_left _ (Nat.pow_pos (by decide))]
    unfold digit at zero
    omega
  rw [if_neg h]
  by_cases lt : i < t
  · rw [← low_digit _ i t lt, Nat.add_mod_left, low_digit x i t lt]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ i by omega)
  have e : (3^t+x) / 3^(t+1) = x / 3^(t+1) := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      Nat.add_div_left _ (Nat.pow_pos (by decide))]
    unfold digit at zero
    omega
  rw [← digit_shift, ← digit_shift x, e]

theorem distinct_digits {xs : List Nat} (hx : xs.Nodup) (i : Nat) :
    digit (powerSum xs) i = if i ∈ xs then 1 else 0 := by
  induction xs generalizing i with
  | nil => simp [powerSum,digit]
  | cons t xs ih =>
    obtain ⟨ht,hx⟩ := List.nodup_cons.mp hx
    have h0 : digit (powerSum xs) t = 0 := by rw [ih hx t, if_neg ht]
    change digit (3^t + powerSum xs) i = _
    rw [digit_put h0, ih hx i]
    by_cases hi : i = t <;> simp [hi]

theorem s3_put {x t : Nat} (zero : digit x t = 0) (L : Nat) :
    s3 (3^t+x) L ≤ 1 + s3 x L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    rw [s3_cons, s3_cons, digit_put zero]
    by_cases h : L = t
    · subst L
      rw [if_pos rfl, zero, Nat.zero_add, ← s3_low (3^t+x) t, Nat.add_mod_left,s3_low]
      exact Nat.le_refl _
    · rw [if_neg h]
      omega

theorem distinct_sum {xs : List Nat} (hx : xs.Nodup) (L : Nat) :
    s3 (powerSum xs) L ≤ xs.length := by
  induction xs with
  | nil =>
    have h : 0 < 3^0 := by decide
    exact Nat.le_of_eq (s3_extend h (Nat.zero_le L))
  | cons t xs ih =>
    obtain ⟨ht,hx⟩ := List.nodup_cons.mp hx
    have h0 : digit (powerSum xs) t = 0 := by rw [distinct_digits hx, if_neg ht]
    rw [List.length_cons, Nat.add_comm]
    exact Nat.le_trans (s3_put h0 L) (Nat.add_le_add_left (ih hx) 1)

theorem summands_of_cover (cover : Interval 0 H) {n : Nat} {xs : List Nat} (hn : 8 < n)
    (hx : xs.Nodup) (e : powerSum xs = 2^n) : 56 ≤ xs.length := by
  have h : Clean (2^n) 19 := by
    intro i _
    rw [← e, distinct_digits hx]
    split <;> decide
  have g := prefix_of_cover cover hn h (fits n)
  rw [← e] at g
  exact Nat.le_trans g (distinct_sum hx _)

end
end Ones
