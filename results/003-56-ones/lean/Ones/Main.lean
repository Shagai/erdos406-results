import Ones.Consequences
import OnesRun.Root

/-! Public theorem statements. No hypothesis about a computation,
period, file, or witness appears in these statements. -/
namespace Ones
set_option autoImplicit false

/-- Every low-19 clean power after 2^8 has ordinary ternary digit sum
at least 56. The width L can include arbitrarily many leading zeros. -/
theorem prefix_sum (n L : Nat) (hn : 8 < n)
    (low : ∀ i, i < 19 → 2^n / 3^i % 3 ≠ 2) (hL : 2^n < 3^L) :
    56 ≤ ((List.range L).map (fun i => 2^n / 3^i % 3)).sum := by
  change 56 ≤ (word (2^n) L).sum
  rw [sum_word]
  exact prefix_of_cover coverage hn low hL

/-- Any further solution of Erdős 406 contains at least 56 ones.
The bound n+1 includes all ternary digits of 2^n. -/
theorem fifty_six_ones (n : Nat) (hn : 8 < n) (clean : ∀ i, 2^n / 3^i % 3 ≠ 2) :
    56 ≤ ((List.range (n+1)).map (fun i => 2^n / 3^i % 3)).count 1 :=
  ones_of_cover coverage hn clean (fits n)

/-- Exact small-weight classification, including n = 0. -/
theorem small_weight_iff (n : Nat) :
    ((∀ i, 2^n / 3^i % 3 ≠ 2) ∧
      ((List.range (n+1)).map (fun i => 2^n / 3^i % 3)).count 1 ≤ 55) ↔
      n = 0 ∨ n = 2 ∨ n = 8 :=
  classify_of_cover coverage n

/-- The distinct-summand formulation. The list need not be ordered. -/
theorem distinct_powers (n : Nat) (xs : List Nat) (hn : 8 < n) (hx : xs.Nodup)
    (he : (xs.map (fun t => 3^t)).sum = 2^n) : 56 ≤ xs.length :=
  summands_of_cover coverage hn hx he

end Ones
