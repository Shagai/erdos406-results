import Ones.Main

/-! A separate consumer of the four public theorems, with no dependency
on the names of internal predicates or on the certificate generator. -/
example : ∀ n L : Nat, n > 8 → (∀ j, j < 19 → (2^n / 3^j) % 3 ≠ 2) →
    2^n < 3^L → 56 ≤ ((List.range L).map (fun j => (2^n / 3^j) % 3)).sum :=
  Ones.prefix_sum

example : ∀ n : Nat, n > 8 → (∀ j, (2^n / 3^j) % 3 ≠ 2) →
    56 ≤ List.count 1 ((List.range (n+1)).map (fun j => (2^n / 3^j) % 3)) :=
  Ones.fifty_six_ones

example : ∀ n : Nat,
    ((∀ j, (2^n / 3^j) % 3 ≠ 2) ∧
    List.count 1 ((List.range (n+1)).map (fun j => (2^n / 3^j) % 3)) ≤ 55) ↔
    (n = 0 ∨ n = 2 ∨ n = 8) :=
  Ones.small_weight_iff

example : ∀ (n : Nat) (ts : List Nat), n > 8 → ts.Nodup →
    (ts.map fun i => 3^i).sum = 2^n → 56 ≤ ts.length :=
  Ones.distinct_powers
