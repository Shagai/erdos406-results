import BridgeBase
import Ones.Main

/-! The canonical Mathlib digits, with no padding. -/
namespace Ones
set_option autoImplicit false

theorem digits_sum (n : Nat) (hn : 8 < n)
    (low : ∀ i, i < 19 → 2^n / 3^i % 3 ≠ 2) :
    56 ≤ (Nat.digits 3 (2^n)).sum := by
  have bd : 2^n < 3^(Nat.digits 3 (2^n)).length := Nat.lt_base_pow_length_digits (by decide)
  rw [← word_eq_digits]
  exact prefix_sum n _ hn low bd

theorem digits_ones (n : Nat) (hn : 8 < n)
    (h : Nat.digits 3 (2^n) ⊆ [0,1]) :
    56 ≤ (Nat.digits 3 (2^n)).count 1 := by
  have bd : 2^n < 3^(Nat.digits 3 (2^n)).length := Nat.lt_base_pow_length_digits (by decide)
  rw [← word_eq_digits]
  exact ones_of_cover coverage hn ((clean_iff_digits _).mpr h) bd

theorem digits_iff (n : Nat) :
    (Nat.digits 3 (2^n) ⊆ [0,1] ∧ (Nat.digits 3 (2^n)).count 1 ≤ 55) ↔
      n = 0 ∨ n = 2 ∨ n = 8 := by
  constructor
  · rintro ⟨h,g⟩
    by_cases hn : 8 < n
    · have := digits_ones n hn h
      omega
    · exact clean_small (fun i _ => (clean_iff_digits _).mpr h i) (by omega)
  · rintro (rfl|rfl|rfl) <;> decide +kernel

end Ones
