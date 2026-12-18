import FirstTwo.Lift

/-!
The quotient-and-remainder statements are about the ordinary digit list
of a natural number. In particular this bridge does not supply a leading
digit 2 when the requested index is beyond the end of the list.
-/

namespace FirstTwo

theorem digit_eq_two_iff (x q : ℕ) :
    digit x q = 2 ↔ (Nat.digits 3 x)[q]? = some 2 := by
  induction q generalizing x with
  | zero =>
    by_cases h : x = 0
    · simp [h, digit]
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) h]
    simp [digit]
  | succ q ih =>
    by_cases h : x = 0
    · simp [h, digit]
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) h]
    have hd : digit x (q+1) = digit (x/3) q := by
      unfold digit
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [hd, ih, List.getElem?_cons_succ]

theorem clean_iff (x : ℕ) :
    Nat.digits 3 x ⊆ [0,1] ↔ ∀ q, digit x q ≠ 2 := by
  constructor
  · intro hs q hq
    have ht := hs (List.mem_iff_getElem?.mpr ⟨q,(digit_eq_two_iff x q).mp hq⟩)
    simp at ht
  · intro h y hy
    have hl := Nat.digits_lt_base (by decide : 2 ≤ 3) hy
    obtain ⟨q,hq⟩ := List.mem_iff_getElem?.mp hy
    have hn : y ≠ 2 := fun he => h q ((digit_eq_two_iff x q).mpr (he ▸ hq))
    simp only [List.mem_cons, List.not_mem_nil]
    omega

/-- The first occurrence is one fixed list index for the whole progression. -/
theorem ordinary_window {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l)
    (h3 : 3^i + 3^j + 3^l ≠ 3) (h9 : 3^i + 3^j + 3^l ≠ 9) :
    ∃ q ≤ j + 25, ∀ n : ℕ, n ≡ 3^i + 3^j + 3^l - 1 [MOD 2 * 3^q] →
      (Nat.digits 3 (2^n))[q]? = some 2 ∧
      ∀ p < q, (Nat.digits 3 (2^n))[p]? ≠ some 2 := by
  obtain ⟨q,hq,h⟩ := three_first hij hjl h3 h9
  refine ⟨q,hq,fun n hn => ?_⟩
  obtain ⟨h2,hl⟩ := h n hn
  exact ⟨(digit_eq_two_iff _ _).mp h2,
    fun p hp e => hl p hp ((digit_eq_two_iff _ _).mpr e)⟩

/-- Direct expression in the digit language of Erdős problem 406. -/
theorem ordinary_classification (n : ℕ) (h : (Nat.digits 3 (n+1)).sum ≤ 4) :
    Nat.digits 3 (2^n) ⊆ [0,1] ↔ n = 0 ∨ n = 2 ∨ n = 8 :=
  (clean_iff _).trans (digit_sum_four h)

end FirstTwo
