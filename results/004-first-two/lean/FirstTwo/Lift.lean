import FirstTwo.Weight

/-!
# Explicit first trit beyond the exponent period

All positions are counted from zero. The affine rule holds even when n is odd.
-/

namespace FirstTwo

theorem next_digit (k n u : ℕ) :
    digit (2^(n+2*3^k*u)) (k+1) =
      (digit (2^n) (k+1) + 2^n%3 * u) % 3 := by
  have h := period_lift k u
  rw [pair_self, ← pow_mul] at h
  rw [pow_add, digit_mod (le_refl _) (h.mul_left (2^n))]
  unfold digit
  rw [mul_add, mul_one, show 2^n*(3^(k+1)*u)=3^(k+1)*(2^n*u) by ring,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
  exact ((Nat.mod_modEq _ _).add ((Nat.mod_modEq _ _).mul_right u)).symm

theorem exact_loss :
    digit (2^(3^20+3^23+3^29-1+2*3^47)) 48 = 0 := by
  let n := 3^20+3^23+3^29-1
  have he : 2^n%3=1 := by
    have h := exponent_digits (show n ≡ 0 [MOD 2 * 3^0] by decide) (le_refl 0)
    simpa only [digit, pow_zero, Nat.div_one] using h
  have hp := next_digit 47 n 1
  rw [mul_one, he, extremal.1] at hp
  exact hp

theorem shared_window {i j l d : ℕ} (hij : i ≤ j) (hjl : j ≤ l)
    (h3 : 3 ^ i + 3 ^ j + 3 ^ l ≠ 3) (h9 : 3 ^ i + 3 ^ j + 3 ^ l ≠ 9)
    (hd : j+25 ≤ d) :
    ∃ q ≤ j+25, ∀ n : ℕ, n ≡ 3 ^ i + 3 ^ j + 3 ^ l - 1 [MOD 2 * 3 ^ d] →
      First (2 ^ n) q := by
  obtain ⟨q,hq,h⟩ := three_first hij hjl h3 h9
  exact ⟨q,hq,fun n hn => h n (hn.of_dvd (mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (hq.trans hd))))⟩

end FirstTwo
