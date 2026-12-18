import FirstTwo.Shift

/-! The exponent period for the first k+1 trits is the least positive one. -/

namespace FirstTwo

theorem pair_self (k : ℕ) : pair k k = 2 ^ (2 * 3 ^ k) := by
  unfold pair
  rw [Q_twice, ← pow_add, two_mul]

theorem next_trit (k : ℕ) :
    pair k k ≡ 1 + 3 ^ (k+1) [MOD 3 ^ (k+2)] := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨w, he, hs⟩ := pair_expand (le_refl k)
    rw [he] at ih
    have hw : w ≡ 1 [MOD 3] := by
      apply Nat.ModEq.mul_left_cancel' (show (3:ℕ)^(k+1) ≠ 0 from
        (Nat.pow_pos (by decide)).ne')
      rw [mul_one, ← pow_succ]
      exact Nat.ModEq.add_left_cancel' 1 ih
    apply (hs.of_dvd (Nat.pow_dvd_pow 3 (by omega : k+1+2 ≤ 2*k+3))).trans
    have h := hw.mul_left' (3 ^ (k+1+1))
    rw [mul_one, ← pow_succ] at h
    exact h.add_left 1

theorem period_lift (k n : ℕ) :
    (pair k k) ^ n ≡ 1 + 3 ^ (k+1) * n [MOD 3 ^ (k+2)] := by
  induction n with
  | zero => rw [pow_zero, mul_zero, add_zero]
  | succ n ih =>
    have hd : 3 ^ (k+2) ∣ 3 ^ (k+1)*3 ^ (k+1)*n := by
      rw [← pow_add]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _
    rw [pow_succ]
    apply (ih.mul (next_trit k)).trans
    rw [show (1+3^(k+1)*n)*(1+3^(k+1)) =
        1+3^(k+1)*(n+1)+3^(k+1)*3^(k+1)*n by ring]
    exact (hd.modEq_zero_nat.add_left _).trans (by rw [add_zero])

theorem exponent_order (k n : ℕ) :
    2 ^ n ≡ 1 [MOD 3 ^ (k+1)] ↔ 2 * 3 ^ k ∣ n := by
  constructor
  · induction k with
    | zero =>
      intro h
      rw [pow_zero, mul_one, Nat.dvd_iff_mod_eq_zero]
      have he : 2 ^ (n%2) ≡ 1 [MOD 3] := (exponent_rem 0 n).symm.trans h
      by_contra hn
      rw [show n%2 = 1 by omega] at he
      exact (by decide : ¬ (2 ^ 1 ≡ 1 [MOD 3])) he
    | succ k ih =>
      intro h
      obtain ⟨a, ha⟩ := ih (h.of_dvd (Nat.pow_dvd_pow 3 (by omega)))
      rw [ha, pow_mul, ← pair_self] at h
      have hh := (period_lift k a).symm.trans h
      have hd : 3 ∣ a := by
        rw [← Nat.modEq_zero_iff_dvd]
        apply Nat.ModEq.mul_left_cancel' (show (3:ℕ)^(k+1) ≠ 0 from
          (Nat.pow_pos (by decide)).ne')
        rw [mul_zero, ← pow_succ]
        apply Nat.ModEq.add_left_cancel' 1
        rw [add_zero]
        exact hh
      obtain ⟨b, hb⟩ := hd
      exact ⟨b, by rw [ha, hb, pow_succ]; ring⟩
  · rintro ⟨a, rfl⟩
    rw [pow_mul]
    exact ((exponent_period k).pow a).trans (by rw [one_pow])

theorem least_period (k p : ℕ) :
    (∀ n : ℕ, 2 ^ (n+p) ≡ 2 ^ n [MOD 3 ^ (k+1)]) ↔ 2 * 3 ^ k ∣ p := by
  rw [← exponent_order]
  constructor
  · intro h
    simpa only [zero_add, pow_zero] using h 0
  intro h n
  rw [pow_add (2:ℕ) n p]
  exact (h.mul_left _).trans (by rw [mul_one])

end FirstTwo
