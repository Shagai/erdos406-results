import FirstTwo.Table

/-!
# A sharp obstruction from three summands in the exponent plus one

The bound concerns the ordinary ternary expansion of two raised to a
natural exponent, with position zero the units. No restriction to distinct
summands is imposed. The position is chosen before the exponent varies
over the progression.
-/

namespace FirstTwo

theorem good {i j : ℕ} (hij : i ≤ j) : Good i j := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hij
  by_cases hi : 4 ≤ i
  · by_cases ha : 5 ≤ a
    · intro l hl _
      exact ⟨i+5, by omega, (T_low (by omega : i+5 ≤ i+a) hl).trans (Q_first hi).1⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
    have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact diagonal0 n
    · rw [show 4+n+1 = 5+n by omega]; exact diagonal1 n
    · rw [show 4+n+2 = 6+n by omega]; exact diagonal2 n
    · rw [show 4+n+3 = 7+n by omega]; exact diagonal3 n
    · rw [show 4+n+4 = 8+n by omega]; exact diagonal4 n
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact across0 a
  · exact across1 a
  · exact across2 a
  · exact across3 a

theorem corners {t : ℕ} (h : t = 1 ∨ t = 3 ∨ t = 9) :
    ∀ q : ℕ, digit (2 ^ (t-1)) q ≠ 2 := by
  have he : (2:ℕ) ^ (t-1) < 3 ^ 6 ∧ clear (2 ^ (t-1)) 6 = true := by
    rcases h with rfl | rfl | rfl <;> decide
  intro q
  by_cases hq : q < 6
  · exact clear_sound he.2 q hq
  have hl := lt_of_lt_of_le he.1 (Nat.pow_le_pow_right (by decide) (by omega : 6 ≤ q))
  unfold digit
  rw [Nat.div_eq_of_lt hl]
  decide

theorem single3 : First (Q 3) 10 := ⟨by decide, clear_sound (by decide)⟩

/-- The ordinary power, including all repeated-index cases except the two clean ones. -/
theorem three_base {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l)
    (h3 : 3 ^ i + 3 ^ j + 3 ^ l ≠ 3) (h9 : 3 ^ i + 3 ^ j + 3 ^ l ≠ 9) :
    ∃ q ≤ j+25, digit (2 ^ (3 ^ i + 3 ^ j + 3 ^ l - 1)) q = 2 := by
  rw [← T_power]
  apply good hij l hjl
  rintro rfl rfl
  by_contra hi
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl | rfl
  · exact h3 (by decide)
  · exact h9 (by decide)

/-- A single position works for every exponent in the stated residue class. -/
theorem three {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l)
    (h3 : 3 ^ i + 3 ^ j + 3 ^ l ≠ 3) (h9 : 3 ^ i + 3 ^ j + 3 ^ l ≠ 9) :
    ∃ q ≤ j+25, ∀ n : ℕ, n ≡ 3 ^ i + 3 ^ j + 3 ^ l - 1 [MOD 2 * 3 ^ (j+25)] →
      digit (2 ^ n) q = 2 := by
  obtain ⟨q, hq, h⟩ := three_base hij hjl h3 h9
  exact ⟨q, hq, fun _ hn => (exponent_digits hn hq).trans h⟩

/-- In particular the progression with 64 extra places is covered. -/
theorem three64 {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l)
    (h3 : 3 ^ i + 3 ^ j + 3 ^ l ≠ 3) (h9 : 3 ^ i + 3 ^ j + 3 ^ l ≠ 9) :
    ∃ q ≤ j+64, ∀ n : ℕ, n ≡ 3 ^ i + 3 ^ j + 3 ^ l - 1 [MOD 2 * 3 ^ (j+64)] →
      digit (2 ^ n) q = 2 := by
  obtain ⟨q, hq, h⟩ := three_base hij hjl h3 h9
  have hk : q ≤ j+64 := by omega
  exact ⟨q, hk, fun _ hn => (exponent_digits hn hk).trans h⟩

theorem extremal_residue :
    (2 : ℕ) ^ (3 ^ 20 + 3 ^ 23 + 3 ^ 29 - 1) % 3 ^ 49 = 187558174834321221390298 := by
  rw [← T_power]
  exact Nat.mod_eq_of_modEq
    ((residue_mod (3 ^ 49) 20 23 29).symm.trans
      (by decide : residue (3 ^ 49) 20 23 29 ≡ 187558174834321221390298 [MOD 3 ^ 49]))
    (by decide)

theorem extremal : First (2 ^ (3 ^ 20 + 3 ^ 23 + 3 ^ 29 - 1)) 48 := by
  have h : (2:ℕ) ^ (3 ^ 20 + 3 ^ 23 + 3 ^ 29 - 1) ≡ 187558174834321221390298 [MOD 3 ^ 49] := by
    unfold Nat.ModEq
    rw [extremal_residue]
    decide
  exact first_mod h ⟨by decide, clear_sound (by decide)⟩

theorem minimal {c : ℕ}
    (h : ∀ i j l : ℕ, i ≤ j → j ≤ l →
      3 ^ i + 3 ^ j + 3 ^ l ≠ 3 → 3 ^ i + 3 ^ j + 3 ^ l ≠ 9 →
      ∃ q ≤ j+c, digit (2 ^ (3 ^ i + 3 ^ j + 3 ^ l - 1)) q = 2) : 25 ≤ c := by
  obtain ⟨q, hq, hw⟩ := h 20 23 29 (by decide) (by decide) (by decide) (by decide)
  by_contra hc
  exact extremal.2 q (by omega) hw

theorem minimal_progression {c : ℕ}
    (h : ∀ i j l : ℕ, i ≤ j → j ≤ l →
      3 ^ i + 3 ^ j + 3 ^ l ≠ 3 → 3 ^ i + 3 ^ j + 3 ^ l ≠ 9 →
      ∃ q ≤ j+c, ∀ n : ℕ, n ≡ 3 ^ i + 3 ^ j + 3 ^ l - 1 [MOD 2 * 3 ^ (j+c)] →
        digit (2 ^ n) q = 2) : 25 ≤ c := by
  apply minimal
  intro i j l hij hjl h3 h9
  obtain ⟨q, hq, hw⟩ := h i j l hij hjl h3 h9
  exact ⟨q, hq, hw _ Nat.ModEq.rfl⟩

end FirstTwo
