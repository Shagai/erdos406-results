import FirstTwo.ShortTable

/-! First occurrences and witnesses for the exceptional triples. -/

namespace FirstTwo

theorem short {i j : ℕ} (hij : i ≤ j) : Short i j := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hij
  by_cases hi : 4 ≤ i
  · by_cases ha : 5 ≤ a
    · intro l hl _ _ _
      exact ⟨i+5, by omega, (T_low (by omega : i+5 ≤ i+a) hl).trans (Q_first hi).1⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
    have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact short_diagonal0 n
    · rw [show 4+n+1 = 5+n by omega]; exact short_diagonal1 n
    · rw [show 4+n+2 = 6+n by omega]; exact short_diagonal2 n
    · rw [show 4+n+3 = 7+n by omega]; exact short_diagonal3 n
    · rw [show 4+n+4 = 8+n by omega]; exact short_diagonal4 n
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact short_across0 a
  · exact short_across1 a
  · exact short_across2 a
  · exact short_across3 a

theorem first_unique {x a b : ℕ} (ha : First x a) (hb : First x b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (hb.2 _ h ha.1).elim
  · exact h
  · exact (ha.2 _ h hb.1).elim

theorem first_of_digit {x q : ℕ} (h : digit x q = 2) : ∃ p ≤ q, First x p := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases he : ∃ a < q, digit x a = 2
    · obtain ⟨a, ha, hw⟩ := he
      obtain ⟨p, hp, hf⟩ := ih a ha hw
      exact ⟨p, hp.trans ha.le, hf⟩
    exact ⟨q, le_rfl, h, fun a ha hw => he ⟨a, ha, hw⟩⟩

theorem first_exponent {m n k q : ℕ} (h : m ≡ n [MOD 2 * 3 ^ k]) (hq : q ≤ k)
    (hn : First (2 ^ n) q) : First (2 ^ m) q := by
  refine ⟨(exponent_digits h hq).trans hn.1, ?_⟩
  intro a ha
  rw [exponent_digits h (ha.le.trans hq)]
  exact hn.2 a ha

theorem first_up {i j l q : ℕ} (hj : i ≤ j) (hl : j ≤ l) (hq : q ≤ 2*i+1)
    (h : First (T i j l) q) : First (T (i+1) (j+1) (l+1)) (q+1) := by
  refine ⟨(T_shift hj hl hq).trans h.1, ?_⟩
  intro a ha
  cases a with
  | zero =>
    rw [T_step, digit_mod (show 0 ≤ 2*i+2 by omega) (affine (T_unit hj hl))]
    unfold digit
    rw [pow_zero, Nat.div_one]
    omega
  | succ a =>
    rw [T_shift hj hl (by omega : a ≤ 2*i+1)]
    exact h.2 a (by omega)

theorem first_valid {i j l q : ℕ} (h : First (T i j l) q) :
    i = j → j = l → 2 ≤ i := by
  rintro rfl rfl
  rw [T_power] at h
  by_contra hi
  have he : i = 0 ∨ i = 1 := by omega
  rcases he with rfl | rfl
  · exact corners (t := 3^0 + 3^0 + 3^0) (by decide) q h.1
  · exact corners (t := 3^1 + 3^1 + 3^1) (by decide) q h.1

theorem first11 : First (T 11 14 19) 34 :=
  first_mod (residue_mod (3 ^ 35) 11 14 19).symm ⟨by decide, clear_sound (by decide)⟩

theorem first13 : First (T 13 16 34) 36 :=
  first_mod (residue_mod (3 ^ 37) 13 16 34).symm ⟨by decide, clear_sound (by decide)⟩

theorem first18 : First (T 18 21 27) 44 :=
  first_mod (residue_mod (3 ^ 45) 18 21 27).symm ⟨by decide, clear_sound (by decide)⟩

theorem first20 : First (T 20 23 29) 48 := by rw [T_power]; exact extremal

theorem stable_first {j : ℕ} (hj : 24 ≤ j) :
    First (T (j-3) j (j+6)) (j+19) := by
  induction j, hj using Nat.le_induction with
  | base =>
    exact first_mod (residue_mod (3 ^ 44) 21 24 30).symm ⟨by decide, clear_sound (by decide)⟩
  | succ j hj ih =>
    rw [show j+1-3 = j-3+1 by omega, show j+1+6 = j+6+1 by omega,
        show j+1+19 = j+19+1 by omega]
    exact first_up (by omega) (by omega) (by omega) ih

theorem stable_of_indices {i j l : ℕ} (hs : Stable i j l) : First (T i j l) (j+19) := by
  obtain ⟨hj, hi, hl⟩ := hs
  rw [show i = j-3 by omega, hl]
  exact stable_first hj

/-- The position is the first two throughout the residue class at that very position. -/
theorem three_first {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l)
    (h3 : 3 ^ i + 3 ^ j + 3 ^ l ≠ 3) (h9 : 3 ^ i + 3 ^ j + 3 ^ l ≠ 9) :
    ∃ q ≤ j+25, ∀ n : ℕ, n ≡ 3 ^ i + 3 ^ j + 3 ^ l - 1 [MOD 2 * 3 ^ q] →
      First (2 ^ n) q := by
  obtain ⟨p, hp, hw⟩ := three_base hij hjl h3 h9
  obtain ⟨q, hq, hf⟩ := first_of_digit hw
  exact ⟨q, hq.trans hp, fun _ hn => first_exponent hn le_rfl hf⟩

end FirstTwo
