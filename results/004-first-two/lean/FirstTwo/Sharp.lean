import FirstTwo.First
import FirstTwo.Period

/-!
# Sharp windows for all middle indices

Exactly four triples have a first two at j+20 or above. For each j ≥ 24
the maximum first position is j+19 and the maximizing pair is unique.
-/

namespace FirstTwo

theorem rare_of_high {i j l q : ℕ} (hij : i ≤ j) (hjl : j ≤ l)
    (hf : First (T i j l) q) (hq : j+20 ≤ q) : Rare i j l := by
  have hs : ¬ Stable i j l := by
    intro h
    have := first_unique hf (stable_of_indices h)
    omega
  by_contra hr
  obtain ⟨p, hp, hw⟩ := short hij l hjl (first_valid hf) hr hs
  apply hf.2 p _ hw
  unfold bound at hp
  split at hp <;> omega

theorem beyond {i j l q : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    (First (2 ^ (3 ^ i + 3 ^ j + 3 ^ l - 1)) q ∧ j+20 ≤ q) ↔
      (i = 11 ∧ j = 14 ∧ l = 19 ∧ q = 34) ∨
      (i = 13 ∧ j = 16 ∧ l = 34 ∧ q = 36) ∨
      (i = 18 ∧ j = 21 ∧ l = 27 ∧ q = 44) ∨
      (i = 20 ∧ j = 23 ∧ l = 29 ∧ q = 48) := by
  rw [← T_power]
  constructor
  · rintro ⟨hf, hq⟩
    rcases rare_of_high hij hjl hf hq with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact .inl ⟨rfl, rfl, rfl, first_unique hf first11⟩
    · exact .inr (.inl ⟨rfl, rfl, rfl, first_unique hf first13⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl, rfl, first_unique hf first18⟩))
    · exact .inr (.inr (.inr ⟨rfl, rfl, rfl, first_unique hf first20⟩))
  rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
  · exact ⟨first11, by decide⟩
  · exact ⟨first13, by decide⟩
  · exact ⟨first18, by decide⟩
  · exact ⟨first20, by decide⟩

theorem maximal {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) :
    First (2 ^ (3 ^ i + 3 ^ j + 3 ^ l - 1)) (j+25) ↔ i = 20 ∧ j = 23 ∧ l = 29 := by
  constructor
  · intro h
    have he := (beyond hij hjl).mp ⟨h, by omega⟩
    omega
  rintro ⟨rfl, rfl, rfl⟩
  exact extremal

theorem late_base {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) (hj : 24 ≤ j) :
    ∃ q ≤ j+19, (q = j+19 ↔ i+3 = j ∧ l = j+6) ∧
      First (2 ^ (3 ^ i + 3 ^ j + 3 ^ l - 1)) q := by
  rw [← T_power]
  by_cases hs : i+3 = j ∧ l = j+6
  · exact ⟨j+19, le_rfl, iff_of_true rfl hs, stable_of_indices ⟨hj, hs⟩⟩
  have hr : ¬ Rare i j l := by unfold Rare; omega
  obtain ⟨p, hp, hw⟩ := short hij l hjl (fun _ _ => by omega) hr (fun h => hs h.2)
  rw [bound, if_neg (by omega)] at hp
  obtain ⟨q, hq, hf⟩ := first_of_digit hw
  exact ⟨q, by omega, iff_of_false (by omega) hs, hf⟩

theorem late {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) (hj : 24 ≤ j) :
    ∃ q ≤ j+19, (q = j+19 ↔ i+3 = j ∧ l = j+6) ∧
      ∀ n : ℕ, n ≡ 3 ^ i + 3 ^ j + 3 ^ l - 1 [MOD 2 * 3 ^ (j+19)] →
        First (2 ^ n) q := by
  obtain ⟨q, hq, he, hf⟩ := late_base hij hjl hj
  exact ⟨q, hq, he, fun _ hn => first_exponent hn hq hf⟩

theorem late_attained {j n : ℕ} (hj : 24 ≤ j)
    (hn : n ≡ 3 ^ (j-3) + 3 ^ j + 3 ^ (j+6) - 1 [MOD 2 * 3 ^ (j+19)]) :
    First (2 ^ n) (j+19) := by
  apply first_exponent hn le_rfl
  rw [← T_power]
  exact stable_first hj

/-- No smaller constant works, even after discarding any fixed initial interval. -/
theorem late_minimal {c J : ℕ}
    (h : ∀ i j l : ℕ, 24 ≤ j → J ≤ j → i ≤ j → j ≤ l →
      ∃ q ≤ j+c, digit (2 ^ (3 ^ i + 3 ^ j + 3 ^ l - 1)) q = 2) : 19 ≤ c := by
  let j := J + 24
  have hj : 24 ≤ j := by dsimp only [j]; omega
  obtain ⟨q, hq, hw⟩ := h (j-3) j (j+6) hj (by dsimp only [j]; omega) (by omega) (by omega)
  by_contra hc
  rw [← T_power] at hw
  exact (stable_first hj).2 q (by omega) hw

/-- Decreasing the modulus exponent by one can lose even the entire 49-trit test. -/
theorem shortened :
    ∃ n : ℕ, n ≡ 3 ^ 20 + 3 ^ 23 + 3 ^ 29 - 1 [MOD 2 * 3 ^ 47] ∧
      ∀ q ≤ 48, digit (2 ^ n) q ≠ 2 := by
  let e := 3 ^ 20 + 3 ^ 23 + 3 ^ 29 - 1
  let p := 2 * 3 ^ 47
  refine ⟨e+p, by decide, ?_⟩
  have he : (2:ℕ) ^ e ≡ 187558174834321221390298 [MOD 3 ^ 49] := by
    unfold Nat.ModEq
    dsimp only [e]
    rw [extremal_residue]
    decide
  have hp : 2 ^ p ≡ 1 + 3 ^ 48 [MOD 3 ^ 49] := by
    have h := next_trit 47
    rw [pair_self] at h
    exact h
  intro q hq
  rw [pow_add (2:ℕ) e p, digit_mod hq (he.mul hp)]
  exact clear_sound (q := 49) (by decide) q (by omega)

end FirstTwo
