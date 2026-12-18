import FirstTwo.Three

/-!
# Distinguishing the exceptional offsets

Refine the short rows without changing the universal proof. Four isolated
triples must be set aside to obtain offset 19, and one moving family to
obtain offset 18 when the middle index is at least 24.
-/

namespace FirstTwo

abbrev Rare (i j l : ℕ) : Prop :=
  (i = 11 ∧ j = 14 ∧ l = 19) ∨ (i = 13 ∧ j = 16 ∧ l = 34) ∨
  (i = 18 ∧ j = 21 ∧ l = 27) ∨ (i = 20 ∧ j = 23 ∧ l = 29)

abbrev Stable (i j l : ℕ) : Prop := 24 ≤ j ∧ i+3 = j ∧ l = j+6

def bound (j : ℕ) : ℕ := if j < 24 then 19 else 18

def Short (i j : ℕ) : Prop :=
  ∀ l, j ≤ l → (i = j → j = l → 2 ≤ i) → ¬ Rare i j l → ¬ Stable i j l →
    ∃ q ≤ j + bound j, digit (T i j l) q = 2

theorem short_of_row {i j c : ℕ} (hc : c ≤ bound j) (r : Row i j c) : Short i j := by
  intro l hl he _ _
  obtain ⟨q, _, hq, hw⟩ := r l hl he
  exact ⟨q, by omega, hw⟩

/-- At the distinguished gap z, omit that one entry, then use the usual tail test. -/
def skipTest (i j c z d : ℕ) : List ℕ → Bool
  | [] => false
  | b :: bs =>
    if d = z then test i j c (d+1) bs
    else
      decide (0 < b ∧ b ≤ c ∧ digit (residue (3 ^ (j+b+1)) i j (j+d)) (j+b) = 2) &&
        skipTest i j c z (d+1) bs

def SkipRow (i j c z : ℕ) : Prop :=
  ∀ l, j ≤ l → l ≠ j+z → ∃ q, j < q ∧ q ≤ j+c ∧ digit (T i j l) q = 2

theorem skip_sound {i j c z d l : ℕ} {bs : List ℕ} (hi : 2 ≤ i)
    (h : skipTest i j c z d bs = true) (hl : j+d ≤ l) (hne : l ≠ j+z) :
    ∃ q, j < q ∧ q ≤ j+c ∧ digit (T i j l) q = 2 := by
  induction bs generalizing d with
  | nil => contradiction
  | cons b bs ih =>
    rw [skipTest] at h
    by_cases hd : d = z
    · rw [if_pos hd] at h
      exact test_sound h (by omega) (fun _ _ => hi)
    rw [if_neg hd, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hb, hc, hx⟩, ht⟩ := h
    by_cases he : j+d = l
    · subst l
      exact ⟨j+b, by omega, by omega, (digit_mod le_rfl (residue_mod _ _ _ _).symm).trans hx⟩
    exact ih ht (by omega)

theorem skip_up {i j c z : ℕ} (hj : i ≤ j) (hc : j+c ≤ 2*i+1)
    (r : SkipRow i j c z) : SkipRow (i+1) (j+1) c z := by
  intro l hl he
  cases l with
  | zero => omega
  | succ l =>
    obtain ⟨q, hb, hq, hw⟩ := r l (by omega) (by omega)
    refine ⟨q+1, by omega, by omega, ?_⟩
    rw [T_shift hj (by omega : j ≤ l) (by omega : q ≤ 2*i+1)]
    exact hw

def ShortAcross (i j : ℕ) : Prop := ∀ n, Short i (j+n)

def ShortDiagonal (i j : ℕ) : Prop := ∀ n, Short (i+n) (j+n)

theorem short_across_end {i j : ℕ} (c : ℕ) (bs : List ℕ)
    (h : i < j ∧ Q i < 3 ^ (j+1) ∧ c ≤ 18 ∧ j+c ≤ 2*j+1 ∧ test i j c 0 bs = true) :
    ShortAcross i j := by
  obtain ⟨hi, hb, hc, hm, ht⟩ := h
  intro n
  apply short_of_row (c := c) (by unfold bound; split <;> omega)
  induction n with
  | zero => exact row_of_test ht
  | succ n ih =>
    have hbn : Q i < 3 ^ (j+n+1) :=
      lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
    exact row_right (j := j+n) (by omega) hbn (by omega) ih

theorem short_diagonal_end {i j : ℕ} (c : ℕ) (bs : List ℕ)
    (h : 2 ≤ i ∧ i ≤ j ∧ c ≤ 18 ∧ j+c ≤ 2*i+1 ∧ test i j c 0 bs = true) :
    ShortDiagonal i j := by
  obtain ⟨hi, hj, hc, hm, ht⟩ := h
  intro n
  apply short_of_row (c := c) (by unfold bound; split <;> omega)
  induction n with
  | zero => exact row_of_test ht
  | succ n ih =>
    exact row_up (i := i+n) (j := j+n) (by omega) (by omega) (by omega) ih

theorem short_across_next {i j : ℕ} (bs : List ℕ) (h : test i j (bound j) 0 bs = true)
    (tail : ShortAcross i (j+1)) : ShortAcross i j := by
  intro n
  cases n with
  | zero => exact short_of_row le_rfl (row_of_test h)
  | succ n => rw [show j+(n+1) = j+1+n by omega]; exact tail n

theorem short_diagonal_next {i j : ℕ} (bs : List ℕ) (h : test i j (bound j) 0 bs = true)
    (tail : ShortDiagonal (i+1) (j+1)) : ShortDiagonal i j := by
  intro n
  cases n with
  | zero => exact short_of_row le_rfl (row_of_test h)
  | succ n => rw [show i+(n+1) = i+1+n by omega, show j+(n+1) = j+1+n by omega]; exact tail n

theorem rare_next {i j : ℕ} (z : ℕ) (bs : List ℕ)
    (h : 2 ≤ i ∧ Rare i j (j+z) ∧ skipTest i j (bound j) z 0 bs = true)
    (tail : ShortDiagonal (i+1) (j+1)) : ShortDiagonal i j := by
  intro n
  cases n with
  | zero =>
    intro l hl _ hr _
    have hne : l ≠ j+z := fun hh => hr (hh.symm ▸ h.2.1)
    obtain ⟨q, _, hq, hw⟩ := skip_sound h.1 h.2.2 hl hne
    exact ⟨q, hq, hw⟩
  | succ n => rw [show i+(n+1) = i+1+n by omega, show j+(n+1) = j+1+n by omega]; exact tail n

theorem stable_end (bs : List ℕ) (h : skipTest 21 24 18 6 0 bs = true) :
    ShortDiagonal 21 24 := by
  have rows : ∀ n, SkipRow (21+n) (24+n) 18 6 := by
    intro n
    induction n with
    | zero => exact fun _ hl hne => skip_sound (by decide) h hl hne
    | succ n ih =>
      exact skip_up (i := 21+n) (j := 24+n) (by omega) (by omega) ih
  intro n l hl _ _ hs
  have hne : l ≠ 24+n+6 := fun he => hs ⟨by omega, by omega, he⟩
  obtain ⟨q, _, hq, hw⟩ := rows n l hl hne
  exact ⟨q, by unfold bound; split <;> omega, hw⟩

end FirstTwo
