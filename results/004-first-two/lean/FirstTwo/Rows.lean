import FirstTwo.Shift

/-!
# Certificates for triples of powers of three

A row lists offsets b from the middle index j, with one entry at each
successive d = l-j. A zero can only skip one of the two excluded triples.
A positive entry must point to an actual two. Once b ≤ d, that position is
independent of all further choices of the last index.
-/

namespace FirstTwo

def qResidue (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => 4 * (qResidue m i)^3 % m

def residue (m i j l : ℕ) : ℕ :=
  qResidue m i * (2 * qResidue m j * (2 * qResidue m l)) % m

theorem qResidue_mod (m i : ℕ) : qResidue m i ≡ Q i [MOD m] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [qResidue, Q_step]
    exact (Nat.mod_modEq _ _).trans ((ih.pow 3).mul_left 4)

theorem residue_mod (m i j l : ℕ) : residue m i j l ≡ T i j l [MOD m] :=
  (Nat.mod_modEq _ _).trans
    ((qResidue_mod m i).mul (((qResidue_mod m j).mul_left 2).mul
      ((qResidue_mod m l).mul_left 2)))

def test (i j c d : ℕ) : List ℕ → Bool
  | [] => false
  | b :: bs =>
    if b = 0 then
      decide (i = j ∧ j ≤ 1 ∧ d = 0) && test i j c (d+1) bs
    else
      decide (b ≤ c ∧ digit (residue (3 ^ (j+b+1)) i j (j+d)) (j+b) = 2) &&
        (decide (b ≤ d) || test i j c (d+1) bs)

/-- A row additionally locates the position strictly above j, for later shifting. -/
def Row (i j c : ℕ) : Prop :=
  ∀ l, j ≤ l → (i = j → j = l → 2 ≤ i) →
    ∃ q, j < q ∧ q ≤ j+c ∧ digit (T i j l) q = 2

theorem test_sound {i j c d l : ℕ} {bs : List ℕ} (h : test i j c d bs = true)
    (hl : j+d ≤ l) (he : i = j → j = l → 2 ≤ i) :
    ∃ q, j < q ∧ q ≤ j+c ∧ digit (T i j l) q = 2 := by
  induction bs generalizing d with
  | nil => contradiction
  | cons b bs ih =>
    rw [test] at h
    by_cases hz : b = 0
    · rw [if_pos hz, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hij, hj, hd⟩, hh⟩ := h
      have hne : j ≠ l := fun hjl => by have := he hij hjl; omega
      exact ih hh (by omega)
    rw [if_neg hz, Bool.and_eq_true, decide_eq_true_eq,
        Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc, hq⟩, hb⟩ := h
    have hx : digit (T i j (j+d)) (j+b) = 2 :=
      (digit_mod le_rfl (residue_mod _ _ _ _).symm).trans hq
    rcases hb with hbd | hh
    · refine ⟨j+b, by omega, by omega, ?_⟩
      exact (T_tail (by omega : j+b ≤ l) (by omega : j+b ≤ j+d)).trans hx
    by_cases hm : j+d = l
    · subst l
      exact ⟨j+b, by omega, by omega, hx⟩
    exact ih hh (by omega)

theorem row_of_test {i j c : ℕ} {bs : List ℕ} (h : test i j c 0 bs = true) :
    Row i j c := fun _ hl he => test_sound h hl he

def Good (i j : ℕ) : Prop :=
  ∀ l, j ≤ l → (i = j → j = l → 2 ≤ i) → ∃ q ≤ j+25, digit (T i j l) q = 2

theorem row_good {i j c : ℕ} (hc : c ≤ 25) (r : Row i j c) : Good i j := by
  intro l hl he
  obtain ⟨q, _, hq, hw⟩ := r l hl he
  exact ⟨q, by omega, hw⟩

theorem row_up {i j c : ℕ} (hi : 2 ≤ i) (hj : i ≤ j) (hc : j+c ≤ 2*i+1)
    (r : Row i j c) : Row (i+1) (j+1) c := by
  intro l hl _
  cases l with
  | zero => omega
  | succ l =>
    obtain ⟨q, hb, hq, hw⟩ := r l (by omega) (fun _ _ => hi)
    refine ⟨q+1, by omega, by omega, ?_⟩
    rw [T_shift hj (by omega : j ≤ l) (by omega : q ≤ 2*i+1)]
    exact hw

theorem row_right {i j c : ℕ} (hi : i < j) (hb : Q i < 3 ^ (j+1))
    (hc : j+c ≤ 2*j+1) (r : Row i j c) : Row i (j+1) c := by
  intro l hl _
  cases l with
  | zero => omega
  | succ l =>
    obtain ⟨q, hj, hq, hw⟩ := r l (by omega) (fun hij _ => by omega)
    refine ⟨q+1, by omega, by omega, ?_⟩
    rw [T_fixed_shift hb (by omega : j ≤ l) hj (by omega : q ≤ 2*j+1)]
    exact hw

def Diagonal (i j : ℕ) : Prop := ∀ n, Good (i+n) (j+n)

def Across (i j : ℕ) : Prop := ∀ n, Good i (j+n)

theorem diagonal_end {i j : ℕ} (c : ℕ) (bs : List ℕ)
    (h : 2 ≤ i ∧ i ≤ j ∧ c ≤ 25 ∧ j+c ≤ 2*i+1 ∧ test i j c 0 bs = true) :
    Diagonal i j := by
  obtain ⟨hi, hj, hc, hm, ht⟩ := h
  intro n
  apply row_good hc
  induction n with
  | zero => exact row_of_test ht
  | succ n ih =>
    exact row_up (i := i+n) (j := j+n) (by omega) (by omega) (by omega) ih

theorem across_end {i j : ℕ} (c : ℕ) (bs : List ℕ)
    (h : i < j ∧ Q i < 3 ^ (j+1) ∧ c ≤ 25 ∧ j+c ≤ 2*j+1 ∧ test i j c 0 bs = true) :
    Across i j := by
  obtain ⟨hi, hb, hc, hm, ht⟩ := h
  intro n
  apply row_good hc
  induction n with
  | zero => exact row_of_test ht
  | succ n ih =>
    have hbn : Q i < 3 ^ (j+n+1) :=
      lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
    exact row_right (j := j+n) (by omega) hbn (by omega) ih

theorem diagonal_next {i j : ℕ} (bs : List ℕ) (h : test i j 25 0 bs = true)
    (tail : Diagonal (i+1) (j+1)) : Diagonal i j := by
  intro n
  cases n with
  | zero => exact row_good le_rfl (row_of_test h)
  | succ n => rw [show i+(n+1) = i+1+n by omega, show j+(n+1) = j+1+n by omega]; exact tail n

theorem across_next {i j : ℕ} (bs : List ℕ) (h : test i j 25 0 bs = true)
    (tail : Across i (j+1)) : Across i j := by
  intro n
  cases n with
  | zero => exact row_good le_rfl (row_of_test h)
  | succ n => rw [show j+(n+1) = j+1+n by omega]; exact tail n

end FirstTwo
