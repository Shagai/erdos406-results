import FirstTwo.Trit

/-!
# Two shifts of ternary digits

Multiplying all exponent summands by three moves trits up one place
through a growing precision. With only the last two summands moving, a
fixed small prefactor can instead be left below the shifted block.
-/

namespace FirstTwo

theorem affine {i x : ℕ} (h : 3 ^ (i+1) ∣ 2*x+1) :
    4*x^3 ≡ 1+3*x [MOD 3 ^ (2*i+3)] := by
  have hm : 3 ∣ 2*x+1 :=
    dvd_trans (Nat.pow_dvd_pow 3 (show 1 ≤ i+1 by omega)) h
  rw [Nat.dvd_iff_mod_eq_zero] at hm
  have hx : x = 1 + 3 * (x / 3) := by
    rw [← show x % 3 = 1 by omega, Nat.mod_add_div]
  have he : 4*x^3 = 1+3*x + 3*(x/3)*(2*x+1)^2 := by
    generalize x / 3 = b at hx ⊢
    rw [hx]
    ring
  obtain ⟨a, ha⟩ := h
  have hd : 3 ^ (2*i+3) ∣ 3*(x/3)*(2*x+1)^2 := by
    refine ⟨(x/3)*a^2, ?_⟩
    rw [ha, show 2*i+3 = (i+1)*2 + 1 by omega, pow_succ _ ((i+1)*2), pow_mul]
    ring
  rw [he]
  exact (hd.modEq_zero_nat.add_left (1+3*x)).trans (by rw [add_zero])

theorem shift {i x q : ℕ} (h : 3 ^ (i+1) ∣ 2*x+1) (hq : q ≤ 2*i+1) :
    digit (4*x^3) (q+1) = digit x q := by
  exact (digit_mod (show q+1 ≤ 2*i+2 by omega) (affine h)).trans (digit_shift x q)

theorem T_shift {i j l q : ℕ} (hj : i ≤ j) (hl : j ≤ l) (hq : q ≤ 2*i+1) :
    digit (T (i+1) (j+1) (l+1)) (q+1) = digit (T i j l) q := by
  rw [T_step]
  exact shift (T_unit hj hl) hq

theorem pair_expand {j l : ℕ} (hl : j ≤ l) :
    ∃ w, pair j l = 1 + 3 ^ (j+1)*w ∧
      pair (j+1) (l+1) ≡ 1 + 3 ^ (j+1+1)*w [MOD 3 ^ (2*j+3)] := by
  let w := pair j l / 3 ^ (j+1)
  have hm : 1 < (3:ℕ) ^ (j+1) :=
    lt_of_lt_of_le (show 1 < (3:ℕ)^1 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have he : pair j l = 1 + 3 ^ (j+1)*w := by
    have he' := Nat.mod_add_div (pair j l) (3 ^ (j+1))
    rw [Nat.mod_eq_of_modEq (pair_mod le_rfl hl) hm] at he'
    exact he'.symm
  refine ⟨w, he, ?_⟩
  have hc : pair (j+1) (l+1) =
      1 + 3 ^ (j+1+1)*w + 3 ^ (2*j+3)*(w^2 + 3 ^ j*w^3) := by
    rw [pair_step, he, show 2*j+3 = j*2+3 by omega, pow_add _ (j*2), pow_mul]
    simp only [pow_succ]
    ring
  have hd : 3 ^ (2*j+3) ∣ 3 ^ (2*j+3)*(w^2 + 3 ^ j*w^3) := dvd_mul_right _ _
  rw [hc]
  exact (hd.modEq_zero_nat.add_left _).trans (by rw [add_zero])

theorem digit_block {b j : ℕ} (hb : b < 3 ^ j) (k w : ℕ) :
    digit (b + 3 ^ j * w) (j+k) = digit w k := by
  unfold digit
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt hb, zero_add]

theorem T_fixed_shift {i j l q : ℕ} (hb : Q i < 3 ^ (j+1)) (hl : j ≤ l)
    (hj : j < q) (hq : q ≤ 2*j+1) :
    digit (T i (j+1) (l+1)) (q+1) = digit (T i j l) q := by
  obtain ⟨w, he, hc⟩ := pair_expand hl
  have hn : Q i < 3 ^ (j+1+1) := lt_of_lt_of_le hb
    (Nat.pow_le_pow_right (by decide) (by omega))
  unfold T
  rw [digit_mod (show q+1 ≤ 2*j+2 by omega) (hc.mul_left (Q i)), he,
      mul_add, mul_add (Q i) 1, mul_one, mul_left_comm (Q i) (3 ^ (j+1+1)),
      mul_left_comm (Q i) (3 ^ (j+1))]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ q by omega)
  rw [show j+1+k+1 = j+1+1+k by omega, digit_block hn, digit_block hb]

/-- Check a prefix only after computing a bounded residue. -/
def clear (x : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => clear x k && decide (digit x k ≠ 2)

theorem clear_sound {x q : ℕ} (h : clear x q = true) : ∀ k < q, digit x k ≠ 2 := by
  induction q with
  | zero => intro k hk; omega
  | succ q ih =>
    rw [clear, Bool.and_eq_true, decide_eq_true_eq] at h
    intro k hk
    by_cases he : k = q
    · exact he.symm ▸ h.2
    exact ih h.1 k (by omega)

theorem first_mod {x y q : ℕ} (h : x ≡ y [MOD 3 ^ (q+1)]) (hy : First y q) :
    First x q := by
  refine ⟨(digit_mod le_rfl h).trans hy.1, ?_⟩
  intro k hk
  rw [digit_mod hk.le h]
  exact hy.2 k hk

theorem Q_first {r : ℕ} (hr : 4 ≤ r) : First (Q r) (r+5) := by
  induction r, hr using Nat.le_induction with
  | base => exact ⟨by decide, clear_sound (by decide)⟩
  | succ r hr ih =>
    rw [Q_step, show r+1+5 = r+5+1 by omega]
    refine ⟨(shift (Q_unit r) (by omega : r+5 ≤ 2*r+1)).trans ih.1, ?_⟩
    intro k hk
    cases k with
    | zero =>
      rw [digit_mod (show 0 ≤ 2*r+2 by omega) (affine (Q_unit r))]
      unfold digit
      rw [pow_zero, Nat.div_one]
      omega
    | succ k =>
      rw [shift (Q_unit r) (by omega : k ≤ 2*r+1)]
      exact ih.2 k (by omega)

/-- The first two persists on the entire exponent progression. -/
theorem single {r n : ℕ} (hr : 4 ≤ r)
    (h : n ≡ 3 ^ r - 1 [MOD 2 * 3 ^ (r+5)]) :
    digit (2 ^ n) (r+5) = 2 ∧ ∀ k < r+5, digit (2 ^ n) k ≠ 2 := by
  refine ⟨(exponent_digits h le_rfl).trans (Q_first hr).1, ?_⟩
  intro k hk
  rw [exponent_digits h hk.le]
  exact (Q_first hr).2 k hk

end FirstTwo
