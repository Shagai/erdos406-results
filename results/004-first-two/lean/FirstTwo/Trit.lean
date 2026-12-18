import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
# Positions of twos in a power of two

All digits are ordinary ternary digits of naturals, with the units at position
zero. The exponent parameter for Q is one less than a single power of three.
For T it is one less than a sum of three such powers.
-/

namespace FirstTwo

def digit (x q : ℕ) : ℕ := x / 3 ^ q % 3

def First (x q : ℕ) : Prop := digit x q = 2 ∧ ∀ k < q, digit x k ≠ 2

def Q (i : ℕ) : ℕ := 2 ^ (3 ^ i - 1)

def pair (j l : ℕ) : ℕ := 2 * Q j * (2 * Q l)

def T (i j l : ℕ) : ℕ := Q i * pair j l

theorem digit_mod {x y q k : ℕ} (hq : q ≤ k) (h : x ≡ y [MOD 3 ^ (k+1)]) :
    digit x q = digit y q := by
  have he := h.of_dvd (Nat.pow_dvd_pow 3 (Nat.succ_le_succ hq))
  unfold Nat.ModEq at he
  rw [pow_succ] at he
  unfold digit
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y, he]

theorem digit_shift (x q : ℕ) : digit (1 + 3*x) (q+1) = digit x q := by
  unfold digit
  rw [pow_succ, mul_comm (3^q), ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
  rw [show 1 / 3 = 0 by decide, zero_add]

theorem Q_twice (i : ℕ) : 2 * Q i = 2 ^ (3 ^ i) := by
  unfold Q
  rw [← pow_succ', Nat.sub_add_cancel (Nat.pow_pos (by decide))]

theorem T_power (i j l : ℕ) : T i j l = 2 ^ (3 ^ i + 3 ^ j + 3 ^ l - 1) := by
  unfold T pair
  rw [Q_twice, Q_twice, Q, ← pow_add, ← pow_add]
  have hi : 0 < (3 : ℕ) ^ i := Nat.pow_pos (by decide)
  congr 1
  rw [← Nat.sub_add_comm hi, add_assoc]

theorem Q_step (i : ℕ) : Q (i+1) = 4 * (Q i)^3 := by
  unfold Q
  rw [pow_succ, ← pow_mul, show 4 = (2 : ℕ)^2 by decide, ← pow_add]
  have hi : 0 < (3 : ℕ)^i := Nat.pow_pos (by decide)
  congr 1
  omega

theorem pair_step (j l : ℕ) : pair (j+1) (l+1) = (pair j l)^3 := by
  unfold pair
  rw [Q_step, Q_step]
  ring

theorem T_step (i j l : ℕ) : T (i+1) (j+1) (l+1) = 4 * (T i j l)^3 := by
  unfold T
  rw [Q_step, pair_step]
  ring

theorem Q_unit (i : ℕ) : 3 ^ (i+1) ∣ 2 * Q i + 1 := by
  induction i with
  | zero => exact ⟨1, by rfl⟩
  | succ i ih =>
    rw [Q_step, show 2 * (4 * Q i ^ 3) = (2 * Q i)^3 by ring]
    let y := 2 * Q i
    have h : 3 ^ (i+1+1) ∣ 3*y*(y+1) := by
      obtain ⟨w, hw⟩ := ih
      refine ⟨y*w, ?_⟩
      rw [show y+1 = 3^(i+1)*w from hw, pow_succ _ (i+1)]
      ring
    change 3 ^ (i+1+1) ∣ y^3+1
    rw [Nat.dvd_add_iff_left h, show y^3+1 + 3*y*(y+1) = (y+1)^3 by ring]
    exact dvd_trans (Nat.pow_dvd_pow 3 (show i+1+1 ≤ (i+1)*3 by omega))
      (by rw [pow_mul]; exact pow_dvd_pow_of_dvd ih 3)

theorem unit_mod {q i : ℕ} (h : q ≤ i) : 2 * Q i + 1 ≡ 0 [MOD 3 ^ (q+1)] :=
  (dvd_trans (Nat.pow_dvd_pow 3 (Nat.succ_le_succ h)) (Q_unit i)).modEq_zero_nat

theorem pair_mod {q j l : ℕ} (hj : q ≤ j) (hl : q ≤ l) :
    pair j l ≡ 1 [MOD 3 ^ (q+1)] := by
  have hs := (unit_mod hj).mul_right (2 * Q l)
  rw [add_mul, one_mul, zero_mul] at hs
  unfold pair
  apply Nat.ModEq.add_right_cancel' (2 * Q l)
  rw [add_comm 1]
  exact hs.trans (unit_mod hl).symm

theorem T_unit {i j l : ℕ} (hj : i ≤ j) (hl : j ≤ l) :
    3 ^ (i+1) ∣ 2 * T i j l + 1 := by
  unfold T
  rw [← mul_assoc, ← Nat.modEq_zero_iff_dvd]
  have hp := (pair_mod hj (hj.trans hl)).mul_left (2 * Q i)
  rw [mul_one] at hp
  exact (hp.add_right 1).trans (unit_mod le_rfl)

theorem exponent_period (k : ℕ) : 2 ^ (2 * 3 ^ k) ≡ 1 [MOD 3 ^ (k+1)] := by
  rw [mul_comm 2 (3 ^ k), pow_mul, ← Q_twice, sq]
  exact pair_mod le_rfl le_rfl

theorem exponent_rem (k n : ℕ) :
    2 ^ n ≡ 2 ^ (n % (2 * 3 ^ k)) [MOD 3 ^ (k+1)] := by
  let p := 2 * 3 ^ k
  have h := (exponent_period k).pow (n/p)
  rw [← pow_mul, one_pow] at h
  have hr := h.mul_left (2 ^ (n % p))
  rw [← pow_add, mul_one, Nat.mod_add_div] at hr
  exact hr

theorem exponent_digits {m n k q : ℕ} (h : m ≡ n [MOD 2 * 3 ^ k]) (hq : q ≤ k) :
    digit (2 ^ m) q = digit (2 ^ n) q := by
  apply digit_mod hq
  unfold Nat.ModEq at h
  have hm := exponent_rem k m
  rw [h] at hm
  exact hm.trans (exponent_rem k n).symm

theorem T_low {i j l q : ℕ} (hj : q ≤ j) (hl : j ≤ l) :
    digit (T i j l) q = digit (Q i) q := by
  have h := (pair_mod hj (hj.trans hl)).mul_left (Q i)
  rw [mul_one] at h
  exact digit_mod le_rfl h

theorem T_tail {i j l l' q : ℕ} (h : q ≤ l) (h' : q ≤ l') :
    digit (T i j l) q = digit (T i j l') q := by
  have he := Nat.ModEq.add_right_cancel' 1 ((unit_mod h).trans (unit_mod h').symm)
  exact digit_mod le_rfl ((he.mul_left (2 * Q j)).mul_left (Q i))

end FirstTwo
