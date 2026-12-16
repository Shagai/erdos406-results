import Counting.Final

/-! The rounded exponent and the specialization to ordinary powers of two. -/

namespace Erdos406.Counting

/-- The uniform bound rounded up to exponent 0.577165. -/
theorem cleanCount_le_rounded {u : ℤ_[3]} (hu : u ≠ 0) (a X : ℕ) (hX : 2 ≤ X) :
    (cleanCount u a X : ℝ) ≤ 200 * (X : ℝ) ^ (577165 / 1000000 : ℝ) := by
  have hbase : (1 : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast (show 1 ≤ X by omega)
  exact (cleanCount_le_rational hu a X hX).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hbase (by norm_num))
      (by norm_num))

/-- All ordinary base-3 digits of a natural number are 0 or 1. -/
def NatClean (m : ℕ) : Prop := ∀ i, (m / 3^i) % 3 ≤ 1

theorem trit_natCast (m i : ℕ) : trit (m : ℤ_[3]) i = m / 3^i % 3 := by
  unfold trit prefixVal
  rw [map_natCast, ZMod.val_natCast, pow_succ, Nat.mod_mul_right_div_self]

theorem clean_natCast_iff (m : ℕ) : Clean (m : ℤ_[3]) ↔ NatClean m := by
  simp only [Clean, NatClean, trit_natCast]

/-- Number of exponents `0 ≤ n < X` for which the integer `2^n` omits 2 in base 3. -/
noncomputable def ordinaryCount (X : ℕ) : ℕ := by
  classical
  exact ((Finset.range X).filter (fun n => NatClean (2^n))).card

theorem ordinaryCount_eq (X : ℕ) : ordinaryCount X = cleanCount 1 0 X := by
  classical
  unfold ordinaryCount cleanCount
  rw [zero_add, Nat.Ico_zero_eq_range]
  congr 1
  apply Finset.filter_congr
  intro n _
  simpa only [one_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (clean_natCast_iff ((2 : ℕ) ^ n)).symm

theorem ordinaryCount_le_exact (X : ℕ) (hX : 2 ≤ X) :
    (ordinaryCount X : ℝ) ≤ 200 * (X : ℝ) ^ beta := by
  rw [ordinaryCount_eq]
  exact cleanCount_le_exact one_ne_zero 0 X hX

theorem ordinaryCount_le_rounded (X : ℕ) (hX : 2 ≤ X) :
    (ordinaryCount X : ℝ) ≤ 200 * (X : ℝ) ^ (577165 / 1000000 : ℝ) := by
  rw [ordinaryCount_eq]
  exact cleanCount_le_rounded one_ne_zero 0 X hX

end Erdos406.Counting
