import Counting.Assembly
import Counting.Spectrum

/-! # Uniform count for arbitrary nonzero 3-adic multipliers

The interval contains the nonnegative exponents `a ≤ n < a + X`. A multiplier
is a 3-adic integer. The predicate `Clean` tests every ternary digit of
the product. The exact exponent is enclosed by `beta_bounds`.
-/

namespace Erdos406.Counting

/-- The uniform counting theorem with the exact logarithmic exponent. -/
theorem cleanCount_le_exact {u : ℤ_[3]} (hu : u ≠ 0) (a X : ℕ) (hX : 2 ≤ X) :
    (cleanCount u a X : ℝ) ≤ 200 * (X : ℝ) ^ beta := by
  by_cases hlarge : 9 ≤ X
  · let h := scale (X : ℝ)
    have hL : (9 : ℝ) ≤ X := by exact_mod_cast hlarge
    obtain ⟨_, _, hcover, hsquare⟩ := scale_bounds hL
    have hx : X ≤ ((3 : ℕ) ^ h) ^ 2 := by exact_mod_cast (hcover.trans hsquare.le)
    apply count_of_block_sums hlarge (rfl : h = scale (X : ℝ)) (block h)
    · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← mul_pow]
      norm_num
    · exact cleanCount_le_blocks hu a X h hx
    · exact block_spectrum h
  · exact count_small (by exact_mod_cast hX) (by exact_mod_cast Nat.lt_of_not_ge hlarge)
      (by exact_mod_cast cleanCount_le_length u a X)

/-- The same uniform bound with the explicit rational exponent 0.57716456. -/
theorem cleanCount_le_rational {u : ℤ_[3]} (hu : u ≠ 0) (a X : ℕ) (hX : 2 ≤ X) :
    (cleanCount u a X : ℝ) ≤ 200 * (X : ℝ) ^ (57716456 / 100000000 : ℝ) :=
  count_rational_exponent (by exact_mod_cast (show 1 ≤ X by omega)) (cleanCount_le_exact hu a X hX)

end Erdos406.Counting
