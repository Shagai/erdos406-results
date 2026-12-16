import Counting

open Erdos406.Counting

-- Check the release statements and their assumptions explicitly.
example {u : ℤ_[3]} (hu : u ≠ 0) (a X : ℕ) (hX : 2 ≤ X) :
    (cleanCount u a X : ℝ) ≤ 200 * (X : ℝ) ^ beta :=
  cleanCount_le_exact hu a X hX

example :
    (57716455 / 100000000 : ℝ) < beta ∧ beta < (57716456 / 100000000 : ℝ) :=
  beta_bounds

example {u : ℤ_[3]} (hu : u ≠ 0) (a X : ℕ) (hX : 2 ≤ X) :
    (cleanCount u a X : ℝ) ≤ 200 * (X : ℝ) ^ (57716456 / 100000000 : ℝ) :=
  cleanCount_le_rational hu a X hX

example {u : ℤ_[3]} (hu : u ≠ 0) (a X : ℕ) (hX : 2 ≤ X) :
    (cleanCount u a X : ℝ) ≤ 200 * (X : ℝ) ^ (577165 / 1000000 : ℝ) :=
  cleanCount_le_rounded hu a X hX

example (X : ℕ) : ordinaryCount X = cleanCount 1 0 X :=
  ordinaryCount_eq X

example (X : ℕ) (hX : 2 ≤ X) :
    (ordinaryCount X : ℝ) ≤ 200 * (X : ℝ) ^ beta :=
  ordinaryCount_le_exact X hX

example (X : ℕ) (hX : 2 ≤ X) :
    (ordinaryCount X : ℝ) ≤ 200 * (X : ℝ) ^ (577165 / 1000000 : ℝ) :=
  ordinaryCount_le_rounded X hX

#print axioms Erdos406.TransferLimit.lower_left_right
#print axioms Erdos406.TransferLimit.upper_left_middle
#print axioms Erdos406.TransferLimit.upper_left_right
#print axioms Erdos406.TransferLimit.upper_middle_right
#print axioms E406Sharp.weightBound
#print axioms E406Sharp.topBound
#print axioms E406Sharp.botBound
#print axioms Erdos406.CountAudit.ternary_rows
#print axioms Erdos406.CountAudit.bound_after_conductor_sum
#print axioms Erdos406.Counting.Transfer.cos_le_pair_majorant
#print axioms Erdos406.Counting.Transfer.cos_le_full_majorant
#print axioms Erdos406.Counting.Transfer.pair_weight_bounds
#print axioms Erdos406.Counting.Transfer.full_weight_bounds
#print axioms Erdos406.Counting.Transfer.pair_contraction
#print axioms Erdos406.Counting.Transfer.full_contraction
#print axioms Erdos406.Counting.Transfer.fold_child
#print axioms Erdos406.Counting.Transfer.pair_tree_average
#print axioms Erdos406.Counting.Transfer.full_tree_average
#print axioms Erdos406.Counting.Transfer.R_descent
#print axioms Erdos406.Counting.Transfer.full_row_sum
#print axioms Erdos406.Counting.Transfer.pair_sum_iterate
#print axioms Erdos406.Counting.Transfer.slope_congruence
#print axioms Erdos406.Counting.Transfer.conditional_slope_sum
#print axioms Erdos406.Counting.Transfer.primitive_row
#print axioms Erdos406.Counting.cleanCount_unitCoeff
#print axioms Erdos406.Counting.cleanCount_translate
#print axioms Erdos406.Counting.four_order
#print axioms Erdos406.Counting.prefixCode_bijective
#print axioms Erdos406.Counting.prefix_inverse_lift
#print axioms Erdos406.Counting.clean_two_blocks
#print axioms Erdos406.Counting.surviving_parity
#print axioms Erdos406.Counting.cleanCount_le_blocks
#print axioms Erdos406.Counting.clean_word_character
#print axioms Erdos406.Counting.affine_word_character
#print axioms Erdos406.Counting.block_character_le
#print axioms Erdos406.Counting.geom_lower
#print axioms Erdos406.Counting.geom_energy_le
#print axioms Erdos406.Counting.arc_count_le
#print axioms Erdos406.Counting.delta_bounds
#print axioms Erdos406.Counting.gamma_bounds
#print axioms Erdos406.Counting.D_bounds
#print axioms Erdos406.Counting.four_gamma_bounds
#print axioms Erdos406.Counting.beta_bounds
#print axioms Erdos406.Counting.nine_rpow_delta_lt_two
#print axioms Erdos406.Counting.L_mul_gamma_rpow_delta
#print axioms Erdos406.Counting.D_rpow_beta
#print axioms Erdos406.Counting.scale_bounds
#print axioms Erdos406.Counting.cutoff_bounds
#print axioms Erdos406.Counting.wrapped_block_arc
#print axioms Erdos406.Counting.arc_constant
#print axioms Erdos406.Counting.count_small
#print axioms Erdos406.Counting.conductor_from_primitive
#print axioms Erdos406.Counting.block_spectrum
#print axioms Erdos406.Counting.count_of_block_sums
#print axioms Erdos406.Counting.cleanCount_le_exact
#print axioms Erdos406.Counting.cleanCount_le_rational
#print axioms Erdos406.Counting.cleanCount_le_rounded
#print axioms Erdos406.Counting.trit_natCast
#print axioms Erdos406.Counting.clean_natCast_iff
#print axioms Erdos406.Counting.ordinaryCount_eq
#print axioms Erdos406.Counting.ordinaryCount_le_exact
#print axioms Erdos406.Counting.ordinaryCount_le_rounded
