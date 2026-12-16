import Counting.Fourier
import Counting.Conductor
import Counting.SlopeRows

/-! Positive-frequency sum for the actual distribution of the high exponent
block. The factors of 2^h are the two independent choices of clean words. -/
noncomputable section
namespace Erdos406.Counting
open Finset

theorem block_spectrum (h r : ℕ) (hr : r ≤ h) :
    (∑ j ∈ range (3^r - 1), Complex.abs (∑ w : Word h × Word h,
      phase (2*Real.pi*((block h w).val : ℝ)/(3:ℝ)^h) ^ (j+1))) ≤
    (4:ℝ)^h * (4 * ((3:ℝ)^r)^(1-delta) * L^h) := by
  let b := h-r
  have hbr : b+r = h := Nat.sub_add_cancel hr
  have hp := conductor_from_primitive h b r hbr (by
    intro j hj
    have he := Transfer.primitive_row b j h (by omega)
    simpa only [Transfer.L, Transfer.S, L, S, show (318810 / 100000 : ℝ) / 4 =
      318810 / 400000 by norm_num] using he)
  calc
    _ ≤ ∑ j ∈ range (3^r-1), (2:ℝ)^h *
        ∑ d : Word h, Transfer.R h ((j+1)*(slope d : ZMod (3^h)).val) :=
      sum_le_sum (fun j _ => block_character_le h (j+1))
    _ ≤ (2:ℝ)^h * (2^h * (4*((3:ℝ)^r)^(1-delta)*L^h)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

end Erdos406.Counting
