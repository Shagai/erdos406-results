import Counting.Scale

/-! # The cyclic block arc of a translated exponent interval

The upper block of `e` modulo `q²` is `(e / q) % q`. We first bound the
unreduced block index in an ordinary interval, then reduce modulo `q`.
The integer witness in `wrapped_block_arc` records any crossing of zero.
-/

namespace Erdos406.Counting

noncomputable section

def blockCount (X q : ℕ) : ℕ := min q (⌈(X : ℝ) / q⌉₊ + 1)
def blockWidth (X q : ℕ) : ℝ := (blockCount X q : ℝ) / q

theorem blockWidth_bounds {X q : ℕ} (hq : 0 < q) :
    0 < blockWidth X q ∧ blockWidth X q ≤ 1 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hH : 0 < blockCount X q := lt_min hq (Nat.zero_lt_succ _)
  have hHq : blockCount X q ≤ q := min_le_left _ _
  exact ⟨div_pos (by exact_mod_cast hH) hqr, (div_le_one hqr).2 (by exact_mod_cast hHq)⟩

theorem blockWidth_le {X q : ℕ} (hq : 0 < q) (hqX : q ≤ X) :
    blockWidth X q ≤ 3 * X / (q : ℝ) ^ 2 :=
  width_bound (by exact_mod_cast hq) (by exact_mod_cast hqX) (min_le_right _ _)

/-- A common midpoint for every translated sample, with a pointwise integer winding. -/
theorem wrapped_block_arc (start X : ℕ) {q : ℕ} (hq : 0 < q) :
    ∃ b : ℝ, ∀ e : ℕ, start ≤ e → e < start + X → ∃ n : ℤ,
      |((e % (q ^ 2) / q : ℕ) : ℝ) / q - b - (n : ℝ)| ≤ blockWidth X q / 2 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  let c := ⌈(X : ℝ) / q⌉₊
  by_cases hfull : q ≤ c + 1
  · refine ⟨1 / 2, fun e _ _ => ⟨0, ?_⟩⟩
    have he : ((e / q % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt (e/q) hq
    have hsize : blockCount X q = q := min_eq_left hfull
    rw [sq q, Nat.mod_mul_right_div_self, blockWidth, hsize, div_self hqr.ne', Int.cast_zero,
      sub_zero]
    have he0 : (0 : ℝ) ≤ ((e / q % q : ℕ) : ℝ) / q := by positivity
    have he1 : ((e / q % q : ℕ) : ℝ) / q ≤ 1 := (div_le_one hqr).2 he.le
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · let A := start / q
    refine ⟨((A : ℝ) + c / 2) / q, fun e hstart hend => ⟨-((e/q/q : ℕ) : ℤ), ?_⟩⟩
    have hsize : blockCount X q = c + 1 := min_eq_right (le_of_not_ge hfull)
    have hcover : X ≤ c * q := by
      exact_mod_cast (div_le_iff₀ hqr).1 (Nat.le_ceil ((X : ℝ) / q))
    have hlim : start < (A + 1) * q := by simpa only [A, Nat.mul_comm] using Nat.lt_mul_div_succ start hq
    have hupper : e / q ≤ A + c := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hq).2
      calc
        e < start + X := hend
        _ < (A + 1) * q + c * q := Nat.add_lt_add_of_lt_of_le hlim hcover
        _ = _ := by rw [Nat.succ_eq_add_one]; ring
    have h₁ : ((A : ℕ) : ℝ) ≤ ((e / q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_le_div_right hstart : A ≤ e / q)
    have h₂ : ((e / q : ℕ) : ℝ) ≤ (A : ℝ) + c := by exact_mod_cast hupper
    have hdiv : ((e / q % q : ℕ) : ℝ) + (q : ℝ) * ((e / q / q : ℕ) : ℝ) = ((e / q : ℕ) : ℝ) := by
      exact_mod_cast Nat.mod_add_div (e / q) q
    rw [sq q, Nat.mod_mul_right_div_self, Int.cast_neg, Int.cast_natCast, blockWidth, hsize,
      Nat.cast_add_one]
    have algebra : ((e / q % q : ℕ) : ℝ) / q - ((A : ℝ) + (c : ℝ) / 2) / q -
        -((e / q / q : ℕ) : ℝ) = (((e / q : ℕ) : ℝ) - A - c / 2) / q := by
      rw [← hdiv]
      field_simp
      ring
    rw [algebra, abs_div, abs_of_pos hqr]
    apply (div_le_iff₀ hqr).2
    have hrearrange : (((c : ℝ) + 1) / q / 2) * q = ((c : ℝ) + 1) / 2 := by
      field_simp
      ring
    rw [hrearrange]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The selected ternary cutoff has height at most the number of slope digits. -/
theorem block_cutoff_height_le (h X : ℕ) :
    cutoffHeight (blockWidth X (3 ^ h)) ≤ h := by
  let q := 3 ^ h
  have hq : 0 < q := pow_pos (by decide : 0 < (3 : ℕ)) _
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨hΔ, hΔ1⟩ := blockWidth_bounds (X := X) hq
  have hcut := (cutoff_bounds hΔ hΔ1).1
  have hH : 1 ≤ blockCount X q := lt_min hq (Nat.zero_lt_succ _)
  have hH' : (1 : ℝ) ≤ blockCount X q := by exact_mod_cast hH
  have hrecip : 1 / blockWidth X q ≤ q := by
    apply (div_le_iff₀ hΔ).2
    rw [blockWidth, ← mul_div_assoc, mul_div_cancel_left₀ _ hqr.ne']
    exact hH'
  apply (pow_le_pow_iff_right (by norm_num : (1 : ℝ) < 3)).1
  apply hcut.trans
  exact_mod_cast hrecip

end

end Erdos406.Counting
