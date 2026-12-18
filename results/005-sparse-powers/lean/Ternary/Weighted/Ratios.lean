import Ternary.Weighted.Schedule

/-!
The fine resolution at the next trial i uses a number of strips selected
by the tier of the old trial. The credit for a comparison must work for
all i on the same endpoint. Here the numbers are checked explicitly.
-/

namespace Ternary.Weighted

noncomputable def short (i : ℕ) : ℕ :=
  if i = 0 then 2 else if i = 1 then 4 else if i = 2 then 9 else if i = 3 then 23
  else if i = 4 then 59 else 128

noncomputable def base (t : ℕ) : ℕ := (3*t + 8) / 4
noncomputable def strips (t i : ℕ) : ℕ :=
  if t = 0 then short i else if i = 0 then base t else t+2
noncomputable def limit (t : ℕ) : ℕ := if t = 0 then 128 else t+2

noncomputable def inflation (i : ℕ) : ℝ := (2 * (short i : ℝ) - 1) / 3
noncomputable def factor (t m : ℕ) : ℝ := if t = 0 then 2 - 1/(m:ℝ) else ((m:ℝ)+1)/2
noncomputable def full (t : ℕ) : ℝ := if t = 0 then 255/128 else ((t:ℝ)+3)/2
noncomputable def discount (i : ℕ) : ℝ :=
  if i = 0 then 3/4 else (2 - 1/(short i:ℝ))/(255/128)

theorem strips_bounds (t i : ℕ) :
    2 ≤ strips t 0 ∧ strips t 0 ≤ strips t i ∧ strips t i ≤ limit t := by
  unfold strips base short limit
  split_ifs <;> omega

theorem strips_zero (t : ℕ) : strips t 0 = base t := by
  by_cases h : t = 0
  · rw [h]
    rfl
  · simp [strips,h]

theorem inflation_bounds (i : ℕ) :
    1 ≤ inflation i ∧ inflation i ≤ 85 ∧ inflation i ≤ (5/2:ℝ)^i := by
  by_cases h : i < 5
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> norm_num [inflation, short]
  · have hs : short i = 128 := by unfold short; split_ifs <;> omega
    have hp : (5/2:ℝ)^5 ≤ (5/2:ℝ)^i := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num [inflation,hs]
    exact le_trans (by norm_num) hp

theorem strips_ratio (t i : ℕ) :
    2 * (strips t i:ℝ) - 1 ≤ inflation i * (2 * (strips t 0:ℝ) - 1) := by
  by_cases ht : t = 0
  · simp only [ht, strips, ite_true, show short 0 = 2 from rfl, Nat.cast_ofNat, inflation]
    linarith
  by_cases hi : i = 0
  · rw [hi, show inflation 0 = 1 by norm_num [inflation,short], one_mul]
  have ha : 7/3 ≤ inflation i := by
    unfold inflation short
    split_ifs <;> norm_num
  have hb : 3*(2*t+3) + 7 ≤ 7*(2 * base t) := by unfold base; omega
  have hc : 3*(2*(t:ℝ)+3) + 7 ≤ 7*(2 * base t) := by exact_mod_cast hb
  have hd : (2:ℝ) ≤ base t := by exact_mod_cast (show 2 ≤ base t by unfold base; omega)
  rw [strips_zero, strips, ite_eq_right ht, ite_eq_right hi]
  push_cast
  linarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ 2*(base t:ℝ)-1 by linarith)]

theorem discount_bounds (i : ℕ) : 3/4 ≤ discount i ∧ discount i ≤ 1 := by
  unfold discount short
  split_ifs <;> norm_num

theorem full_pos (t : ℕ) : 0 < full t := by
  unfold full
  split_ifs <;> positivity

theorem credit_gain (j : ℕ) : gain (group j) = full (tier j) * discount j := by
  by_cases h : j < 5
  · have hz := (tier_zero j).mpr (by omega)
    rw [hz]
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> norm_num [group, gain, full, discount, short]
  · have hd : discount j = 1 := by
      unfold discount short
      split_ifs <;> first | omega | norm_num
    rw [group, ite_eq_right h, hd, mul_one]
    by_cases ht : tier j = 0
    · norm_num [ht,gain,full]
    · have hg : gain (5 + tier j) = (((5 + tier j : ℕ):ℝ) - 2)/2 := by
        unfold gain
        split_ifs <;> first | omega | rfl
      rw [hg, full, ite_eq_right ht]
      push_cast
      ring

theorem factor_le (t i : ℕ) : full t * discount i ≤ factor t (strips t i) := by
  by_cases ht : t = 0
  · subst t
    simp only [full, factor, strips, ite_true]
    unfold discount short
    split_ifs <;> norm_num
  by_cases hi : i = 0
  · have h : 3*(t+3) ≤ 4*(base t + 1) := by unfold base; omega
    have h' : 3*((t:ℝ)+3) ≤ 4*((base t:ℝ)+1) := by exact_mod_cast h
    rw [hi, strips_zero, discount, ite_eq_left rfl, full, ite_eq_right ht, factor, ite_eq_right ht]
    linarith
  · apply (mul_le_of_le_one_right (full_pos t).le (discount_bounds i).2).trans
    rw [full, ite_eq_right ht, factor, ite_eq_right ht, strips, ite_eq_right ht, ite_eq_right hi]
    push_cast
    linarith

end Ternary.Weighted
