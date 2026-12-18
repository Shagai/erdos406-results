import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite charge bound at degree ten. Groups 0 through 4 stand for single
short trials, group 5 for the other short trials and group g ≥ 6 for
long tier g - 5. The tail estimate starts at tier eight.
-/

namespace Ternary.Weighted
open Finset

noncomputable def gain (g : ℕ) : ℝ :=
  if g = 0 then 765/512 else if g = 1 then 7/4 else if g = 2 then 17/9
  else if g = 3 then 45/23 else if g = 4 then 117/59 else if g = 5 then 255/128
  else ((g:ℝ)-2)/2

noncomputable def allowance (g : ℕ) : ℕ :=
  if g < 5 then 13 else if g = 5 then 288 else if g = 6 then 37*8
  else if g = 7 then 39*13 else if g = 8 then 37*18 else if g = 9 then 42*24
  else (25 + 2*g)*6*(g-3)

noncomputable def price (g : ℕ) : ℝ := 1/(gain g)^10
noncomputable def charge (g : ℕ) : ℝ := (allowance g : ℝ)*price g

theorem gain_pos (g : ℕ) : 0 < gain g := by
  unfold gain
  split_ifs <;> try norm_num1
  have h : (6:ℝ) ≤ g := by exact_mod_cast (show 6 ≤ g by omega)
  linarith

theorem price_nonneg (g : ℕ) : 0 ≤ price g :=
  div_nonneg zero_le_one (pow_nonneg (gain_pos g).le _)

theorem charge_nonneg (g : ℕ) : 0 ≤ charge g :=
  mul_nonneg (Nat.cast_nonneg _) (price_nonneg g)

private theorem tail_real (x : ℝ) (hx : 13 ≤ x) :
    (25+2*x)*6*(x-3) * (1 / ((x-2)/2)^10) ≤
      1/(50*(x-3)) - 1/(50*(x-2)) := by
  have ha : 0 < x - 3 := by linarith
  have hb : 0 < x - 2 := by linarith
  have hw : (25+2*x)*6*(x-3) ≤ 30*(x-2)^2 := by
    nlinarith [sq_nonneg (x-13)]
  have hp : (11:ℝ)^6 ≤ (x-2)^6 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  calc
    _ ≤ 30*(x-2)^2 * (1 / ((x-2)/2)^10) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ = (30 * 2^10) / (x-2)^8 := by
      field_simp
    _ ≤ 1 / (50 * (x-2)^2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ ≤ (x-2)^6 * (x-2)^2 := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) hp) (sq_nonneg _)
        _ = _ := by ring
    _ ≤ 1 / (50 * (x-3) * (x-2)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    _ = _ := by
      field_simp
      ring

theorem charge_tail {g : ℕ} (hg : 13 ≤ g) :
    charge g ≤ 1/(50*((g:ℝ)-3)) - 1/(50*((g:ℝ)-2)) := by
  have h : 3 ≤ g := by omega
  unfold charge allowance price gain
  split_ifs <;> try omega
  rw [Nat.cast_mul, Nat.cast_sub h]
  push_cast
  exact tail_real _ (by exact_mod_cast hg)

set_option maxHeartbeats 800000 in
theorem charge_head :
    ∑ g ∈ range 13, charge g ≤ 99 / 100 - 1 / (50 * (13 - 3)) := by
  norm_num [Finset.sum_range_succ, charge, price, gain, allowance]

theorem charge_prefix (n : ℕ) (hn : 13 ≤ n) :
    ∑ g ∈ range n, charge g ≤ 99 / 100 - 1 / (50 * ((n:ℝ) - 3)) := by
  induction n, hn using Nat.le_induction with
  | base => simpa only [Nat.cast_ofNat] using charge_head
  | succ n hn ih =>
    rw [sum_range_succ, Nat.cast_succ, show (n:ℝ)+1-3=(n:ℝ)-2 by ring]
    exact le_trans (add_le_add ih (charge_tail hn)) (by linarith)

theorem charge_finite (J : Finset ℕ) : ∑ g ∈ J, charge g ≤ 99 / 100 := by
  let n := J.sup id + 13
  have hn : 13 ≤ n := by dsimp only [n]; omega
  have hu : J ⊆ range n := by
    intro i hi
    have h : i ≤ J.sup id := le_sup (f := id) hi
    exact mem_range.mpr (by dsimp only [n]; omega)
  have hp : 0 < (n:ℝ) - 3 := by
    have h : (13:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact (sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => charge_nonneg i)).trans
    ((charge_prefix n hn).trans (sub_le_self _ (by positivity)))

/-- Limit on the total cost of all the trials in a single group. -/
def ClassBudget (level cost : ℕ → ℕ) : Prop :=
  ∀ (J : Finset ℕ) (g : ℕ), ∑ j ∈ J.filter (fun j => level j = g), cost j ≤ allowance g

theorem budget_sum {level cost : ℕ → ℕ} (hc : ClassBudget level cost) (J : Finset ℕ) :
    1 + 100 * (∑ j ∈ J, (cost j : ℝ) * price (level j)) ≤ 100 := by
  have cover : ∀ j ∈ J, level j ∈ J.image level := fun _ hj => mem_image_of_mem _ hj
  have h : ∑ j ∈ J, (cost j : ℝ) * price (level j) ≤ 99 / 100 := by
    rw [← sum_fiberwise_of_maps_to cover]
    refine le_trans (sum_le_sum ?_) (charge_finite (J.image level))
    intro g _
    let F := J.filter fun j => level j = g
    calc
      _ = ∑ j ∈ F, (cost j : ℝ) * price g := by
        apply sum_congr rfl
        intro j hj
        rw [(mem_filter.mp hj).2]
      _ = ((∑ j ∈ F, cost j : ℕ) : ℝ) * price g := by
        rw [Nat.cast_sum, sum_mul]
      _ ≤ charge g := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hc J g)) (price_nonneg g)
  linarith

end Ternary.Weighted
