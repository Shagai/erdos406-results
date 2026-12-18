import Ternary.Weighted.Budget
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

/-!
The first forty trials use short comparisons. The next trials are
partitioned by ceilings of binary logarithms. The first five short
trials each have their own gain and take one group apiece.
-/

namespace Ternary.Weighted
open Finset

noncomputable def start (t : ℕ) := if t = 0 then 0 else 5 + t * (35 + Nat.clog 2 t)

private theorem start_large (j : ℕ) : ∃ t, j < start (t+1) := by
  refine ⟨j, ?_⟩
  rw [start, ite_eq_right (Nat.succ_ne_zero j)]
  nlinarith

noncomputable def tier (j : ℕ) : ℕ := Nat.find (start_large j)

theorem tier_range (j : ℕ) : start (tier j) ≤ j ∧ j < start (tier j + 1) := by
  refine ⟨?_, Nat.find_spec (start_large j)⟩
  by_cases h : tier j = 0
  · simp [h, start]
  · have hi : tier j - 1 < Nat.find (start_large j) := by
      change tier j - 1 < tier j
      omega
    have hg := Nat.find_min (start_large j) hi
    rw [show tier j - 1 + 1 = tier j by omega] at hg
    exact not_lt.mp hg

theorem tier_zero (j : ℕ) : tier j = 0 ↔ j < 40 := by
  obtain ⟨lo,hi⟩ := tier_range j
  constructor
  · intro h
    simpa [h, start, Nat.clog_one_right] using hi
  · intro h
    by_contra h'
    rw [start, ite_eq_right h', Nat.mul_add] at lo
    omega

theorem start_width (t : ℕ) (ht : 0 < t) : start (t+1) - start t ≤ 35 + 2*t := by
  have ha : Nat.clog 2 (t+1) ≤ t := (Nat.clog_le_iff_le_pow (by decide)).mpr
    (Nat.lt_pow_self (a := 2) (by decide))
  have hb : Nat.clog 2 (t+1) ≤ Nat.clog 2 t + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [pow_succ]
    have hx := Nat.le_pow_clog (b := 2) (by decide) t
    have hy : 0 < 2 ^ Nat.clog 2 t := by positivity
    omega
  apply Nat.sub_le_iff_le_add.mpr
  rw [start, ite_eq_right (Nat.succ_ne_zero t), start, ite_eq_right ht.ne']
  nlinarith [Nat.mul_le_mul_left t hb]

noncomputable def group (j : ℕ) : ℕ := if j < 5 then j else 5 + tier j
noncomputable def early (j : ℕ) : ℕ :=
  if j < 6 then 13 else if j = 6 then 10 else if j = 7 then 9 else 8

noncomputable def late (t : ℕ) : ℕ :=
  if t = 1 then 8 else if t = 2 then 13 else if t = 3 then 18
  else if t = 4 then 24 else 6 * (t + 2)

noncomputable def cost (j : ℕ) : ℕ := if j < 40 then early j else late (tier j)

theorem cost_pos (j : ℕ) : 0 < cost j := by
  unfold cost early late
  split_ifs <;> omega

theorem early_sum : ∑ j ∈ Ico 5 40, early j = 288 := by
  rw [Finset.sum_Ico_eq_sum_range, show 40-5 = 3+32 by rfl, sum_range_add]
  have h : ∑ j ∈ range 32, early (5+(3+j)) = 32 * 8 := by
    have step (j : ℕ) : early (5+(3+j)) = 8 := by
      unfold early
      split_ifs <;> omega
    simp only [step, sum_const, card_range, smul_eq_mul]
  rw [h]
  norm_num [Finset.sum_range_succ, early]

private theorem clog_eq {x y : ℕ} (h : 2^y < x) (h' : x ≤ 2^(y+1)) :
    Nat.clog 2 x = y+1 := by
  have ha := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h'
  have hb : ¬ Nat.clog 2 x ≤ y := fun e =>
    (not_le_of_gt h) ((Nat.clog_le_iff_le_pow (by decide)).mp e)
  omega

theorem late_budget (t : ℕ) (ht : 0 < t) :
    (start (t+1) - start t) * late t ≤ allowance (5+t) := by
  by_cases h : t ≤ 4
  · have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    have a : Nat.clog 2 2 = 1 := clog_eq (y := 0) (by decide) (by decide)
    have b : Nat.clog 2 3 = 2 := clog_eq (y := 1) (by decide) (by decide)
    have c : Nat.clog 2 4 = 2 := clog_eq (y := 1) (by decide) (by decide)
    have d : Nat.clog 2 5 = 3 := clog_eq (y := 2) (by decide) (by decide)
    rcases this with rfl|rfl|rfl|rfl <;>
      norm_num [start, late, allowance, Nat.clog_one_right, a, b, c, d]
  · have ha : allowance (5+t) = (35+2*t) * (6 * (t+2)) := by
      unfold allowance
      split_ifs <;> try omega
      rw [show 5+t-3 = t+2 by omega]
      ring
    rw [ha, show late t = 6*(t+2) by unfold late; split_ifs <;> omega]
    exact Nat.mul_le_mul_right _ (start_width t ht)

theorem trial_budget : ClassBudget group cost := by
  intro J g
  let F := J.filter fun j => group j = g
  have mem (j) (hj : j ∈ F) : group j = g := (mem_filter.mp hj).2
  by_cases h : g < 5
  · have sub : F ⊆ {g} := by
      intro j hj
      have e := mem j hj
      unfold group at e
      rw [mem_singleton]
      split_ifs at e <;> omega
    calc
      _ ≤ ∑ j ∈ ({g} : Finset ℕ), cost j := sum_le_sum_of_subset sub
      _ = allowance g := by simp [allowance, h, cost, early, show g < 6 by omega, show g < 40 by omega]
  · have eq (j) (hj : j ∈ F) : 5 ≤ j ∧ 5 + tier j = g := by
      have e := mem j hj
      unfold group at e
      split_ifs at e <;> omega
    by_cases h5 : g = 5
    · have sub : F ⊆ Ico 5 40 := by
        intro j hj
        obtain ⟨jl,jt⟩ := eq j hj
        exact mem_Ico.mpr ⟨jl,(tier_zero j).mp (by omega)⟩
      calc
        _ = ∑ j ∈ F, early j := sum_congr rfl (fun j hj =>
          ite_eq_left (mem_Ico.mp (sub hj)).2)
        _ ≤ ∑ j ∈ Ico 5 40, early j := sum_le_sum_of_subset sub
        _ = allowance g := by rw [early_sum,h5]; rfl
    · let t := g-5
      have ht : 0 < t := by dsimp only [t]; omega
      have e (j) (hj : j ∈ F) : tier j = t := by
        have := (eq j hj).2
        dsimp only [t]
        omega
      have sub : F ⊆ Ico (start t) (start (t+1)) := by
        intro j hj
        rw [mem_Ico, ← e j hj]
        exact tier_range j
      have sz : F.card ≤ start (t+1) - start t := by
        simpa only [Nat.card_Ico] using card_le_card sub
      calc
        _ = ∑ _j ∈ F, late t := by
          refine sum_congr rfl ?_
          intro j hj
          have hlt : ¬ j < 40 := by rw [← tier_zero, e j hj]; omega
          rw [cost, ite_eq_right hlt, e j hj]
        _ = F.card * late t := by simp
        _ ≤ (start (t+1) - start t) * late t := Nat.mul_le_mul_right _ sz
        _ ≤ allowance (5+t) := late_budget t ht
        _ = allowance g := by rw [show 5+t = g by dsimp only [t]; omega]

end Ternary.Weighted
