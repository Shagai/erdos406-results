import Counting.TransferTree

/-! Finite rows of cosine products, their conductor descent, and the ternary row sum. -/
noncomputable section
namespace Erdos406.Counting.Transfer
open Finset

/-- The cosine product of the first `h` slope digits. -/
def R (h t : ℕ) : ℝ :=
  ∏ i ∈ range h, |Real.cos (Real.pi*((t:ℝ)/3^(i+1)))|

theorem R_nonneg (h t : ℕ) : 0 ≤ R h t := by unfold R; positivity

theorem R_succ (h t : ℕ) :
    R (h+1) t = R h t * |Real.cos (Real.pi*((t:ℝ)/3^(h+1)))| := by
  exact prod_range_succ _ _

theorem R_add_period (h t k : ℕ) : R h (t+k*3^h) = R h t := by
  apply prod_congr rfl
  intro i hi
  have hle : i+1 ≤ h := mem_range.mp hi
  have heq : (3:ℝ)^h = 3^(h-(i+1))*3^(i+1) := (pow_sub_mul_pow 3 hle).symm
  have harg : Real.pi*((↑(t+k*3^h):ℝ)/3^(i+1)) =
      Real.pi*((t:ℝ)/3^(i+1)) + (↑(k*3^(h-(i+1))):ℝ)*Real.pi := by
    push_cast
    rw [heq]
    field_simp
    ring
  rw [harg, Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem R_mod (h t : ℕ) : R h (t % 3^h) = R h t := by
  have heq := Nat.mod_add_div t (3^h)
  rw [mul_comm] at heq
  calc
    R h (t % 3^h) = R h (t % 3^h + (t/3^h)*3^h) := (R_add_period _ _ _).symm
    _ = _ := congrArg (R h) heq

theorem R_descent (h t : ℕ) : R (h+1) (3*t) = R h t := by
  unfold R
  rw [prod_range_succ']
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  have hone : |Real.cos (Real.pi*((3*(t:ℝ))/3^(0+1)))| = 1 := by
    have heq : Real.pi*((3*(t:ℝ))/3^(0+1)) = (t:ℝ)*Real.pi := by ring
    rw [heq]
    simpa using Real.abs_cos_int_mul_pi (t : ℤ)
  rw [hone, mul_one]
  apply prod_congr rfl
  intro i _
  congr 3
  rw [pow_succ]
  field_simp
  ring

private theorem ternary_partition (a : ℕ) (f : ℕ → ℝ) :
    ∑ u ∈ range (3*a), f u = ∑ t ∈ range a, ∑ i : Fin 3, f (t+i.val*a) := by
  rw [show 3*a = (a+a)+a by omega, sum_range_add, sum_range_add]
  simp [Fin.sum_univ_succ, Finset.sum_add_distrib, two_mul, add_assoc, add_left_comm, add_comm]

/-- Weighted mass of all residues of the indicated depth. -/
def fullRow (h : ℕ) : ℝ := ∑ t ∈ range (3^h), R h t *
  E406Sharp.w (fold ((t:ℝ)/3^h))

theorem fullRow_succ (h : ℕ) : fullRow (h+1) ≤ (3*S)*fullRow h := by
  simp only [fullRow, pow_succ' (3:ℕ), ternary_partition, Finset.mul_sum]
  apply sum_le_sum
  intro t ht
  let x := (t:ℝ)/3^h
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 1 := by
    apply (div_le_one (by positivity : (0:ℝ) < 3^h)).2
    exact_mod_cast (mem_range.mp ht).le
  have hterm (i : Fin 3) :
      R (h+1) (t+i.val*3^h) * E406Sharp.w (fold ((↑(t+i.val*3^h):ℝ)/3^(h+1))) =
      R h t * (cost (child (fold x) (foldPerm x i))*E406Sharp.w (child (fold x) (foldPerm x i))) := by
    have harg : (↑(t+i.val*3^h):ℝ)/3^(h+1) = rawChild x i := by
      dsimp [rawChild,x]
      push_cast
      rw [pow_succ]
      field_simp
    rw [R_succ, R_add_period, harg, abs_cos_eq_cost_fold (rawChild_mem hx hx' i).1
      (rawChild_mem hx hx' i).2, fold_child hx hx' i, mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum]
  have hp := Equiv.sum_comp (foldPerm x) (fun i =>
    cost (child (fold x) i)*E406Sharp.w (child (fold x) i))
  rw [hp]
  obtain ⟨hlo,hhi⟩ := fold_mem hx hx'
  have hb := mul_le_mul_of_nonneg_left (full_contraction hlo hhi) (R_nonneg h t)
  change _ ≤ 3*S*(R h t * E406Sharp.w (fold x))
  linarith only [hb]

theorem fullRow_bound (h : ℕ) : fullRow h ≤ (3*S)^h := by
  induction h with
  | zero => norm_num [fullRow, R, fold, E406Sharp.w]
  | succ h ih =>
    rw [pow_succ']
    exact (fullRow_succ h).trans (mul_le_mul_of_nonneg_left ih (by norm_num [S]))

/-- Total of `R` over a full residue interval, with all constants exact. -/
theorem full_row_sum (h : ℕ) : ∑ t ∈ range (3^h), R h t ≤ (5/4)*(3*S)^h := by
  calc
    _ ≤ (5/4)*fullRow h := by
      rw [fullRow, mul_sum]
      apply sum_le_sum
      intro t ht
      have hx : (t:ℝ)/3^h ≤ 1 := by
        apply (div_le_one (by positivity : (0:ℝ) < 3^h)).2
        exact_mod_cast (mem_range.mp ht).le
      obtain ⟨hl, hu⟩ := fold_mem (by positivity) hx
      have hb := mul_le_mul_of_nonneg_left (full_weight_bounds hl hu).1 (R_nonneg h t)
      linarith only [hb]
    _ ≤ _ := mul_le_mul_of_nonneg_left (fullRow_bound _) (by norm_num)

end Erdos406.Counting.Transfer
