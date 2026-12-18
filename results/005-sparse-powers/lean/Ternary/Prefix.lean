import Ternary.Cuts
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Short leading blocks approximate a word in relative logarithmic error.
Padding with zero trits on the right is allowed, including beyond the units. -/
namespace Ternary.Word
open Finset Real
variable {P : Finset ℕ} {f : ℕ → ℕ} {u z b : ℕ}

def Top (P : Finset ℕ) (u : ℕ) := u ∈ P ∧ ∀ i ∈ P, i ≤ u

theorem Top.bounds (hp : Top P u) (hf : Good P f) :
    3^u ≤ val P f ∧ val P f < 3^(u+1) :=
  ⟨lower hf hp.1,ceiling hf (fun i hi => Nat.lt_succ_of_le (hp.2 i hi))⟩

theorem top_exists (h : P.Nonempty) : ∃ u, Top P u :=
  ⟨P.max' h,max'_mem _ _,fun _ hi => le_max' _ _ hi⟩

theorem small_tail (hf : Good P f) (hl : ∀ i ∈ P, i+b ≤ u) :
    val P f * 3^b < 3^(u+1) := by
  by_cases he : b ≤ u
  · have hh := ceiling (k := u-b+1) hf (fun i hi => by have := hl i hi; omega)
    apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hh (by positivity : 0 < 3^b))
    rw [← pow_add,show u-b+1+b = u+1 by omega]
  have hn : P = ∅ := eq_empty_of_forall_notMem (fun i hi => by have := hl i hi; omega)
  simp only [hn,val,sum_empty,zero_mul]
  positivity

theorem leading (hf : Good P f) (hp : Top P u) (hz : 0 < z)
    (hgap : ∀ i ∈ P, z ≤ u-i → b ≤ u-i) :
    ∃ A : ℕ, 0 < A ∧ 3^z ≤ 3*A ∧ A < 3^z ∧
    0 ≤ log (val P f) - (log A + ((u:ℝ)+1-z)*log 3) ∧
    log (val P f) - (log A + ((u:ℝ)+1-z)*log 3) ≤ 3/(3:ℝ)^b := by
  let k := u+1-z
  let H := above P k
  let T := below P k
  let X := val H f
  let Y := val T f
  have ht : Top H u := ⟨mem_above.mpr ⟨hp.1,by omega⟩,
    fun i hi => hp.2 i (above_sub _ _ hi)⟩
  have hx : 3^u ≤ X ∧ X < 3^(u+1) := ht.bounds (hf.mono (above_sub _ _))
  have hy : Y * 3^b < 3^(u+1) := by
    apply small_tail (hf.mono (below_sub _ _))
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_below.mp hi
    have := hgap i hi (by omega)
    omega
  have he : val P f = Y + X := split P f k
  have hd : 3^(u+1) ∣ X*3^z := by
    unfold X val
    rw [sum_mul]
    apply dvd_sum
    intro i hi
    have ht := (mem_above.mp hi).2
    rw [mul_assoc,← pow_add]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (show u+1 ≤ i+z by omega)) _
  obtain ⟨A,hA⟩ := hd
  have ha : 3^z ≤ 3*A := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3^u)
    rw [← mul_assoc,← pow_succ,← hA]
    exact Nat.mul_le_mul_right _ hx.1
  have hu : A < 3^z := by
    apply Nat.lt_of_mul_lt_mul_left (a := 3^(u+1))
    rw [← hA]
    exact Nat.mul_lt_mul_of_pos_right hx.2 (by positivity)
  have hpos : 0 < A := by
    have hh : 0 < 3^z := by positivity
    omega
  have hx' : (0:ℝ) < X := by exact_mod_cast lt_of_lt_of_le (by positivity : 0 < 3^u) hx.1
  have ha' : (0:ℝ) < A := by exact_mod_cast hpos
  have hlog : log A + ((u:ℝ)+1-z)*log 3 = log X := by
    have hc : (X:ℝ)*3^z = (3:ℝ)^(u+1)*A := by exact_mod_cast hA
    have hl := congrArg Real.log hc
    rw [log_mul hx'.ne' (by positivity),log_mul (by positivity) ha'.ne',log_pow,log_pow] at hl
    push_cast at hl
    linarith
  refine ⟨A,hpos,ha,hu,?_⟩
  rw [hlog,he,Nat.cast_add]
  have hy' : (Y:ℝ)*3^b ≤ (3:ℝ)*X := by
    have hn : Y*3^b ≤ 3*X := by rw [pow_succ'] at hy; exact hy.le.trans (Nat.mul_le_mul_left _ hx.1)
    exact_mod_cast hn
  constructor
  · exact sub_nonneg.mpr (log_le_log hx' (by simp))
  · have hr := log_le_sub_one_of_pos (show (0:ℝ) < (Y+X)/(X:ℝ) by positivity)
    rw [log_div (by positivity) hx'.ne',add_div,div_self hx'.ne'] at hr
    linarith [(div_le_div_iff₀ hx' (by positivity : (0:ℝ) < 3^b)).mpr hy']

end Ternary.Word
