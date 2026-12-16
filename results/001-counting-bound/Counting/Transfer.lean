import Counting.Limit
import Counting.Sharp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic

/-! Taylor majorants and conditional cosine transfers for the counting estimate. -/
noncomputable section
namespace Erdos406.Counting.Transfer

open Filter Finset
open scoped Topology
open Erdos406.TransferLimit

/-- Odd-length truncations of the cosine series majorize cosine through argument 2.
The terms need only decrease from index 1 onward. -/
private theorem cos_le_trunc (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 2) (k : ℕ) :
    Real.cos z ≤ ∑ i ∈ range (2*k+1), (-1:ℝ)^i * z^(2*i) / (2*i).factorial := by
  let term (i : ℕ) : ℝ := z^(2*i) / (2*i).factorial
  have step (i : ℕ) (hi : 1 ≤ i) : term (i+1) ≤ term i := by
    have hpos : (0 : ℝ) < (2*i).factorial := by positivity
    have hz' : z^2 ≤ 4 := by nlinarith
    have hd : z^2 ≤ (↑(2*i+2):ℝ) * ↑(2*i+1) := by
      push_cast
      have hreal : (1:ℝ) ≤ i := by exact_mod_cast hi
      nlinarith
    dsimp [term]
    rw [show 2*(i+1) = (2*i+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_mul, pow_succ, pow_succ]
    apply (div_le_div_iff (by positivity) hpos).2
    have h := mul_le_mul_of_nonneg_left hd (mul_nonneg (pow_nonneg hz (2*i)) hpos.le)
    push_cast at h ⊢
    linarith only [h]
  let s (j : ℕ) := ∑ i ∈ range j, (-1:ℝ)^i * term i
  have hmono : Antitone (fun n : ℕ => s (2*n+1)) := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp [s]
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega, sum_range_succ, sum_range_succ]
    simp only [pow_succ, even_two.mul_right n |>.neg_one_pow, one_mul, mul_neg_one, neg_neg,
      neg_one_mul]
    linarith only [step (2*n+1) (by omega)]
  have hs : Tendsto s atTop (𝓝 (Real.cos z)) := by
    simpa [s, term, mul_div_assoc] using (Real.hasSum_cos z).tendsto_sum_nat
  have hlim : Tendsto (fun n : ℕ => s (2*n+1)) atTop (𝓝 (Real.cos z)) :=
    hs.comp (tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id)
  simpa [s, term, mul_div_assoc] using hmono.le_of_tendsto hlim k

/-- Half-angle square-root bounds at 13 successive doublings. -/
private theorem rational_pi_lower : (31415926:ℝ)/10000000 < Real.pi := by
  pi_lower_bound [
    1414213562373095049/1000000000000000000, 1847759065022573513/1000000000000000000,
    1961570560806460899/1000000000000000000, 1990369453344393773/1000000000000000000,
    998795456205172393/500000000000000000, 1999397637392408441/1000000000000000000,
    1999849403678289083/1000000000000000000, 999981175282601143/500000000000000000,
    249998823452394043/125000000000000000, 1999997646903403821/1000000000000000000,
    1999999411725764439/1000000000000000000, 1999999852931435703/1000000000000000000,
    499999990808214647/250000000000000000]

private theorem rational_argument {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/2) :
    Real.cos (Real.pi*x) ≤ Real.cos (31415926/10000000*x) := by
  apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
  · nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (show 0 ≤ 1-x by linarith)]
  · exact mul_le_mul_of_nonneg_right rational_pi_lower.le hl

theorem cos_le_pair_majorant {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/2) :
    Real.cos (Real.pi*x) ≤ upper x := by
  apply (rational_argument hl hu).trans
  have h := cos_le_trunc (31415926/10000000*x) (by positivity) (by linarith) 2
  norm_num [sum_range_succ, Nat.factorial, upper] at h ⊢
  linarith only [h]

theorem cos_le_full_majorant {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/2) :
    Real.cos (Real.pi*x) ≤ E406Sharp.hi x := by
  apply (rational_argument hl hu).trans
  have h := cos_le_trunc (31415926/10000000*x) (by positivity) (by linarith) 3
  norm_num [sum_range_succ, Nat.factorial, E406Sharp.hi] at h ⊢
  linarith only [h]

theorem pair_weight_bounds {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/2) :
    1 ≤ w x ∧ w x ≤ 5/4 := by
  let p := 4*x*(1-x)
  have hp : 0 ≤ p := mul_nonneg (by positivity) (by linarith)
  have hup : p ≤ 1 := by dsimp [p]; nlinarith [sq_nonneg (1-2*x)]
  have hp2 : p^2 ≤ 1 := by simpa using pow_le_pow_left hp hup 2
  have hp3 : p^3 ≤ 1 := by simpa using pow_le_pow_left hp hup 3
  change 1 ≤ 1+(20400017/10^8)*p+(841750/10^8)*p^2+(15419/10^8)*p^3 ∧ _
  change _ ∧ 1+(20400017/10^8)*p+(841750/10^8)*p^2+(15419/10^8)*p^3 ≤ 5/4
  constructor
  · norm_num1
    nlinarith only [hp, sq_nonneg p, pow_nonneg hp 3]
  · norm_num1
    nlinarith only [hup, hp2, hp3]

theorem full_weight_bounds {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/2) :
    4/5 ≤ E406Sharp.w x ∧ E406Sharp.w x ≤ 1 := by
  constructor
  · simpa [E406Sharp.weight] using E406Sharp.weightBound x hl hu
  · have h2 : x^2 ≤ 1 := by nlinarith [sq_nonneg (1/2-x), mul_nonneg hl (by linarith : 0 ≤ 1-x)]
    have h4 : x^4 ≤ x^2 := by nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg x)]
    unfold E406Sharp.w
    linarith only [hl, sq_nonneg x, pow_nonneg hl 3, pow_nonneg hl 5, h4]

/-- Three child indices remain distinguishable even at coincidences of folded arguments. -/
def child (x : ℝ) : Fin 3 → ℝ := ![left x, middle x, right x]

theorem child_mem {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/2) (i : Fin 3) :
    0 ≤ child x i ∧ child x i ≤ 1/2 := by
  fin_cases i <;> norm_num [child, left, middle, right] <;> constructor <;> linarith

def cost (x : ℝ) := Real.cos (Real.pi*x)

theorem cost_nonneg {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/2) : 0 ≤ cost x := by
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
  · nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hl]
  · nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hu)]

private theorem pair_majorizes {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/2) (i : Fin 3) :
    cost (child x i) * w (child x i) ≤ upper (child x i) * w (child x i) := by
  obtain ⟨ha, hb⟩ := child_mem hl hu i
  apply mul_le_mul_of_nonneg_right (cos_le_pair_majorant ha hb)
  linarith [(pair_weight_bounds ha hb).1]

abbrev L : ℝ := 318810/400000
abbrev S : ℝ := 648316/1000000

/-- Sharp binary estimate for any pair of distinct child indices. -/
theorem pair_contraction {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/2)
    (i j : Fin 3) (hne : i ≠ j) :
    (cost (child x i)*w (child x i) + cost (child x j)*w (child x j))/2 ≤ L*w x := by
  have h1 := pair_majorizes hl hu i
  have h2 := pair_majorizes hl hu j
  have hab := upper_left_middle x hl hu
  have hac := upper_left_right x hl hu
  have hbc := upper_middle_right x hl hu
  fin_cases i <;> fin_cases j <;> first | exact (hne rfl).elim |
    (norm_num [child, L] at h1 h2 ⊢; linarith only [h1,h2,hab,hac,hbc])

/-- Sharp contraction for all three children of a uniformly distributed parent. -/
theorem full_contraction {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/2) :
    (∑ i : Fin 3, cost (child x i)*E406Sharp.w (child x i))/3 ≤ S*E406Sharp.w x := by
  have hm (i : Fin 3) : cost (child x i)*E406Sharp.w (child x i) ≤
      E406Sharp.hi (child x i)*E406Sharp.w (child x i) := by
    obtain ⟨ha,hb⟩ := child_mem hl hu i
    apply mul_le_mul_of_nonneg_right (cos_le_full_majorant ha hb)
    linarith [(full_weight_bounds ha hb).1]
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  have ht := E406Sharp.topBound x hl hu
  norm_num [Fin.sum_univ_succ, child, E406Sharp.top, E406Sharp.sum3, left, middle, right, S]
    at ht h0 h1 h2 ⊢
  linarith only [ht, h0, h1, h2]

end Erdos406.Counting.Transfer
