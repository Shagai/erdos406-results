import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! Finite character sums for an arc with an arbitrary real midpoint. The angle
in `phase` is measured in radians. All sums here are unnormalized. -/
noncomputable section
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace Erdos406.Counting

def phase (x : ℝ) : ℂ := exp ((x : ℂ) * I)

@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

lemma phase_nat_mul (n : ℕ) (x : ℝ) : phase ((n:ℝ)*x) = phase x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, phase_add, ih, pow_succ]

@[simp] lemma abs_phase (x : ℝ) : Complex.abs (phase x) = 1 :=
  Complex.abs_exp_ofReal_mul_I x

lemma phase_period (x : ℝ) (n : ℤ) : phase (x + n * (2*Real.pi)) = phase x := by
  rw [phase_add]
  suffices phase (↑n * (2 * Real.pi)) = 1 by rw [this, mul_one]
  unfold phase
  push_cast
  rw [mul_assoc]
  exact Complex.exp_int_mul_two_pi_mul_I n

/- The chord at angle 2x has length 2|sin x|. Squaring avoids a
division at the origin. -/
lemma abs_phase_sub_one (x : ℝ) : Complex.abs (phase (2*x)-1) = 2*|Real.sin x| := by
  have hs := Complex.normSq_sub (phase (2*x)) 1
  rw [Complex.normSq_eq_abs, Complex.normSq_eq_abs (phase _), abs_phase] at hs
  simp only [Complex.normSq_one, map_one, mul_one, phase, Complex.exp_ofReal_mul_I_re,
    Real.cos_two_mul, one_pow] at hs
  have hc := Real.sin_sq_add_cos_sq x
  have ha := _root_.sq_abs (Real.sin x)
  change Complex.abs (phase (2*x)-1)^2 = _ at hs
  apply (sq_eq_sq (Complex.abs.nonneg _) (by positivity)).mp
  linarith only [hs, hc, ha]

def geom (K : ℕ) (z : ℂ) : ℂ := ∑ j ∈ range K, z^j

/-- Jordan's inequality gives a uniform lower bound on the central arc,
including its midpoint. -/
theorem geom_lower (K : ℕ) (x : ℝ) (hx : |(K:ℝ)*x| ≤ Real.pi/2) :
    2 / Real.pi * K ≤ Complex.abs (geom K (phase (2*x))) := by
  by_cases h : x=0
  · subst x
    simp only [mul_zero, phase_zero, geom, one_pow, sum_const, card_range, nsmul_eq_mul,
      mul_one, Complex.abs_natCast]
    calc
      2 / Real.pi * K ≤ 1 * K := mul_le_mul_of_nonneg_right
        ((div_le_one Real.pi_pos).2 Real.two_le_pi) (Nat.cast_nonneg _)
      _ = _ := one_mul _
  have hg := congrArg Complex.abs (geom_sum_mul (phase (2*x)) K)
  change Complex.abs (geom K (phase (2*x)) * (phase (2*x)-1)) = _ at hg
  rw [map_mul, abs_phase_sub_one, ← phase_nat_mul, show (K:ℝ)*(2*x)=2*(K*x) by ring,
    abs_phase_sub_one] at hg
  have hj := Real.mul_abs_le_abs_sin hx
  rw [abs_mul, _root_.abs_of_nonneg (Nat.cast_nonneg K)] at hj
  have hb := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := x))
    (Complex.abs.nonneg (geom K (phase (2*x))))
  apply le_of_mul_le_mul_right _ (_root_.abs_pos.mpr h)
  linarith only [hg, hj, hb]

private lemma geom_step (z : ℂ) (hz : Complex.abs z = 1) (k : ℕ) :
    normSq (geom (k+1) z) = normSq (geom k z) + 1 +
      2 * ∑ j ∈ range k, (z^(j+1)).re := by
  have hunit : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_abs, hz]; norm_num
  have hcancel (j : ℕ) (hj : j < k) : z^k * conj (z^j) = z^(k-j) := by
    nth_rw 1 [show k = (k-j)+j by omega]
    rw [pow_add, mul_assoc, map_pow, ← mul_pow, hunit, one_pow, mul_one]
  rw [show geom (k+1) z = z^k + geom k z by rw [geom, sum_range_succ, add_comm]; rfl,
    Complex.normSq_add, Complex.normSq_eq_abs (z^k), map_pow, hz, one_pow, one_pow]
  have hcross : z^k * conj (geom k z) = ∑ j ∈ range k, z^(j+1) := by
    simp only [geom, map_sum, mul_sum]
    calc
      _ = ∑ j ∈ range k, z^((k-1-j)+1) := by
        apply sum_congr rfl
        intro j hj
        rw [hcancel j (mem_range.mp hj)]
        congr 1
        have := mem_range.mp hj
        omega
      _ = _ := sum_range_reflect (fun j => z^(j+1)) k
  rw [hcross, Complex.re_sum]
  ring

/-- The cost of all off-diagonal terms in a finite sample is controlled
by its positive-frequency character sums. Multiplicities are retained by
the sample index. -/
theorem geom_energy_le {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ s, Complex.abs (z i) = 1) (K : ℕ) :
    ∑ i ∈ s, normSq (geom K (z i)) ≤ (s.card:ℝ)*K +
      2*K * ∑ j ∈ range (K-1), Complex.abs (∑ i ∈ s, (z i)^(j+1)) := by
  induction K with
  | zero => simp [geom]
  | succ k ih =>
    let F := fun j : ℕ => Complex.abs (∑ i ∈ s, (z i)^(j+1))
    have hstep : ∑ i ∈ s, normSq (geom (k+1) (z i)) =
        (∑ i ∈ s, normSq (geom k (z i))) + s.card +
        2 * ∑ j ∈ range k, (∑ i ∈ s, (z i)^(j+1)).re := by
      simp_rw [Complex.re_sum]
      rw [sum_comm (s := range k) (t := s), mul_sum]
      simp only [← sum_add_distrib, ← sum_const, ← Nat.smul_one_eq_cast]
      calc
        _ = ∑ i ∈ s, (normSq (geom k (z i)) + 1 +
            2 * ∑ j ∈ range k, ((z i)^(j+1)).re) :=
          sum_congr rfl (fun i hi => geom_step _ (hz i hi) _)
        _ = _ := by simp [sum_add_distrib]
    have hF : (∑ j ∈ range k, (∑ i ∈ s, (z i)^(j+1)).re) ≤ ∑ j ∈ range k, F j :=
      sum_le_sum (fun j _ => Complex.re_le_abs _)
    have hsub : (∑ j ∈ range (k-1), F j) ≤ ∑ j ∈ range k, F j :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le ..))
        (fun j _ _ => Complex.abs.nonneg _)
    rw [hstep, Nat.add_sub_cancel, Nat.cast_succ]
    change _ ≤ _ + _ * ∑ j ∈ range k, F j
    change _ ≤ _ + _ * ∑ j ∈ range (k-1), F j at ih
    nlinarith [mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg k)]

/-- A sampled angle belongs to the centered arc if it has a lift in the
stated half-width. The integer winding number allows an arc to cross zero. -/
def OnArc (v b w : ℝ) : Prop := ∃ n : ℤ, |v-b-n| ≤ w

/-- The centered arc estimate for equally weighted samples on the circle.
The Fourier coefficients in the conclusion are independent of the center. -/
theorem arc_count_le {ι : Type*} (s A : Finset ι) (u : ι → ℝ)
    (b : ℝ) (K : ℕ) (hK : 0 < K) (hA : A ⊆ s)
    (harc : ∀ i ∈ A, OnArc (u i) b (1/(2*K))) :
    (A.card:ℝ) * (2 / Real.pi * K)^2 ≤ (s.card:ℝ)*K + 2*K *
      ∑ j ∈ range (K-1), Complex.abs (∑ i ∈ s, phase (2*Real.pi*u i)^(j+1)) := by
  let z := fun i => phase (2*Real.pi*(u i-b))
  have hKr : 0 < (K:ℝ) := by exact_mod_cast hK
  have hpoint (i : ι) (hi : i ∈ A) : (2 / Real.pi * K)^2 ≤ normSq (geom K (z i)) := by
    obtain ⟨n, hn⟩ := harc i hi
    let x := Real.pi*(u i-b-n)
    have hx : |(K:ℝ)*x| ≤ Real.pi/2 := by
      dsimp [x]
      rw [abs_mul, abs_mul, _root_.abs_of_pos hKr, _root_.abs_of_pos Real.pi_pos]
      calc
        _ ≤ K*(Real.pi*(1/(2*K))) := by gcongr
        _ = _ := by field_simp; ring
    have hz : z i = phase (2*x) := by
      dsimp [z, x]
      rw [← phase_period (2*(Real.pi*(u i-b-n))) n]
      congr 1
      ring
    rw [hz, Complex.normSq_eq_abs]
    exact pow_le_pow_left (by positivity) (geom_lower _ _ hx) _
  have hl : (A.card:ℝ) * (2 / Real.pi * K)^2 ≤ ∑ i ∈ s, normSq (geom K (z i)) := by
    calc
      _ = ∑ _i ∈ A, (2 / Real.pi * K)^2 := by simp
      _ ≤ ∑ i ∈ A, normSq (geom K (z i)) := sum_le_sum hpoint
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hA (fun i _ _ => normSq_nonneg _)
  have hsum (j : ℕ) : Complex.abs (∑ i ∈ s, z i ^ j) =
      Complex.abs (∑ i ∈ s, phase (2*Real.pi*u i)^j) := by
    have he (i : ι) : z i = phase (-(2*Real.pi*b)) * phase (2*Real.pi*u i) := by
      rw [← phase_add]
      dsimp only [z]
      congr 1
      ring
    simp_rw [he, mul_pow]
    rw [← mul_sum, map_mul, map_pow, abs_phase, one_pow, one_mul]
  exact hl.trans (by simpa only [hsum] using geom_energy_le s z (fun i _ => abs_phase _) K)

end Erdos406.Counting
