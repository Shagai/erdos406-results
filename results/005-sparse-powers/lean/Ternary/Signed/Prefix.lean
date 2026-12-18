import Ternary.Signed.Word

/-! Leading blocks with signs. Estimate both logarithmic directions,
since a lower tail can have either sign. -/
namespace Ternary.Signed
open Finset Real Word
variable {W z b u : ℕ} {P : Finset ℕ} {f : ℕ → ℤ}

theorem error_bound {U V Y : ℕ} (he : U ≤ V + Y) (hu : 0 < U)
    (hv : 3^u < 2*V) (hy : 2*Y * 3^b < 3^(W+u+1)) :
    log U - log V ≤ (3:ℝ)^(W+1)/3^b := by
  have ht : Y * 3^b ≤ 3^(W+1)*V := by
    have hn := Nat.mul_le_mul_left (3^(W+1)) hv.le
    rw [← pow_add,show W+1+u = W+u+1 by omega, mul_left_comm _ 2] at hn
    rw [mul_assoc] at hy
    omega
  have hp : (0:ℝ) < V := by
    have hh : 0 < 2*V := lt_of_le_of_lt (Nat.zero_le _) hv
    exact_mod_cast (by omega : 0 < V)
  have hu' : (0:ℝ) < U := by exact_mod_cast hu
  have hr := log_le_sub_one_of_pos (show (0:ℝ) < (U:ℝ)/V by positivity)
  rw [log_div hu'.ne' hp.ne'] at hr
  have hh := div_le_div_of_nonneg_right (show (U:ℝ) ≤ V+(Y:ℝ) by exact_mod_cast he) hp.le
  rw [add_div,div_self hp.ne'] at hh
  have hm : (Y:ℝ)/V ≤ 3^(W+1)/(3:ℝ)^b :=
    (div_le_div_iff₀ hp (by positivity)).mpr (by exact_mod_cast ht)
  linarith

theorem leading (hf : Admissible W P f) (hp : Top P u) (hz : 0 < z)
    (hgap : ∀ i ∈ P, z ≤ u-i → b ≤ u-i) :
    ∃ A : ℕ, 0 < A ∧ 3^z < 6*A ∧ 2*A < 3^(W+z) ∧
    |log (size P f) - (log A + ((u:ℝ)+1-z)*log 3)| ≤ (3:ℝ)^(W+1)/3^b := by
  let k := u+1-z
  let H := above P k
  let T := below P k
  let X := size H f
  let Y := size T f
  have ht : Top H u := ⟨mem_above.mpr ⟨hp.1,by omega⟩,fun i hi => hp.2 i (above_sub _ _ hi)⟩
  have hH : Admissible W H f := hf.mono (above_sub _ _)
  have hx : 3^u < 2*X := hH.lower ht.1
  have hxu : 2*X < 3^(W+(u+1)) := hH.upper fun i hi => Nat.lt_succ_of_le (ht.2 i hi)
  have hy : 2*Y * 3^b < 3^(W+u+1) := by
    by_cases hb : b ≤ u
    · have hhi : 2*Y < 3^(W+(u-b+1)) := by
        apply (hf.mono (below_sub _ _)).upper
        intro i hi
        obtain ⟨hi,hi'⟩ := mem_below.mp hi
        have := hgap i hi (by omega)
        omega
      apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hhi (by positivity : 0 < 3^b))
      rw [← pow_add,show W+(u-b+1)+b = W+u+1 by omega]
    have he : T = ∅ := by
      refine eq_empty_of_forall_notMem fun i hi => ?_
      obtain ⟨hi,hi'⟩ := mem_below.mp hi
      have := hgap i hi (by omega)
      omega
    simp only [Y,he,size,total,sum_empty,Int.natAbs_zero,mul_zero,zero_mul]
    positivity
  have hd : 3^(u+1) ∣ X*3^z := by
    have ht' : (3:ℤ)^(u+1) ∣ total H f*3^z := by
      unfold total
      rw [sum_mul]
      apply dvd_sum
      intro i hi
      have hk := (mem_above.mp hi).2
      rw [mul_assoc,← pow_add]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (show u+1 ≤ i+z by omega)) _
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at ht'
    exact ht'
  obtain ⟨A,hA⟩ := hd
  have ha : 3^z < 6*A := by
    have h := Nat.mul_lt_mul_of_pos_right hx (by positivity : 0 < 3^z)
    rw [mul_assoc 2,hA,pow_succ] at h
    apply Nat.lt_of_mul_lt_mul_left (a := 3^u)
    linarith
  have hu : 2*A < 3^(W+z) := by
    have h := Nat.mul_lt_mul_of_pos_right hxu (by positivity : 0 < 3^z)
    rw [mul_assoc 2,hA,pow_add 3 W] at h
    apply Nat.lt_of_mul_lt_mul_left (a := 3^(u+1))
    rw [pow_add 3 W]
    linarith
  have hpos : 0 < A := by
    have hh : 0 < 6*A := lt_of_le_of_lt (Nat.zero_le _) ha
    omega
  have hx' := hH.pos (show H.Nonempty from ⟨u,ht.1⟩)
  have hx0 : (0:ℝ) < X := by exact_mod_cast hx'
  have ha' : (0:ℝ) < A := by exact_mod_cast hpos
  have hl : log A + ((u:ℝ)+1-z)*log 3 = log X := by
    have hc : (X:ℝ)*3^z = (3:ℝ)^(u+1)*A := by exact_mod_cast hA
    have he := congrArg Real.log hc
    rw [log_mul hx0.ne' (by positivity),log_mul (by positivity) ha'.ne',log_pow,log_pow] at he
    push_cast at he
    linarith
  refine ⟨A,hpos,ha,hu,?_⟩
  rw [hl]
  have eq : total P f = total T f + total H f := parts P f k
  apply abs_le.mpr
  constructor
  · rw [neg_le,neg_sub]
    apply error_bound _ hx' (hf.lower hp.1) hy
    have h := Int.natAbs_sub_le (total P f) (total T f)
    rw [show total P f - total T f = total H f by rw [eq]; abel] at h
    exact h
  · apply error_bound _ (hf.pos ⟨u,hp.1⟩) hx hy
    unfold size
    rw [eq,add_comm]
    exact Int.natAbs_add_le _ _

end Ternary.Signed
