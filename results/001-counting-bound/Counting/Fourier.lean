import Counting.Fejer
import Counting.Prefix
import Counting.TransferRows
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Factorization of the affine block character sum across the independent
upper clean digits. We keep the (unnormalized) character sum throughout. -/
noncomputable section
namespace Erdos406.Counting
open Finset
open Complex (I)

private lemma abs_one_add_phase (x : ℝ) :
    Complex.abs (1 + phase (2*x)) = 2 * |Real.cos x| := by
  have hs := Complex.normSq_add (phase (2*x)) 1
  rw [Complex.normSq_eq_abs, Complex.normSq_eq_abs (phase _), abs_phase] at hs
  simp only [Complex.normSq_one, map_one, mul_one, phase, Complex.exp_ofReal_mul_I_re,
    Real.cos_two_mul, one_pow] at hs
  change Complex.abs (phase (2*x)+1)^2 = _ at hs
  rw [add_comm]
  apply (sq_eq_sq (Complex.abs.nonneg _) (by positivity)).mp
  linarith only [hs, sq_abs (Real.cos x)]

private lemma phase_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    phase (∑ i ∈ s, a i) = ∏ i ∈ s, phase (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, phase_add, ih]

theorem clean_word_character (h t : ℕ) :
    Complex.abs (∑ w : Word h, phase (2*Real.pi*t*wordVal w/(3:ℝ)^h)) =
    (2:ℝ)^h * Transfer.R h t := by
  classical
  let x := fun j : Fin h => Real.pi * (t / (3:ℝ)^(h-j.val))
  let f := fun (j : Fin h) (b : Bool) => if b then phase (2*x j) else 1
  have hphase (w : Word h) :
      phase (2*Real.pi*t*wordVal w/(3:ℝ)^h) = ∏ j, f j (w j) := by
    have he : 2*Real.pi*t*wordVal w/(3:ℝ)^h =
        ∑ j : Fin h, (if w j then 2*x j else 0) := by
      rw [wordVal, Nat.cast_sum, mul_sum, sum_div]
      apply sum_congr rfl
      intro j _
      dsimp only [x]
      cases w j <;> simp
      rw [show (3:ℝ)^h = 3^j.val * 3^(h-j.val) by rw [← pow_add]; congr 1; omega]
      field_simp
      ring
    rw [he, phase_sum]
    apply prod_congr rfl
    intro j _
    cases w j <;> simp [f]
  simp_rw [hphase]
  rw [← Fintype.prod_sum f, map_prod]
  have hterm (j : Fin h) : Complex.abs (∑ b : Bool, f j b) = 2*|Real.cos (x j)| := by
    simpa [Fintype.sum_bool, f, add_comm] using abs_one_add_phase (x j)
  simp_rw [hterm]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  congr 1
  let F := fun j : Fin h => |Real.cos (Real.pi*((t:ℝ)/3^(j.val+1)))|
  calc
    _ = ∏ j : Fin h, F (Fin.revPerm j) := by
      apply prod_congr rfl
      intro j _
      dsimp [F, x, Fin.revPerm, Fin.rev]
      rw [show h-(j.val+1)+1=h-j.val by omega]
    _ = ∏ j : Fin h, F j := Equiv.prod_comp Fin.revPerm F
    _ = _ := Fin.prod_univ_eq_prod_range (fun j => |Real.cos (Real.pi*((t:ℝ)/3^(j+1)))|) h

private theorem char_val {q : ℕ} [NeZero q] (a : ZMod q) :
    ZMod.stdAddChar a = phase (2*Real.pi*a.val/q) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  unfold phase
  push_cast
  congr 1
  ring

private theorem char_nat {q : ℕ} [NeZero q] (n : ℕ) :
    ZMod.stdAddChar (n : ZMod q) = phase (2*Real.pi*n/q) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  unfold phase
  push_cast
  congr 1
  ring

/-- At fixed low word the offset is a phase of modulus one. -/
theorem affine_word_character (h t : ℕ) (d : Word h) :
    Complex.abs (∑ z : Word h, phase (2*Real.pi*((block h (d,z)).val : ℝ)/(3:ℝ)^h)^t) =
    (2:ℝ)^h * Transfer.R h (t*(slope d : ZMod (3^h)).val) := by
  let a := (slope d : ZMod (3^h))
  let χ := ZMod.stdAddChar (N := 3^h)
  let c := χ (-((t : ZMod (3^h))*a*(offset d)))
  have hc : Complex.abs c = 1 := by simp only [c, χ, char_val, abs_phase]
  have he (z : Word h) : phase (2*Real.pi*((block h (d,z)).val : ℝ)/(3:ℝ)^h)^t =
      c * phase (2*Real.pi*(t*a.val)*wordVal z/(3:ℝ)^h) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 3), ← Nat.cast_pow, ← char_val,
      ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    have hb : (t:ZMod (3^h)) * block h (d,z) =
        -(t*a*(offset d)) + ↑(t*a.val*wordVal z : ℕ) := by
      simp only [Nat.cast_mul, ZMod.natCast_zmod_val, block, a]
      ring
    rw [hb, AddChar.map_add_eq_mul, char_nat]
    dsimp only [c, χ]
    push_cast
    ring_nf
  simp_rw [he]
  rw [← mul_sum, map_mul, hc, one_mul]
  simpa only [Nat.cast_mul] using clean_word_character h (t*a.val)

/-- One positive-frequency coefficient, summed over every ordered prefix pair. -/
theorem block_character_le (h t : ℕ) :
    Complex.abs (∑ w : Word h × Word h, phase (2*Real.pi*((block h w).val : ℝ)/(3:ℝ)^h)^t) ≤
    (2:ℝ)^h * ∑ d : Word h, Transfer.R h (t*(slope d : ZMod (3^h)).val) := by
  rw [Fintype.sum_prod_type, mul_sum]
  refine (norm_sum_le (univ : Finset (Word h)) (fun d => ∑ z : Word h, phase (2*Real.pi*((block h (d,z)).val : ℝ)/(3:ℝ)^h)^t)).trans ?_
  apply sum_le_sum
  intro d _
  exact (affine_word_character h t d).le

end Erdos406.Counting
