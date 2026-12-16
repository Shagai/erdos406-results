import Counting.PairRows
import Counting.Prefix
import Counting.ConductorRows

/-! Conditional rows for the actual inverse slopes of the clean ternary prefix. -/
noncomputable section
namespace Erdos406.Counting.Transfer
open Finset

abbrev slopeVal {h : ℕ} (d : Word h) : ℕ := (slope d : ZMod (3^h)).val

private theorem inv_congr {m a b v w : ℕ} (ha : a*v ≡ 1 [MOD m])
    (hb : b*w ≡ 1 [MOD m]) (h : a ≡ b [MOD m]) : v ≡ w [MOD m] := by
  calc
    v ≡ (b*w)*v [MOD m] := by simpa using hb.symm.mul_right v
    _ ≡ (a*v)*w [MOD m] := by simpa only [mul_assoc, mul_left_comm, mul_comm]
        using (h.symm.mul_right (v*w))
    _ ≡ w [MOD m] := by simpa using ha.mul_right w

private theorem slope_inverse {h k : ℕ} (hk : k ≤ h) (d : Word h) :
    ((1 + 3*wordVal d)*liftCoeff h)*slopeVal d ≡ 1 [MOD 3^k] := by
  apply Nat.ModEq.of_dvd (pow_dvd_pow 3 hk)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
  let u := slopeUnit h (wordVal d) (liftCoeff h) (liftCoeff_spec h).2
  change (u : ZMod (3^h)) * (↑(u⁻¹) : ZMod (3^h)) = 1
  exact u.mul_inv

/-- At depth k+1, reductions of a primitive-frequency slope coincide exactly when
the original words agree modulo 3^k. -/
theorem slope_congruence {h k t : ℕ} (hk : k+1 ≤ h) (ht : ¬ 3 ∣ t) (d e : Word h) :
    (t*slopeVal d ≡ t*slopeVal e [MOD 3^(k+1)]) ↔
      wordVal d ≡ wordVal e [MOD 3^k] := by
  let m := 3^(k+1)
  let c := liftCoeff h
  let a := (1+3*wordVal d)*c
  let b := (1+3*wordVal e)*c
  have ht' : Nat.Coprime m t := (Nat.prime_three.coprime_iff_not_dvd.mpr ht).pow_left _
  have hc3 : ¬ 3 ∣ c := by have hh := (liftCoeff_spec h).2; dsimp [c]; omega
  have hc' : Nat.Coprime m c := (Nat.prime_three.coprime_iff_not_dvd.mpr hc3).pow_left _
  have ha : a*slopeVal d ≡ 1 [MOD m] := slope_inverse hk d
  have hb : b*slopeVal e ≡ 1 [MOD m] := slope_inverse hk e
  constructor
  · intro hte
    have huv := Nat.ModEq.cancel_left_of_coprime ht' hte
    have hden : a ≡ b [MOD m] := inv_congr (by simpa [mul_comm] using ha)
      (by simpa [mul_comm] using hb) huv
    have hv := Nat.ModEq.cancel_right_of_coprime hc' hden
    have hdv := hv.add_left_cancel' 1
    exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (by simpa only [pow_succ',m] using hdv)
  · intro hw
    have hdv : 3*wordVal d ≡ 3*wordVal e [MOD m] := by simpa only [m,pow_succ'] using hw.mul_left' 3
    exact (inv_congr ha hb ((hdv.add_left 1).mul_right c)).mul_left t

/-- Flipping one trit pairs all equally weighted words. -/
def flipWord {h : ℕ} (i : Fin h) : Word h ≃ Word h where
  toFun d j := if j=i then !(d j) else d j
  invFun d j := if j=i then !(d j) else d j
  left_inv d := by funext j; by_cases he : j=i <;> simp [he]
  right_inv d := by funext j; by_cases he : j=i <;> simp [he]

theorem flip_word_step {h : ℕ} (i : Fin h) (d : Word h) :
    wordVal (flipWord i d) = wordVal d + 3^i.val ∨
      wordVal d = wordVal (flipWord i d) + 3^i.val := by
  classical
  let T (e : Word h) (j : Fin h) : ℕ := if e j then 3^j.val else 0
  have hs : ∑ j ∈ univ.erase i, T (flipWord i d) j = ∑ j ∈ univ.erase i, T d j := by
    apply sum_congr rfl
    intro j hj
    simp [T, flipWord, (mem_erase.mp hj).1]
  change (∑ j, T (flipWord i d) j) = (∑ j, T d j) + _ ∨ _
  unfold wordVal
  change _ ∨ (∑ j, T d j) = (∑ j, T (flipWord i d) j) + _
  rw [← univ.sum_erase_add (T (flipWord i d)) (mem_univ i), ← univ.sum_erase_add (T d)
    (mem_univ i), hs]
  cases hd : d i <;> simp [T, flipWord, hd]

private theorem trit_separation (k a b : ℕ) (hh : a = b+3^k ∨ b = a+3^k) :
    (a ≡ b [MOD 3^k]) ∧ ¬ (a ≡ b [MOD 3^(k+1)]) := by
  have direct (x : ℕ) : (x+3^k ≡ x [MOD 3^k]) ∧ ¬ (x+3^k ≡ x [MOD 3^(k+1)]) := by
    constructor
    · simp [Nat.ModEq]
    · intro he
      have he' : 3^k ≡ 0 [MOD 3^(k+1)] := Nat.ModEq.add_left_cancel' x (by simpa using he)
      have hd := Nat.modEq_zero_iff_dvd.mp he'
      have hp : 0 < 3^k := by positivity
      have hlt : 3^k < 3^(k+1) := by rw [pow_succ]; omega
      exact (not_le_of_gt hlt) (Nat.le_of_dvd hp hd)
  rcases hh with rfl | rfl
  · exact direct _
  · exact ⟨(direct _).1.symm,fun e => (direct _).2 e.symm⟩

/-- Contract the upper b levels at a fixed primitive frequency, without averaging
away the low cosine product. -/
theorem conditional_slope_sum {h r b t : ℕ} (hr : 1 ≤ r) (hh : r+b ≤ h) (ht : ¬ 3 ∣ t) :
    ∑ d : Word h, R (r+b) (t*slopeVal d) ≤
      ((5/4)*L^b)*∑ d : Word h, R r (t*slopeVal d) := by
  apply pair_sum_iterate
  intro j hj htop
  obtain ⟨k, rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
  let i : Fin h := ⟨k, by omega⟩
  refine ⟨flipWord i, ?_, ?_⟩
  · intro d
    apply (slope_congruence (by omega) ht _ _).2
    exact (trit_separation k _ _ (flip_word_step i d)).1.symm
  · intro d he
    have hv := (slope_congruence (k := k+1) (by omega) ht d (flipWord i d)).1 he
    exact (trit_separation k _ _ (flip_word_step i d)).2 hv.symm

private theorem unit_row_eq (r B : ℕ) (hB : Nat.Coprime (3^r) B) :
    ∑ t ∈ range (3^r), R r (t*B) = ∑ t ∈ range (3^r), R r t := by
  let f (t : Fin (3^r)) : Fin (3^r) := ⟨t.val*B % 3^r, Nat.mod_lt _ (by positivity)⟩
  have hfi : Function.Injective f := by
    intro a b he
    have hm : a.val*B ≡ b.val*B [MOD 3^r] := congrArg Fin.val he
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using
      Nat.ModEq.cancel_right_of_coprime hB hm)
  let e := Equiv.ofBijective f ⟨hfi, Finite.surjective_of_injective hfi⟩
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ t, R r ((e t).val) := sum_congr rfl (fun i _ => (R_mod r (i.val*B)).symm)
    _ = _ := Equiv.sum_comp e (fun t => R r t.val)

private theorem low_primitive_row {h j : ℕ} (hh : j+1 ≤ h) (d : Word h) :
    ∑ t ∈ range (3^j), (R (j+1) ((3*t+1)*slopeVal d) +
      R (j+1) ((3*t+2)*slopeVal d)) ≤ (5/4)*(3*S)^(j+1) := by
  have hcop : Nat.Coprime (3^(j+1)) (slopeVal d) :=
    (ZMod.val_coe_unit_coprime (slope d)).symm.coprime_dvd_left (pow_dvd_pow _ hh)
  calc
    _ ≤ ∑ t ∈ range (3^j), ((R (j+1) ((3*t)*slopeVal d) + R (j+1) ((3*t+1)*slopeVal d)) +
        R (j+1) ((3*t+2)*slopeVal d)) := by
          apply sum_le_sum
          intro t _
          linarith only [R_nonneg (j+1) ((3*t)*slopeVal d)]
    _ = ∑ t ∈ range (3^(j+1)), R (j+1) (t*slopeVal d) := by
      rw [pow_succ' (3:ℕ), Erdos406.CountAudit.ternary_rows]
    _ = _ := unit_row_eq _ _ hcop
    _ ≤ _ := full_row_sum _

/-- The actual primitive-frequency row, for a fixed outer slope distribution.
The frequency cutoff is 3^(j+1) and the upper depth is b. -/
theorem primitive_row (b j h : ℕ) (hh : b+(j+1) ≤ h) :
    (∑ t ∈ range (3^j), ((∑ d : Word h, R (b+j+1) ((3*t+1)*slopeVal d)) +
        ∑ d : Word h, R (b+j+1) ((3*t+2)*slopeVal d))) ≤
      (2:ℝ)^h * (25/16) * L^b * (3*S)^(j+1) := by
  let A := (5/4)*L^b
  have hc (t : ℕ) (ht : ¬ 3 ∣ t) :
      ∑ d : Word h, R (b+j+1) (t*slopeVal d) ≤ A*∑ d : Word h, R (j+1) (t*slopeVal d) := by
    rw [show b+j+1 = (j+1)+b by omega]
    exact conditional_slope_sum (by omega) (by omega) ht
  have hrows := sum_le_sum (s := range (3^j)) (fun t _ =>
    add_le_add (hc (3*t+1) (by omega)) (hc (3*t+2) (by omega)))
  apply hrows.trans
  simp_rw [← mul_add, ← mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  have hlow := sum_le_sum (s := (univ : Finset (Word h))) (fun d _ => low_primitive_row (j := j) (by omega) d)
  have hcard : Fintype.card (Word h) = 2^h := by simp [Word]
  simp only [sum_const, card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hlow
  calc
    _ ≤ A * ((2:ℝ)^h*((5/4)*(3*S)^(j+1))) := mul_le_mul_of_nonneg_left hlow (by dsimp [A,L]; positivity)
    _ = _ := by dsimp [A]; ring

end Erdos406.Counting.Transfer
