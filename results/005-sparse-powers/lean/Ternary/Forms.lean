import Ternary.Constants
import Mathlib.Tactic.FinCases

/-! Three logarithms. Dividing the last rational by four keeps its
logarithm nonzero even when the normalized prefixes coincide. -/
namespace Ternary.Forms
open Real Matveev Height

noncomputable def linear (v d A B : ℕ) : ℝ :=
  (v:ℝ) * log 2 - (d:ℝ) * log 3 + (log A - log B)

theorem small_height {A B z : ℕ} (hz : 2 ≤ z) (ha : 0 < A) (hb : 0 < B)
    (hau : A < 3^z) (hbu : B < 3^z) :
    logHeight₁ ((A:ℚ)/B/4) ≤ 4*(z:ℝ) := by
  have upper (n : ℕ) (hn : 0 < n) (hu : n < 3^z) :
      logHeight₁ (n:ℚ) ≤ 1.2*(z:ℝ) := by
    rw [height_nat n hn]
    have he := log_le_log (Nat.cast_pos.mpr hn) (show (n:ℝ) ≤ 3^z by exact_mod_cast hu.le)
    rw [log_pow] at he
    linarith [mul_le_mul_of_nonneg_left log_three.2 (Nat.cast_nonneg z)]
  have h4 : logHeight₁ (4:ℚ) ≤ 2 := by
    have he := height_nat 4 (by decide)
    norm_num at he
    linarith [log_le_half 4 (by norm_num)]
  rw [div_eq_mul_inv,div_eq_mul_inv]
  apply le_trans (logHeight₁_mul_le _ _)
  rw [logHeight₁_inv]
  have h := logHeight₁_mul_le (A:ℚ) ((B:ℚ)⁻¹)
  rw [logHeight₁_inv] at h
  have hz' : (2:ℝ) ≤ z := by exact_mod_cast hz
  linarith [upper A ha hau, upper B hb hbu]

theorem form_bound {v d A B z j : ℕ}
    (hz : 2 ≤ z) (ha : 0 < A) (hb : 0 < B)
    (hau : A < 3^z) (hbu : B < 3^z) (hsmall : A < 4*B)
    (hd : d ≤ v) (hv : z ≤ v) (hscale : (v:ℝ)/(z:ℝ) ≤ 4*(5/2:ℝ)^j)
    (hne : linear v d A B ≠ 0) :
    -(260000000000 * ((j:ℝ)+4) * (z:ℝ)) < log |linear v d A B| := by
  let σ := algebraMap ℚ ℂ
  let α : Fin 3 → ℚ := ![2,3,(A:ℚ)/B/4]
  let ℓ : Fin 3 → ℂ := fun i => ((log (α i:ℝ)):ℂ)
  let b : Fin 3 → ℤ := ![(v:ℤ)+2,-(d:ℤ),1]
  let W : Fin 3 → ℝ := ![1,2,4*(z:ℝ)]
  let r := (v:ℝ)/(z:ℝ)
  have ha' : (0:ℝ) < A := by exact_mod_cast ha
  have hb' : (0:ℝ) < B := by exact_mod_cast hb
  have hz' : (2:ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0:ℝ) < z := by linarith
  have hv' : (z:ℝ) ≤ v := by exact_mod_cast hv
  have hd' : (d:ℝ) ≤ v := by exact_mod_cast hd
  have hr : 1 ≤ r := (le_div_iff₀ hz0).mpr (by linarith)
  have hp (i) : 0 < (α i:ℝ) := by fin_cases i <;> simp [α]; positivity
  have hlog (i) : Complex.exp (ℓ i) = σ (α i) := by
    rw [show ℓ i = ((log (α i:ℝ)):ℂ) from rfl, ← Complex.ofReal_exp, exp_log (hp i)]
    simp [σ]
  have hn (i) : ℓ i ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have ht : (A:ℝ)/B/4 < 1 := by
      have hs : (A:ℝ) < 4*B := by exact_mod_cast hsmall
      rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ hb']
      linarith
    fin_cases i
    · simpa [α] using log_two.1.ne'
    · simpa [α] using (show 0 < log 3 by linarith [log_three.1]).ne'
    · simpa [α] using (log_neg (by positivity) ht).ne
  have heights (i) : logHeight₁ (α i) ≤ W i := by
    have hh2 := height_nat 2 (by decide)
    have hh3 := height_nat 3 (by decide)
    norm_num at hh2 hh3
    fin_cases i
    · change logHeight₁ (2:ℚ) ≤ 1
      linarith [log_two.2]
    · change logHeight₁ (3:ℚ) ≤ 2
      linarith [log_three.2]
    · exact small_height hz ha hb hau hbu
  have hW (i) : logHeight₁ (α i) ≤ W i ∧ ‖ℓ i‖ ≤ W i ∧ 0.16 ≤ W i := by
    refine ⟨heights i,?_,?_⟩
    · unfold ℓ
      rw [Complex.norm_real,Real.norm_eq_abs]
      have ht : ‖σ (α i)‖ = |(α i:ℝ)| := by simp [σ]
      have h1 := log_norm_le_logHeight₁ σ (α i)
      have h2 := neg_logHeight₁_le_log_norm σ (α i)
      rw [ht,log_abs] at h1 h2
      exact (abs_le.mpr ⟨h2,h1⟩).trans (heights i)
    · fin_cases i <;> norm_num [W]; linarith
  have hbw (i) : (|b i|:ℝ)*W i ≤ r*W 2 := by
    have he : r*(4*z) = 4*(v:ℝ) := by unfold r; field_simp
    change _ ≤ r*(4*z)
    rw [he]
    fin_cases i <;> simp [b,W,abs_of_nonneg (by positivity : 0 ≤ (v:ℝ)+2)] <;> linarith
  have heq : ∑ i, (b i:ℂ)*ℓ i = ((linear v d A B):ℂ) := by
    have h4 : log 4 = 2*log 2 := by
      have hh := log_pow 2 2
      norm_num at hh
      exact hh
    rw [Fin.sum_univ_three]
    simp [b,ℓ,α,linear,log_div ha'.ne' hb'.ne',log_div (div_ne_zero ha'.ne' hb'.ne')
      (show (4:ℝ) ≠ 0 by norm_num),h4]
    ring
  have key := matveev_thm22 σ α ℓ hlog hn (fun _ _ => rfl) b W hW 2 r hr hbw
    (by rw [heq]; exact Complex.ofReal_ne_zero.mpr hne)
  have hchi : chi σ = 1 := chi_eq_one fun x => by simp [σ]
  rw [heq,Complex.norm_real,Real.norm_eq_abs,hchi,Fintype.card_fin,Module.finrank_self,
      Nat.cast_one,Nat.cast_ofNat,Fin.prod_univ_three] at key
  exact lt_of_le_of_lt (neg_le_neg (mat_constant (z := z) hr hscale)) key

end Ternary.Forms
