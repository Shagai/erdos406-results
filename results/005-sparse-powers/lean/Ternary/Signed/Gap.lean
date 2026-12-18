import Ternary.Signed.Prefix
import Ternary.Gap

/-! The loss for independently cleared heights is absorbed by a longer
denominator in the third logarithm. -/
namespace Ternary.Signed
open Word Forms Real Finset
variable {W u w v z j : ℕ} {P Q : Finset ℕ} {f g : ℕ → ℤ}

theorem extra (hv : 3*W ≤ v) : 2^v*3^W ≤ (3:ℕ)^v := by
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le hv
  rw [he,pow_add,pow_add 3,pow_mul,pow_mul,mul_right_comm,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

theorem top_difference (hf : Admissible W P f) (hg : Admissible W Q g)
    (he : total Q g = 2^v * total P f) (hp : Top P u) (hq : Top Q w)
    (hv : 4*W ≤ v) : u+W ≤ w ∧ w-u ≤ v := by
  have hx := hf.lower hp.1
  have hy := hg.lower hq.1
  have hxu := hf.upper (k := u+1) (fun i hi => Nat.lt_succ_of_le (hp.2 i hi))
  have hyu := hg.upper (k := w+1) (fun i hi => Nat.lt_succ_of_le (hq.2 i hi))
  rw [size_eq he,mul_left_comm] at hy hyu
  have hb : (3:ℕ)^(2*W) ≤ 2^v := by
    have h0 : (3:ℕ)^(2*W) ≤ (2^2)^(2*W) := Nat.pow_le_pow_left (by decide) _
    apply h0.trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 3^(2*W+u) < (3:ℕ)^(W+(w+1)) := by
    rw [pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul hb hx.le) hyu
  have h2 : (3:ℕ)^w < 3^(v+(u+1)) := by
    have ht := Nat.mul_le_mul_left (2^v) hxu.le
    rw [pow_add 3 W,← mul_assoc (2^v) (3^W)] at ht
    rw [pow_add]
    exact hy.trans_le (ht.trans (Nat.mul_le_mul_right _ (extra (by omega : 3*W ≤ v))))
  have h3 := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ) < 3)).mp h1
  have h4 := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ) < 3)).mp h2
  omega

theorem conflict {A B d : ℕ} (hw : 0 < W) (hz : 256*W ≤ z)
    (hn : linear v d A B ≠ 0)
    (hl : -(260000000000 * ((j:ℝ)+4) * ((z+2*W:ℕ):ℝ)) < log |linear v d A B|)
    (hu : |linear v d A B| ≤ (3:ℝ)^(W+2)/3^(stop j z)) : False := by
  have hr := log_le_log (abs_pos.mpr hn) hu
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at hr
  have ha : 260000000000*((j:ℝ)+4)*((z+2*W:ℕ):ℝ) + 2*(W+2:ℝ) ≤ (stop j z:ℝ) := by
    have hm : 1 ≤ multiplier j := by unfold multiplier; omega
    rw [stop,Nat.cast_mul,Nat.cast_sub hm]
    unfold multiplier
    push_cast
    have h : 256*(W:ℝ) ≤ z := by exact_mod_cast hz
    have h' : (1:ℝ) ≤ W := by exact_mod_cast hw
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) j),
      show 0 ≤ (j:ℝ)*W by positivity]
  have hb := mul_le_mul_of_nonneg_left log_three.1.le (Nat.cast_nonneg (stop j z))
  have hc := mul_le_mul_of_nonneg_left log_three.2 (Nat.cast_nonneg (α := ℝ) (W+2))
  push_cast at *
  linarith [Nat.cast_nonneg (α := ℝ) W]

theorem gap (hf : Admissible W P f) (hg : Admissible W Q g) (he : total Q g = 2^v * total P f)
    (hp : Top P u) (hq : Top Q w) (hw : 0 < W) (hz : 256*W ≤ z) (hv : 4*z ≤ v)
    (hscale : (v:ℝ)/(z:ℝ) ≤ 4*(5/2:ℝ)^j)
    (hP : ∀ i ∈ P, z ≤ u-i → stop j z ≤ u-i)
    (hQ : ∀ i ∈ Q, z ≤ w-i → stop j z ≤ w-i) : False := by
  obtain ⟨A,ha,_,hau,hpa⟩ := leading hf hp (by omega : 0 < z) hP
  obtain ⟨B,hb,hbl,hbu,hqb⟩ := leading hg hq (by omega : 0 < z) hQ
  obtain ⟨huw,hd⟩ := top_difference hf hg he hp hq (by omega)
  let D := B*3^W
  have hd0 : 0 < D := by unfold D; positivity
  have hsmall : A < 4*D := by
    rw [pow_add,mul_comm (3^W)] at hau
    have ht := Nat.mul_le_mul_right (3^W) hbl.le
    unfold D
    linarith
  have heu : A < 3^(z+2*W) :=
    lt_of_lt_of_le (show A < 3^(W+z) by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  have hdu : D < 3^(z+2*W) := by
    rw [show z+2*W = W+z+W by omega,pow_add _ (W+z)]
    exact Nat.mul_lt_mul_of_pos_right (show B < 3^(W+z) by omega) (by positivity)
  have hlim : D < 2^v := by
    have h := Nat.pow_le_pow_left (by decide : 3 ≤ (2:ℕ)^2) (z+2*W)
    rw [← pow_mul] at h
    exact hdu.trans_le (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hn := linear_ne (d := w-u-W) ha hd0 hlim
  have hc : (v:ℝ)/↑(z+2*W:ℕ) ≤ 4*(5/2:ℝ)^j := by
    apply le_trans _ hscale
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < z))
      (by exact_mod_cast (by omega : z ≤ z+2*W))
  have hl := form_bound (by omega : 2 ≤ z+2*W) ha hd0 heu hdu hsmall (by omega) (by omega) hc hn
  apply conflict hw hz hn hl
  have hx := hf.pos (show P.Nonempty from ⟨u,hp.1⟩)
  have heq : log (size Q g) = (v:ℝ)*log 2 + log (size P f) := by
    rw [size_eq he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) (by positivity),log_pow]
  have hD : log D = log B + (W:ℝ)*log 3 := by
    unfold D
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity) (by positivity),log_pow]
  unfold linear
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),hD,show W+2 = (W+1)+1 by omega,pow_succ,mul_div_right_comm]
  rw [abs_le] at hpa hqb ⊢
  have hh : 0 ≤ (3:ℝ)^(W+1)/3^(stop j z) := by positivity
  constructor <;> linarith

end Ternary.Signed
