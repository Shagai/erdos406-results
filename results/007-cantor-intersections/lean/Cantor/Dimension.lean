import Cantor.Covers
import Cantor.Starts

/-! Main results. The equality is in Mathlib's Hausdorff dimension on ℤ_[3]. -/
noncomputable section
namespace TritCantor
open Erdos406Lab.Pressure
open scoped ENNReal

def Admissible (f g h : Form) : Prop :=
  f.slope ≠ g.slope ∧ f.slope ≠ h.slope ∧ g.slope ≠ h.slope ∧
  pre f.slope 1 = 1 ∧ pre g.slope 1 = 1 ∧ pre h.slope 1 = 1

def homogeneous (f g h : Form) : Prop := f.offset = 0 ∧ g.offset = 0 ∧ h.offset = 0

def spectrum (P : Form → Form → Form → Prop) : Set ℝ≥0∞ :=
  {r | ∃ f g h, Admissible f g h ∧ P f g h ∧ dimH (triple f g h) = r}

theorem affine_dimension {f g h : Form} (ha : Admissible f g h) {t : ℝ}
    (ht : DistanceRate 2 1 t) : dimH (triple f g h) ≤ exponent t := by
  obtain ⟨fg,fh,gh,hf,hg,hh⟩ := ha
  obtain ⟨_,h⟩ := three_forms fg fh gh (hf.trans hg.symm) (hf.trans hh.symm) ht
  exact h.dimension (rate_one ht)

theorem odd_dimension {d q : ℕ} (hd : 0 < d) (hq : 0 < q) {t : ℝ}
    (ht : DistanceRate d 1 t) : dimH (shape (odds d q)) = exponent t := by
  obtain ⟨hg,hk⟩ := sharp_growth hd hq ht
  exact exact_dimension hg hk (rate_one ht) (compact_shape _)

theorem example_admissible {q : ℕ} (hq : 0 < q) :
    Admissible identityForm (plusForm q hq) (plusForm (3*q) (by omega)) := by
  have d (i : ℕ) (hi : 0 < i) : identityForm.slope ≠ (plusForm i hi).slope ∧
      pre (plusForm i hi).slope 1 = 1 := by
    have he : dist identityForm.slope (plusForm i hi).slope = rad i := id_gap _ hi
    have h1 : pre identityForm.slope 1 = 1 := by
      change pre 1 1 = 1
      rw [← Nat.cast_one, nat_pre]
      decide
    refine ⟨fun e => (rad_pos i).ne' (he.symm.trans (dist_eq_zero.mpr e)),?_⟩
    exact (pre_eq.mpr (he.le.trans (rad_decreasing.antitone hi))).symm.trans h1
  have h3 : 0 < 3*q := by omega
  refine ⟨(d q hq).1,(d (3*q) h3).1,?_,?_,(d q hq).2,(d (3*q) h3).2⟩
  · intro e
    have h1 := id_gap q hq
    have h2 := id_gap (3*q) h3
    unfold Gap at h1 h2
    rw [e,h2] at h1
    exact (rad_decreasing (show q < 3*q by omega)).ne h1
  · change pre 1 1 = 1
    rw [← Nat.cast_one, nat_pre]
    decide

theorem maximum_three {t : ℝ} (ht : DistanceRate 2 1 t) :
    IsGreatest (spectrum (fun _ _ _ => True)) (exponent t) ∧
    IsGreatest (spectrum homogeneous) (exponent t) := by
  have h (P : Form → Form → Form → Prop) (hp : P identityForm (plusForm 1 (by decide))
      (plusForm (3*1) (by decide))) : IsGreatest (spectrum P) (exponent t) := by
    refine ⟨⟨_,_,_,example_admissible (q:=1) (by decide),hp,?_⟩,?_⟩
    · rw [← shape_three]
      exact odd_dimension (by decide) (by decide) ht
    · rintro _ ⟨f,g,h,ha,_,rfl⟩
      exact affine_dimension ha ht
  exact ⟨h _ trivial,h _ ⟨rfl,rfl,rfl⟩⟩

theorem polynomial {t : ℝ} (h : DistanceRate 2 1 t) :
    t * (t-1) * (t^2-1) = 1 := by
  have he : (t^2-1-1)*t^3 = 1 := h.2.2.2
  have hp : 0 < t+1 := by linarith [h.2.1]
  apply mul_left_cancel₀ hp.ne'
  linarith only [he]

theorem root_bracket {t : ℝ} (h : DistanceRate 2 1 t) :
    1512876396864 / 10^12 < t ∧ t < 1512876396865 / 10^12 := by
  let P : ℝ → ℝ := fun x => x * (x-1) * (x^2-1)
  have hm {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) : P x ≤ P y := by
    have hx' : 0 < x := by linarith
    have hy' : 0 < y := by linarith
    exact mul_le_mul (mul_le_mul hxy (sub_le_sub_right hxy 1) (by linarith) hy'.le)
      (sub_le_sub_right (pow_le_pow_left hx'.le hxy 2) 1) (by nlinarith)
      (mul_nonneg hy'.le (by linarith))
  have e : P t = 1 := polynomial h
  constructor
  · by_contra! l
    have := (hm (rate_one h) l)
    rw [e] at this
    norm_num [P] at this
  · by_contra! l
    have := hm (by norm_num) l
    rw [e] at this
    norm_num [P] at this

theorem main_result :
    ∃! t : ℝ, DistanceRate 2 1 t ∧
      t * (t-1) * (t^2-1) = 1 ∧
      IsGreatest (spectrum (fun _ _ _ => True)) (exponent t) ∧
      IsGreatest (spectrum homogeneous) (exponent t) := by
  obtain ⟨t,ht,hu⟩ := unique_distance_rate 2 (show (0:ℝ) < 1 by norm_num)
  exact ⟨t,⟨ht,polynomial ht,maximum_three ht⟩,fun x hx => hu x hx.1⟩

end TritCantor
