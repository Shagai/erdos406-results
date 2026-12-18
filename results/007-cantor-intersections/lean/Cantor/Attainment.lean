import Cantor.Words

/-! Sharp finite growth for the odd-distance family and every dilation. -/
noncomputable section
namespace TritCantor
open Finset Erdos406Lab.Pressure

def Thick (X : Set Z3) (t C : ℝ) : Prop :=
  0 < C ∧ ∀ n, t^n ≤ ((boxes X n).card : ℝ) * C

def identityForm : Form := ⟨1,0,norm_one⟩

theorem three_norm (i : ℕ) : ‖(3:Z3)^i‖ = rad i := by
  have h : ‖(3:Z3)‖ = (3:ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p:=3))
  rw [PadicInt.norm_pow,h,rad]

theorem plus_unit {i : ℕ} (hi : 0 < i) : ‖1+(3:Z3)^i‖ = 1 := by
  have ht := rad_decreasing hi
  rw [rad_zero, ← three_norm, ← norm_one (α := Z3)] at ht
  refine le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt ?_)
  intro h
  rw [add_comm, ← norm_one (α := Z3)] at h
  exact ht.ne (PadicInt.norm_eq_of_norm_add_lt_right h)

def plusForm (i : ℕ) (hi : 0 < i) : Form := ⟨1+3^i,0,plus_unit hi⟩

theorem id_gap (i : ℕ) (hi : 0 < i) : Gap identityForm (plusForm i hi) i := by
  change dist (1:Z3) (1+3^i) = rad i
  rw [dist_comm, dist_eq_norm, add_sub_cancel_left, three_norm]

theorem shape_upper {D : Finset ℤ} {M : ℕ} (hne : D.Nonempty)
    (hd : ∀ k ∈ D, 0 < k ∧ k ≤ M) {t : ℝ} (ht : DistanceRate D.card 1 t) :
    Growth (shape D) t (2^M) := by
  have hf : Works identityForm (shape D) := by
    intro x hx
    simpa [Form.atPoint,identityForm] using (hx.1 : Clean x)
  refine many_upper hf hne ?_ ht
  intro k hk
  obtain ⟨hp,hm⟩ := hd k hk
  have hi : 0 < k.toNat := by have := Int.toNat_of_nonneg hp.le; omega
  refine ⟨hp,hm,block_pair hf (g := plusForm k.toNat hi) ?_ hi (id_gap _ _)⟩
  intro x hx
  change Clean ((1+3^k.toNat)*x + 0)
  rw [add_zero]
  exact hx.2 k hk

theorem sharp_growth {d q : ℕ} (hd : 0 < d) (hq : 0 < q)
    {t : ℝ} (ht : DistanceRate d 1 t) :
    Growth (shape (odds d q)) t (2^((2*d-1)*q)) ∧
    Thick (shape (odds d q)) t (2^((2*d-1)*q)) := by
  constructor
  · exact shape_upper (card_pos.mp (by rw [odds_card d hq]; exact hd)) (odds_valid d hq)
      (by rw [odds_card d hq]; exact ht)
  refine ⟨by positivity,fun n => ?_⟩
  have h := (sharp_odds hd hq ht n).1
  rw [one_add_one_eq_two] at h
  exact le_trans h (mul_le_mul_of_nonneg_right
    (shape_lower (fun _ h => (odds_valid d hq _ h).1) n) (by positivity))

theorem odds_two (q : ℕ) : odds 2 q = {↑q, ↑(3*q:ℕ)} := by
  ext j
  simp only [odds, mem_image, mem_range, mem_insert, mem_singleton]
  constructor
  · rintro ⟨a,ha,rfl⟩
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl|rfl <;> simp
  · rintro (rfl|rfl)
    · exact ⟨0,by decide,by simp⟩
    · exact ⟨1,by decide,by push_cast; ring⟩

theorem shape_three {q : ℕ} (hq : 0 < q) : shape (odds 2 q) =
    triple identityForm (plusForm q hq) (plusForm (3*q) (by omega)) := by
  ext x
  simp [shape, odds_two, mem_triple, Form.atPoint, identityForm, plusForm, show ((3:ℤ)*q).toNat = 3*q by
    have H := Int.toNat_of_nonneg (show (0:ℤ) ≤ 3*q by omega); omega]

theorem triple_sharp {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : DistanceRate 2 1 t) :
    let X := triple identityForm (plusForm q hq) (plusForm (3*q) (by omega))
    Growth X t (2^(3*q)) ∧ Thick X t (2^(3*q)) := by
  have h := sharp_growth (q:=q) (by decide : 0 < 2) hq ht
  rw [shape_three hq] at h
  exact h

end TritCantor
