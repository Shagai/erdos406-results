import Cantor.Slopes

/-! Finite visits with arbitrary positive integer multipliers, including 1.
This is a countable union. The family-dependent cylinder constant is never
interchanged with that union. -/
noncomputable section
namespace TritCantor
open scoped Classical ENNReal
open Finset Erdos406Lab.Pressure

def visits (J : ℕ) : Set Z3 :=
  {x | ∃ S : Finset ℕ, 1 ∈ S ∧ (∀ m ∈ S, m % 3 = 1) ∧ J ≤ S.card ∧
    ∀ m ∈ S, Clean (m*x)}

theorem nat_unit {m : ℕ} (h : m % 3 = 1) : ‖(m : Z3)‖ = 1 := by
  have he : ¬3 ∣ m := by intro hd; rw [Nat.mod_eq_zero_of_dvd hd] at h; contradiction
  rw [norm_nat_val m (by omega),padicValNat.eq_zero_of_not_dvd he,rad_zero]

def integerForm (m : ℕ) : Form :=
  if h : m % 3 = 1 then ⟨m,0,nat_unit h⟩ else identityForm

theorem integer_valid {S : Finset ℕ} (h : ∀ m ∈ S, m % 3 = 1) : Valid S integerForm := by
  constructor
  · intro a ha b hb he
    simp only [integerForm, dif_pos (h a ha), dif_pos (h b hb)] at he
    exact_mod_cast he
  intro a ha
  rw [integerForm,dif_pos (h a ha)]
  exact (nat_pre a 1).trans (h a ha)

theorem visits_upper {J d : ℕ} (hd : 0 < d) (hJ : 2^(d-1) < J)
    {t : ℝ} (ht : DistanceRate d 1 t) : dimH (visits J) ≤ exponent t := by
  let A := {S : Finset ℕ // (∀ m ∈ S, m % 3 = 1) ∧ J ≤ S.card}
  have e : visits J ⊆ ⋃ S : A, family S.val integerForm := by
    rintro x ⟨S,_,h,hs,hx⟩
    refine Set.mem_iUnion.mpr ⟨⟨S,h,hs⟩,?_⟩
    intro a ha
    change a ∈ S at ha
    simpa only [Form.atPoint, integerForm,dif_pos (h a ha),add_zero] using hx a ha
  apply le_trans (dimH_mono e)
  rw [dimH_iUnion]
  exact iSup_le fun S => family_dimension (integer_valid S.property.1) hd
    (hJ.trans_le S.property.2) ht

def special (i : ℕ) := 1+3^(2*i+1)

theorem special_inj : Function.Injective special := by
  intro i j he
  have eq := Nat.add_left_cancel he
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((Nat.pow_lt_pow_right (by decide : 1 < 3)
      (show 2*i+1 < 2*j+1 by omega)).ne eq)
  · exact h
  · exact False.elim ((Nat.pow_lt_pow_right (by decide : 1 < 3)
      (show 2*j+1 < 2*i+1 by omega)).ne eq.symm)

theorem odd_visits (d : ℕ) : shape (odds d 1) ⊆ visits (d+1) := by
  intro x hx
  let U := (range d).image special
  have h1 : (1:ℕ) ∉ U := by
    intro h
    obtain ⟨i,_,e⟩ := mem_image.mp h
    have : 0 < (3:ℕ)^(2*i+1) := by positivity
    unfold special at e
    omega
  refine ⟨insert 1 U,mem_insert_self _ _,?_,?_,?_⟩
  · intro m hm
    rcases mem_insert.mp hm with rfl|h
    · decide
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [special,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))]
  · rw [card_insert_of_not_mem h1,show U = (range d).image special by rfl,
      card_image_of_injective _ special_inj,card_range]
  intro m hm
  rcases mem_insert.mp hm with rfl|h
  · rw [Nat.cast_one,one_mul]
    exact hx.1
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have hi' : (↑(2*i+1:ℕ) : ℤ) ∈ odds d 1 := mem_image.mpr ⟨i,hi,by simp⟩
  have hc := hx.2 _ hi'
  rw [Int.toNat_natCast] at hc
  simpa only [special,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using hc

theorem visits_lower {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : DistanceRate d 1 t) :
    exponent t ≤ dimH (visits (d+1)) := by
  rw [← odd_dimension hd (by decide : 0 < 1) ht]
  exact dimH_mono (odd_visits d)

theorem visits_three {t : ℝ} (ht : DistanceRate 2 1 t) :
    dimH (visits 3) = exponent t :=
  le_antisymm (visits_upper (by decide : 0 < 2) (by decide) ht) (visits_lower (by decide) ht)

theorem visits_two {t : ℝ} (ht : DistanceRate 1 1 t) :
    dimH (visits 2) = exponent t :=
  le_antisymm (visits_upper (by decide : 0 < 1) (by decide) ht) (visits_lower (by decide) ht)

end TritCantor
