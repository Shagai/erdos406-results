import Cantor.Even

/-! The limiting statement is included to make the comparison with
prior work precise. The finite rate is the quantitative addition. -/
noncomputable section
namespace TritCantor
open scoped Classical Topology ENNReal
open Finset Erdos406Lab.Pressure Filter

def exceptional : Set Z3 :=
  {x | Clean x ∧ Set.Infinite {m : ℕ | ¬3 ∣ m ∧ Clean (m*x)}}

theorem first_nonzero {x : Z3} (h : x ≠ 0) (hc : Clean x) :
    ∃ i, pre x (i+1) = 3^i := by
  obtain ⟨i,hi⟩ := level h
  have hz (n) : pre 0 n = 0 := by simp [pre]
  have hu : pre x i = 0 := (pre_eq.mpr hi.le).trans (hz i)
  have hne := (split_iff hi.le).mp hi
  have e : trit 0 i = 0 := by simp [trit,hz]
  have := hc i
  refine ⟨i,?_⟩
  rw [pre_succ,hu,show trit x i = 1 by omega,mul_one,add_zero]

theorem leading_unit {x : Z3} (h : x ≠ 0) (hc : Clean x) {m : ℕ}
    (hm : ¬3 ∣ m) (hmx : Clean (m*x)) : m%3 = 1 := by
  obtain ⟨i,he⟩ := first_nonzero h hc
  have hmod : pre (m*x) (i+1) = (m%3)*3^i := by
    unfold pre at he ⊢
    rw [map_mul,map_natCast,← ZMod.natCast_zmod_val (PadicInt.toZModPow (i+1) x), he,
      ← Nat.cast_mul,ZMod.val_natCast,pow_succ,Nat.mul_comm m,Nat.mul_mod_mul_left,mul_comm]
  have hx := hmx i
  rw [trit,hmod,Nat.mul_div_cancel _ (by positivity)] at hx
  have : m%3 ≠ 0 := fun he => hm (Nat.dvd_of_mod_eq_zero he)
  omega

theorem exceptional_visits (J : ℕ) : exceptional ⊆ visits J := by
  rintro x ⟨hc,h⟩
  by_cases he : x = 0
  · subst x
    have hz : (0:Z3) ∈ shape (odds J 1) := ⟨hc,fun _ _ => by rw [mul_zero]; exact hc⟩
    obtain ⟨S,h1,hm,hs,hx⟩ := odd_visits J hz
    exact ⟨S,h1,hm,by omega,hx⟩
  obtain ⟨S,hs,hj⟩ := h.exists_subset_card_eq J
  refine ⟨insert 1 S,mem_insert_self _ _,?_,hj.symm.le.trans (card_le_card (subset_insert _ _)),?_⟩
  · intro m hm
    rcases mem_insert.mp hm with rfl|h'
    · decide
    exact leading_unit he hc (hs h').1 (hs h').2
  intro m hm
  rcases mem_insert.mp hm with rfl|h'
  · rw [Nat.cast_one,one_mul]
    exact hc
  exact (hs h').2

theorem even_exceptional : evenSet ⊆ exceptional := by
  intro x hx
  refine ⟨(even_in_shape 1 hx).1,?_⟩
  intro h
  obtain ⟨S,_,hm,hs,hx'⟩ := odd_visits h.toFinset.card (even_in_shape _ hx)
  have hsub : S ⊆ h.toFinset := by
    intro i hi
    refine h.mem_toFinset.mpr ⟨?_,hx' i hi⟩
    intro he
    have e := hm i hi
    rw [Nat.mod_eq_zero_of_dvd he] at e
    contradiction
  exact Nat.not_succ_le_self _ (hs.trans (card_le_card hsub))

theorem upper_tendsto : Tendsto (fun J => ENNReal.ofReal (upperValue J))
    atTop (𝓝 (exponent (Real.sqrt 2))) := by
  have e := (tendsto_const_div_atTop_nhds_zero_nat
    (Real.sqrt 2 / (4 * Real.log 3))).const_add (Real.logb 3 (Real.sqrt 2))
  rw [add_zero] at e
  apply ENNReal.tendsto_ofReal
  apply e.congr'
  exact Eventually.of_forall fun J => by
    dsimp only [upperValue]; rw [div_div, mul_right_comm (4:ℝ)]

theorem exceptional_dimension : dimH exceptional = exponent (Real.sqrt 2) := by
  refine le_antisymm (ge_of_tendsto upper_tendsto ?_) (even_dimension ▸ dimH_mono even_exceptional)
  exact (eventually_ge_atTop 2).mono fun J h =>
    (dimH_mono (exceptional_visits J)).trans (visits_estimate h)

theorem visit_limit : Tendsto (fun J => dimH (visits J)) atTop
    (𝓝 (exponent (Real.sqrt 2))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper_tendsto ?_ ?_
  · exact Eventually.of_forall fun J =>
      exceptional_dimension.ge.trans (dimH_mono (exceptional_visits J))
  exact (eventually_ge_atTop 2).mono fun _ h => visits_estimate h

end TritCantor
