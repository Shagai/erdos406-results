import Cantor.FourthLevel

/-! The fourth generalized nesting dimension lies strictly below the
third. Only active integer multipliers are used in the countable cover. -/
noncomputable section
namespace TritCantor.Delay
open Finset Erdos406Lab.Pressure
open scoped Classical ENNReal

variable {α : Type} {S : Finset α} {F : α → Form}

theorem family_four (v : TritCantor.Valid S F) (hc : 4 ≤ S.card)
    (hz : ∀ a ∈ S, (F a).offset = 0) :
    assouadDim (family S F) ≤ ENNReal.ofReal (37618/100000) := by
  by_contra! h
  have hd : High (family S F) := h
  have ne {a b} (ha : a ∈ S) (hb : b ∈ S) (he : a ≠ b) :
      (F a).slope ≠ (F b).slope := fun e => he (v.1 ha hb e)
  have adm {a b c} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Admissible (F a) (F b) (F c) :=
    ⟨ne ha hb ab,ne ha hc ac,ne hb hc bc,v.2 _ ha,v.2 _ hb,v.2 _ hc⟩
  have no {a b c : α} (ha : a ∈ S) (hb : b ∈ S) (hcc : c ∈ S) (ac : a ≠ c) :
      ¬Anchored (F a) (F b) (F c) := by
    intro anchor
    have ex : ∃ d ∈ S, d ∉ ({a,b,c} : Finset α) := by
      by_contra! hn
      have hle := card_le_card (show S ⊆ {a,b,c} from fun i hi => hn i hi)
      exact (not_le_of_lt (by omega : 3 < S.card)) (hle.trans card_le_three)
    obtain ⟨d,hd',hnd⟩ := ex
    simp only [mem_insert,mem_singleton,not_or] at hnd
    exact hd.exclude (works_family ha) (works_family hb) (works_family hcc)
      (works_family hd') anchor (adm ha hd' hcc (Ne.symm hnd.1) ac hnd.2.2) (ne hb hd' (Ne.symm hnd.2.1))
      (by rw [hz b hb,hz d hd',hz a ha,hz c hcc])
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp (show 2 < S.card by omega)
  have he := hd.three (works_family ha) (works_family hb) (works_family hc)
    (adm ha hb hc ab ac bc)
  rcases he with (e|e)|(e|e)|(e|e)
  · exact no ha hb hc ac e
  · exact no hc hb ha ac.symm e
  · exact no hb ha hc bc e
  · exact no hc ha hb bc.symm e
  · exact no ha hc hb ab e
  exact no hb hc ha ab.symm e

theorem fourth_pack :
    packDim (visits 4) ≤ ENNReal.ofReal (37618/100000) := by
  let A := {S : Finset ℕ // (∀ m ∈ S, m % 3 = 1) ∧ 4 ≤ S.card}
  let U := fun S : A => family S.val integerForm
  have h : visits 4 ⊆ ⋃₀ Set.range U := by
    rw [Set.sUnion_range]
    rintro x ⟨S,_,h,hs,hx⟩
    refine Set.mem_iUnion.mpr ⟨⟨S,h,hs⟩,?_⟩
    intro a ha
    change a ∈ S at ha
    simpa only [Form.atPoint,integerForm,dif_pos (h a ha),add_zero] using hx a ha
  refine iInf_le_of_le (Set.range U) (iInf_le_of_le (Set.countable_range U) (iInf_le_of_le h ?_))
  refine iSup_le ?_
  rintro ⟨Y,S,rfl⟩
  apply (box_assouad _).trans
  refine family_four (integer_valid S.property.1) S.property.2 ?_
  intro a ha
  rw [integerForm,dif_pos (S.property.1 a ha)]

theorem fourth_strict :
    dimH (visits 4) ≤ packDim (visits 4) ∧
    packDim (visits 4) ≤ ENNReal.ofReal (37618/100000) ∧
    ENNReal.ofReal (37618/100000) < dimH (visits 3) := by
  refine ⟨haus_pack _,fourth_pack,?_⟩
  obtain ⟨t,ht,_⟩ := unique_distance_rate 2 (show (0:ℝ)<1 by norm_num)
  rw [visits_three ht,exponent]
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)]
  exact lt_trans (by norm_num) (exponent_bracket ht).1

end TritCantor.Delay
