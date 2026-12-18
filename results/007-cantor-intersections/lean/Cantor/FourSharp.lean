import Cantor.Consecutive

/-! The exact fourth finite-visit dimension and the affine four-form bound. -/
noncomputable section
namespace TritCantor.Paired
open Finset Erdos406Lab.Pressure Delay
open scoped Classical ENNReal

variable {X : Set Z3} {f g h d : Form} {r l s : ℕ} {t : ℝ}

theorem two_pairs (wf : Works f X) (wg : Works g X) (wh : Works h X) (wd : Works d X)
    (gf : Gap g f r) (hf : Gap h f l) (dg : Gap d g l) (hr : 0 < r) (hl : r < l)
    (ht : DistanceRate 3 1 t) : ∃ C, Growth X t C := by
  have br := block_pair wg wf hr gf
  have bl := block_pair wh wf (hr.trans hl) hf
  by_cases e : l = r+r
  · subst l
    exact ⟨_,double_growth wf hr br bl ht⟩
  let s := l-r
  have hs : 0 < s := Nat.sub_pos_of_lt hl
  have ls : l = s+r := (Nat.sub_add_cancel hl.le).symm
  have cs := coupled wf wg wh wd gf hf dg hr hs ls
  have step (a b : ℕ) (ha : 0 < a) (hb : a < b) (hab : a+b=l)
      (order : r=a ∧ s=b ∨ r=b ∧ s=a) : ∃ C, Growth X t C := by
    have v := distinct_growth wf ha hb br (hab.symm ▸ bl) (hab.symm ▸ cs) order
    refine ⟨_,v.1,?_⟩
    intro m p n
    exact (v.2 m p n).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left (by norm_num) (higher ht).le n) v.1.le)
  rcases lt_or_gt_of_ne (show r ≠ s by omega) with h0|h0
  · exact step r s hr h0 (by omega) (.inl ⟨rfl,rfl⟩)
  exact step s r hs h0 ls.symm (.inr ⟨rfl,rfl⟩)

variable {α : Type} {S : Finset α} {F : α → Form}

theorem other_rows {a b : α} (hc : 4 ≤ S.card) :
    ∃ g ∈ S, ∃ d ∈ S, g ≠ a ∧ g ≠ b ∧ d ≠ a ∧ d ≠ b ∧ d ≠ g := by
  have e : ∃ g ∈ S, g ∉ ({a,b} : Finset α) := by
    by_contra! h
    have u := card_le_card (show S ⊆ ({a,b} : Finset α) from fun i hi => h i hi)
    exact (by omega : ¬ S.card ≤ 2) (u.trans card_le_two)
  obtain ⟨g,hg,hn⟩ := e
  have e : ∃ d ∈ S, d ∉ ({a,b,g} : Finset α) := by
    by_contra! h
    have u := card_le_card (show S ⊆ ({a,b,g} : Finset α) from fun i hi => h i hi)
    exact (by omega : ¬ S.card ≤ 3) (u.trans card_le_three)
  obtain ⟨d,hd,hm⟩ := e
  simp only [mem_insert,mem_singleton,not_or] at hn hm
  exact ⟨g,hg,d,hd,hn.1,hn.2,hm.1,hm.2.1,hm.2.2⟩

theorem arrange (v : TritCantor.Valid S F) (hc : 4 ≤ S.card)
    (lev : Levels S F = {r,l}) (lt : r < l) (nr : ¬Trident S F r) (nl : ¬Trident S F l)
    (ht : DistanceRate 3 1 t) : ∃ C, Growth (family S F) t C := by
  have data := (level_data v).2
  have hr := (data r (by rw [lev]; simp)).1
  obtain ⟨_,h,hh,f,hf,hfg⟩ := data l (by rw [lev]; simp)
  obtain ⟨g,hg,d,hd,gh,gf,dh,df,dg⟩ := other_rows (a:=h) (b:=f) hc
  have gaps (a b : α) (ha : a ∈ S) (hb : b ∈ S) (ne : a ≠ b) :
      Gap (F a) (F b) r ∨ Gap (F a) (F b) l := by
    obtain ⟨k,hk,e⟩ := (level_data v).1 a ha b hb ne
    rw [lev,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact .inl e
    exact .inr e
  have close (a : α) (ha : a ∈ S) (ah : a ≠ h) (af : a ≠ f) : Gap (F a) (F f) r := by
    rcases gaps a f ha hf af with h0|h0
    · exact h0
    rcases gaps a h ha hh ah with h1|h1
    · exact False.elim (lt.ne (gap_unique (cross_gap h1 h0 lt) hfg))
    exact False.elim (nl ⟨a,ha,h,hh,f,hf,h1,h0,hfg⟩)
  have a := close g hg gh gf
  have b := close d hd dh df
  rcases gaps d g hd hg dg with e|e
  · exact False.elim (nr ⟨d,hd,g,hg,f,hf,e,b,a⟩)
  exact two_pairs (works_family hf) (works_family hg) (works_family hh) (works_family hd)
    a hfg e hr lt ht

theorem four_growth (v : TritCantor.Valid S F) (hc : 4 ≤ S.card) (ht : DistanceRate 3 1 t) :
    ∃ C, Growth (family S F) t C := by
  by_cases e : 3 ≤ (Levels S F).card
  · exact ⟨_,level_bound v (by decide : 0 < 3) e ht⟩
  by_cases h : ∃ k ∈ Levels S F, Trident S F k
  · obtain ⟨k,hk,u⟩ := h
    exact ⟨_,trident_growth u ((level_data v).2 k hk).1 ht.2.1 (by linarith only [ht.2.2.1])⟩
  push_neg at h
  have he : (Levels S F).card = 2 := by
    have cap := binary_leaves (level_data v).1 h
    by_contra c
    have q := Nat.pow_le_pow_right (by decide : 0 < 2) (show (Levels S F).card ≤ 1 by omega)
    omega
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp he
  have na := h a (by rw [eq];simp)
  have nb := h b (by rw [eq];simp)
  rcases lt_or_gt_of_ne ne with u|u
  · exact arrange v hc eq u na nb ht
  exact arrange v hc (eq.trans (pair_comm a b)) u nb na ht

theorem affine_four (v : TritCantor.Valid S F) (hc : 4 ≤ S.card) (ht : DistanceRate 3 1 t) :
    assouadDim (family S F) ≤ exponent t := by
  obtain ⟨_,h⟩ := four_growth v hc ht
  exact h.assouad (rate_one ht)

theorem visits_four (ht : DistanceRate 3 1 t) :
    dimH (visits 4) = exponent t ∧ packDim (visits 4) = exponent t := by
  have lo : exponent t ≤ dimH (visits 4) := visits_lower (by decide : 0 < 3) ht
  have hi : packDim (visits 4) ≤ exponent t := by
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
    exact (box_assouad _).trans (affine_four (integer_valid S.property.1) S.property.2 ht)
  exact ⟨le_antisymm ((haus_pack _).trans hi) lo,le_antisymm hi (lo.trans (haus_pack _))⟩

end TritCantor.Paired
