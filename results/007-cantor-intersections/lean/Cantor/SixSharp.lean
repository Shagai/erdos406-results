import Cantor.Repeated

/-! Sharp affine bounds and exact finite-visit dimensions at five and six.
The bound for a repeated level applies to arbitrary larger families too. -/
noncomputable section
namespace TritCantor.Extra
open Finset Erdos406Lab.Pressure Paired
open scoped Classical ENNReal

variable {α : Type} {S : Finset α} {F : α → Form} {t : ℝ} {j : ℕ}

theorem reused_growth (h : TritCantor.Valid S F)
    (e : Repeated S F (Levels S F)) (cap : 3 ≤ (Levels S F).card) :
    ∃ C, Growth (family S F) L C := by
  obtain ⟨r,hr,l,hl,lt,f,hf,g,hg,a,ha,d,hd,gf,af,dg⟩ := e
  have pos := ((level_data h).2 r hr).1
  have br := block_pair (works_family hg) (works_family hf) pos gf
  have bl := block_pair (works_family ha) (works_family hf) (pos.trans lt) af
  by_cases eq : l=r+r
  · subst l
    have free : ∃ k ∈ Levels S F, k ∉ ({r,r+r} : Finset ℕ) := by
      by_contra! bad
      have sub : Levels S F ⊆ {r,r+r} := fun k hk => bad k hk
      have q := (card_le_card sub).trans card_le_two
      omega
    obtain ⟨k,hk,ne⟩ := free
    obtain ⟨hp,u,hu,v,hv,uv⟩ := (level_data h).2 k hk
    simp only [mem_insert,mem_singleton,not_or] at ne
    exact ⟨_,growth (works_family hf) pos hp ne.1 ne.2 br bl
      (block_pair (works_family hu) (works_family hv) hp uv)⟩
  let s := l-r
  have hs : 0 < s := Nat.sub_pos_of_lt lt
  have ls : l = s+r := (Nat.sub_add_cancel lt.le).symm
  have cs := coupled (works_family hf) (works_family hg) (works_family ha) (works_family hd)
    gf af dg pos hs ls
  rcases lt_or_gt_of_ne (show r ≠ s by omega) with u|u
  · rw [show l = r+s by omega] at bl cs
    exact ⟨_,distinct_growth (works_family hf) pos u br bl cs (.inl ⟨rfl,rfl⟩)⟩
  rw [ls] at bl cs
  exact ⟨_,distinct_growth (works_family hf) hs u br bl cs (.inr ⟨rfl,rfl⟩)⟩

theorem many (v : TritCantor.Valid S F) (hc : 5 ≤ S.card) (hj : 0 < j)
    (size : j+1 ≤ S.card) (ht : DistanceRate j 1 t) (strong : L ≤ t) :
    ∃ C, Growth (family S F) t C := by
  by_cases e : j ≤ (Levels S F).card
  · exact ⟨_,level_bound v hj e ht⟩
  by_cases h : ∃ k ∈ Levels S F, Trident S F k
  · obtain ⟨k,hk,u⟩ := h
    exact ⟨_,trident_growth u ((level_data v).2 k hk).1 ht.2.1 (by linarith only [ht.2.2.1])⟩
  push_neg at h
  obtain ⟨he,cap⟩ := repeated v h hc (by omega)
  obtain ⟨C,g⟩ := reused_growth v he cap
  refine ⟨C,g.1,?_⟩
  intro m p n
  exact (g.2 m p n).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left lpos.le strong n) g.1.le)

theorem sharp_growth (v : TritCantor.Valid S F) (hj : 4 ≤ j) (hu : j ≤ 5)
    (size : j+1 ≤ S.card) (ht : DistanceRate j 1 t) :
    ∃ C, Growth (family S F) t C :=
  many v (by omega) (by omega) size ht (higher hu ht).le

theorem affine (v : TritCantor.Valid S F) (hj : 4 ≤ j) (hu : j ≤ 5)
    (size : j+1 ≤ S.card) (ht : DistanceRate j 1 t) :
    assouadDim (family S F) ≤ exponent t := by
  obtain ⟨_,g⟩ := sharp_growth v hj hu size ht
  exact g.assouad (rate_one ht)

theorem exact_visits (hj : 4 ≤ j) (hu : j ≤ 5) (ht : DistanceRate j 1 t) :
    dimH (visits (j+1)) = exponent t ∧ packDim (visits (j+1)) = exponent t := by
  have lo : exponent t ≤ dimH (visits (j+1)) := visits_lower (by omega : 0 < j) ht
  have hi : packDim (visits (j+1)) ≤ exponent t := by
    let A := {S : Finset ℕ // (∀ m ∈ S, m % 3 = 1) ∧ j+1 ≤ S.card}
    let U := fun S : A => family S.val integerForm
    have h : visits (j+1) ⊆ ⋃₀ Set.range U := by
      rw [Set.sUnion_range]
      rintro x ⟨S,_,h,hs,hx⟩
      refine Set.mem_iUnion.mpr ⟨⟨S,h,hs⟩,?_⟩
      intro a ha
      change a ∈ S at ha
      simpa only [Form.atPoint,integerForm,dif_pos (h a ha),add_zero] using hx a ha
    refine iInf_le_of_le (Set.range U) (iInf_le_of_le (Set.countable_range U) (iInf_le_of_le h ?_))
    refine iSup_le ?_
    rintro ⟨Y,S,rfl⟩
    exact (box_assouad _).trans (affine (integer_valid S.property.1) hj hu S.property.2 ht)
  exact ⟨le_antisymm ((haus_pack _).trans hi) lo,le_antisymm hi (lo.trans (haus_pack _))⟩

end TritCantor.Extra
