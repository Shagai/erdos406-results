import Cantor.Normalization

/-! A common prefactor for all the sharp bounds from two to six. -/
noncomputable section
namespace TritCantor.Normalized
open Finset Paired Erdos406Lab.Pressure
open scoped Classical

variable {α : Type} {S : Finset α} {F : α → Form} {t : ℝ} {j M : ℕ}

theorem prefactor (h : TritCantor.Valid S F) (lo : 0 < j) (hi : j ≤ 5)
    (size : j+1 ≤ S.card) (ht : DistanceRate j 1 t)
    (ceil : ∀ k ∈ Levels S F, k ≤ M) :
    Growth (family S F) t (2^M) := by
  have pow (k : ℕ) (hk : k ≤ M) : (2:ℝ)^k ≤ 2^M := pow_le_pow_right (by norm_num) hk
  by_cases e : j ≤ (Levels S F).card
  · exact promote (level_bound h lo e ht) ht.2.1 le_rfl (pow _ (Finset.sup_le ceil))
  by_cases tri : ∃ k ∈ Levels S F, Trident S F k
  · obtain ⟨k,hk,u⟩ := tri
    exact promote (trident_growth u ((level_data h).2 k hk).1 ht.2.1
      (by linarith only [ht.2.2.1])) ht.2.1 le_rfl (pow _ (ceil k hk))
  push_neg at tri
  have many : 3 ≤ j := by
    have cap := binary_leaves (level_data h).1 tri
    by_contra! lt
    by_cases q : j = 1
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show (Levels S F).card ≤ 0 by omega)
      omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show (Levels S F).card ≤ 1 by omega)
    omega
  have rep : Extra.Repeated S F (Levels S F) := by
    by_contra no
    have := Extra.few (level_data h).1 tri no
    omega
  obtain ⟨r,hr,l,hl,lt,f,hf,g,hg,a,ha,d,hd,gf,af,dg⟩ := rep
  have pos := ((level_data h).2 r hr).1
  have br := block_pair (works_family hg) (works_family hf) pos gf
  have bl := block_pair (works_family ha) (works_family hf) (pos.trans lt) af
  have high := (Extra.higher hi ht).le
  by_cases eq : l=r+r
  · subst l
    by_cases three : j=3
    · subst j
      have first := double_growth (works_family hf) pos br bl ht
      have tt : t ≤ 2 := (Paired.bound ht).2.le.trans (by norm_num)
      refine promote first ht.2.1 le_rfl (le_trans ?_ (pow _ (ceil _ hl)))
      rw [← pow_mul,two_mul]
      exact pow_le_pow_left ht.2.1.le tt _
    have cap := (Extra.repeated h tri (by omega) (by omega)).2
    have free : ∃ k ∈ Levels S F, k ∉ ({r,r+r} : Finset ℕ) := by
      by_contra! bad
      have sub : Levels S F ⊆ {r,r+r} := fun k hk => bad k hk
      have q := (card_le_card sub).trans card_le_two
      omega
    obtain ⟨k,hk,ne⟩ := free
    obtain ⟨hp,u,hu,v,hv,uv⟩ := (level_data h).2 k hk
    simp only [mem_insert,mem_singleton,not_or] at ne
    have gl := Extra.growth (works_family hf) pos hp ne.1 ne.2 br bl
      (block_pair (works_family hu) (works_family hv) hp uv)
    exact promote gl Extra.lpos high ((pow_le_pow_left Extra.lpos.le (by norm_num [Extra.L] :
      Extra.L ≤ 2) _).trans (pow _ (max_le (ceil _ hl) (ceil _ hk))))
  let s := l-r
  have hs : 0 < s := Nat.sub_pos_of_lt lt
  have ls : l = s+r := (Nat.sub_add_cancel lt.le).symm
  have cs := coupled (works_family hf) (works_family hg) (works_family ha) (works_family hd)
    gf af dg pos hs ls
  have hm := ceil _ hl
  rcases lt_or_gt_of_ne (show r ≠ s by omega) with u|u
  · rw [show l = r+s by omega] at bl cs
    exact promote (sharper (works_family hf) pos u br bl cs (.inl ⟨rfl,rfl⟩))
      Extra.lpos high (pow _ (by omega))
  rw [ls] at bl cs
  exact promote (sharper (works_family hf) hs u br bl cs (.inr ⟨rfl,rfl⟩))
    Extra.lpos high (pow _ (by omega))

end TritCantor.Normalized
