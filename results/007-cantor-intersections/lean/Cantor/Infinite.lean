import Cantor.Signs

/-! Fixed, possibly uncountable, affine families. Normalize each sign
separately and select finitely many witnesses for each exponent. -/
noncomputable section
namespace TritCantor
open Finset Erdos406Lab.Pressure Filter
open scoped Classical ENNReal

def intersection (S : Set Form) : Set Z3 := {x | ∀ f ∈ S, Clean (f x)}
def directions (S : Set Form) : Set Z3 := (fun f => f.orient.slope) '' S

theorem directions_infinite {S : Set Form} (h : (Form.slope '' S).Infinite) :
    (directions S).Infinite := by
  intro hf
  apply h
  refine (hf.union (hf.image Neg.neg)).subset ?_
  rintro _ ⟨f,hf,rfl⟩
  have mem : f.orient.slope ∈ directions S := ⟨f,hf,rfl⟩
  rcases f.orient_sign with e|e
  · exact Or.inl (e.symm ▸ mem)
  exact Or.inr ⟨_,mem,e.symm⟩

theorem Growth.subset {X Y : Set Z3} {t C : ℝ} (hg : Growth Y t C) (h : X ⊆ Y) :
    Growth X t C := by
  refine ⟨hg.1,fun m p n => le_trans ?_ (hg.2 m p n)⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro a ha
  obtain ⟨x,⟨hx,hp⟩,e⟩ := mem_boxes.mp ha
  exact mem_boxes.mpr ⟨x,⟨h hx,hp⟩,e⟩

theorem directions_growth {S : Set Form} {T : Finset Z3} (h : ↑T ⊆ directions S)
    {d : ℕ} {t : ℝ} (hd : 0 < d) (hj : 2^(d-1) < T.card)
    (ht : DistanceRate d 1 t) : ∃ M : ℕ, Growth (intersection S) t (2^M) := by
  let F := fun a : Z3 => if ha : a ∈ T then (Classical.choose (h ha)).orient else identityForm
  have spec (a : Z3) (ha : a ∈ T) :
      (F a).slope = a ∧ pre (F a).slope 1 = 1 ∧ Works (F a) (intersection S) := by
    have e := Classical.choose_spec (h ha)
    dsimp [F]
    rw [dif_pos ha]
    exact ⟨e.2,Form.orient_pre _,fun x hx => (Form.orient_clean _ _).mpr (hx _ e.1)⟩
  have hv : Valid T F := by
    refine ⟨?_,fun a ha => (spec a ha).2.1⟩
    intro a ha b hb e
    exact (spec _ ha).1.symm.trans (e.trans (spec _ hb).1)
  obtain ⟨M,hM⟩ := arbitrary_family hv hd hj ht
  exact ⟨M,hM.subset (fun x hx a ha => (spec a ha).2.2 x hx)⟩

theorem infinite_affine {S : Set Form} (h : (Form.slope '' S).Infinite) :
    assouadDim (intersection S) ≤ exponent (Real.sqrt 2) := by
  apply ge_of_tendsto upper_tendsto
  refine (eventually_ge_atTop 2).mono fun J hJ => ?_
  obtain ⟨T,hs,he⟩ := (directions_infinite h).exists_subset_card_eq J
  let d := Nat.log 2 (J-1)+1
  have hd : 0 < d := Nat.succ_pos _
  have lo : 2^(d-1) < T.card := by
    have h' := Nat.pow_log_le_self 2 (show J-1 ≠ 0 by omega)
    dsimp only [d]
    rw [Nat.add_sub_cancel]
    omega
  have hi : J ≤ 2^d := by
    have h' : J-1 < 2^d := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (J-1)
    omega
  obtain ⟨t,ht,_⟩ := unique_distance_rate d (show (0:ℝ)<1 by norm_num)
  obtain ⟨_,hh⟩ := directions_growth hs hd lo ht
  exact (hh.assouad (rate_one ht)).trans
    (ENNReal.ofReal_le_ofReal (rate_excess hd ht (by omega) hi))


def infiniteExample : Set Form := Set.range (fun i : ℕ => plusForm (2*i+1) (by omega))

theorem infinite_slopes : (Form.slope '' infiniteExample).Infinite := by
  have he : Function.Injective (fun i : ℕ => (special i : Z3)) := by
    intro i j eq
    exact special_inj (Nat.cast_injective eq)
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective he)
  rintro _ ⟨i,rfl⟩
  refine ⟨plusForm (2*i+1) (by omega),⟨i,rfl⟩,?_⟩
  simp only [special,plusForm,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]

theorem even_example : evenSet ⊆ intersection infiniteExample := by
  rintro x hx _ ⟨i,rfl⟩
  have hm : ((↑(2*i+1)):ℤ) ∈ odds (i+1) 1 := by
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),by push_cast; ring⟩
  have hh := (even_in_shape (i+1) hx).2 _ hm
  simpa only [Form.atPoint,plusForm,add_zero,Int.toNat_natCast] using hh

theorem infinite_sharp :
    let X := intersection infiniteExample
    dimH X = exponent (Real.sqrt 2) ∧ packDim X = exponent (Real.sqrt 2) ∧
    boxDim X = exponent (Real.sqrt 2) ∧ assouadDim X = exponent (Real.sqrt 2) := by
  have h := infinite_affine infinite_slopes
  exact same_dimensions h (le_antisymm
    ((haus_pack _).trans ((pack_box _).trans ((box_assouad _).trans h)))
    (even_dimension.ge.trans (dimH_mono even_example)))

end TritCantor
