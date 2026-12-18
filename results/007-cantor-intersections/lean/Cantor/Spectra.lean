import Cantor.Limit

/-! Cylinder definitions in the discrete-scale ultrametric and the
countable-cover definition of packing dimension. For dimH we use Mathlib. -/
noncomputable section
namespace TritCantor
open scoped ENNReal NNReal Topology
open Erdos406Lab.Pressure Filter

def boxDim (X : Set Z3) : ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : 1 < t) (_ : ∃ C : ℝ, 0 < C ∧
    ∀ n, ((boxes X n).card : ℝ) ≤ t^n*C), exponent t

def assouadDim (X : Set Z3) : ℝ≥0∞ :=
  ⨅ (t : ℝ) (_ : 1 < t) (_ : ∃ C, Growth X t C), exponent t

def packDim (X : Set Z3) : ℝ≥0∞ :=
  ⨅ (U : Set (Set Z3)) (_ : U.Countable) (_ : X ⊆ ⋃₀ U), ⨆ Y : U, boxDim Y.val

variable {X Y : Set Z3} {t C : ℝ}

theorem haus_box (X : Set Z3) : dimH X ≤ boxDim X := by
  borelize Z3
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun h => ?_
  obtain ⟨C,_,hC⟩ := h
  let d : ℝ≥0 := ⟨Real.logb 3 t,(Real.logb_pos (by norm_num) ht).le⟩
  have h : exponent t = d := ENNReal.ofReal_coe_nnreal (p:=d)
  rw [h]
  exact dimH_le_of_hausdorffMeasure_ne_top
    ((global_measure_le hC ht).trans_lt ENNReal.ofReal_lt_top).ne

theorem haus_pack (X : Set Z3) : dimH X ≤ packDim X := by
  refine le_iInf fun U => le_iInf fun hc => le_iInf fun hu => ?_
  haveI := hc.to_subtype
  have h : X ⊆ ⋃ Y : U, Y.val := by
    intro x hx
    obtain ⟨y,hy,he⟩ := Set.mem_sUnion.mp (hu hx)
    exact Set.mem_iUnion.mpr ⟨⟨y,hy⟩,he⟩
  refine le_trans (dimH_mono h) ?_
  rw [dimH_iUnion]
  exact iSup_mono fun i => haus_box i.val

theorem pack_box (X : Set Z3) : packDim X ≤ boxDim X := by
  have h : X ⊆ ⋃₀ ({X} : Set (Set Z3)) := by simp
  refine iInf_le_of_le {X} (iInf_le_of_le (Set.countable_singleton X) (iInf_le_of_le h ?_))
  apply iSup_le
  rintro ⟨Y,hY⟩
  exact le_of_eq (congrArg boxDim (Set.mem_singleton_iff.mp hY))

theorem box_assouad (X : Set Z3) : boxDim X ≤ assouadDim X := by
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun h => ?_
  obtain ⟨C,hC⟩ := h
  exact iInf_le_of_le t (iInf_le_of_le ht (iInf_le_of_le ⟨C,hC.1,hC.global_bound⟩ le_rfl))

theorem pack_mono (h : X ⊆ Y) : packDim X ≤ packDim Y := by
  refine le_iInf fun U => le_iInf fun hc => le_iInf fun hu => ?_
  exact iInf_le_of_le U (iInf_le_of_le hc (iInf_le_of_le (h.trans hu) le_rfl))

theorem Growth.assouad (hg : Growth X t C) (ht : 1 < t) : assouadDim X ≤ exponent t :=
  iInf_le_of_le t (iInf_le_of_le ht (iInf_le_of_le ⟨C,hg⟩ le_rfl))

theorem same_dimensions {r : ℝ≥0∞} (ha : assouadDim X ≤ r) (hh : dimH X = r) :
    dimH X = r ∧ packDim X = r ∧ boxDim X = r ∧ assouadDim X = r := by
  have h1 := hh.ge.trans (haus_pack X)
  have h2 := h1.trans (pack_box X)
  have h3 := h2.trans (box_assouad X)
  exact ⟨hh,le_antisymm ((pack_box X).trans ((box_assouad X).trans ha)) h1,
    le_antisymm ((box_assouad X).trans ha) h2,le_antisymm ha h3⟩

theorem three_assouad {f g h : Form} (ha : Admissible f g h)
    (ht : DistanceRate 2 1 t) : assouadDim (triple f g h) ≤ exponent t := by
  obtain ⟨fg,fh,gh,hf,hg,hh⟩ := ha
  obtain ⟨_,hg'⟩ := three_forms fg fh gh (hf.trans hg.symm) (hf.trans hh.symm) ht
  exact hg'.assouad (rate_one ht)

theorem sharp_all {d q : ℕ} (hd : 0 < d) (hq : 0 < q) (ht : DistanceRate d 1 t) :
    let X := shape (odds d q)
    dimH X = exponent t ∧ packDim X = exponent t ∧
      boxDim X = exponent t ∧ assouadDim X = exponent t :=
  same_dimensions ((sharp_growth hd hq ht).1.assouad (rate_one ht)) (odd_dimension hd hq ht)

theorem pack_upper {J d : ℕ} (hd : 0 < d) (hJ : 2^(d-1) < J)
    (ht : DistanceRate d 1 t) : packDim (visits J) ≤ exponent t := by
  let A := {S : Finset ℕ // (∀ m ∈ S, m % 3 = 1) ∧ J ≤ S.card}
  let U := fun S : A => family S.val integerForm
  have h : visits J ⊆ ⋃₀ Set.range U := by
    rw [Set.sUnion_range]
    rintro x ⟨S,_,h,hs,hx⟩
    refine Set.mem_iUnion.mpr ⟨⟨S,h,hs⟩,?_⟩
    intro a ha
    change a ∈ S at ha
    simpa only [Form.atPoint,integerForm,dif_pos (h a ha),add_zero] using hx a ha
  refine iInf_le_of_le (Set.range U) (iInf_le_of_le (Set.countable_range U) (iInf_le_of_le h ?_))
  refine iSup_le ?_
  rintro ⟨Y,S,rfl⟩
  obtain ⟨_,hg⟩ := arbitrary_family (integer_valid S.property.1) hd
    (hJ.trans_le S.property.2) ht
  exact (box_assouad _).trans (hg.assouad (rate_one ht))

theorem pack_three (ht : DistanceRate 2 1 t) :
    packDim (visits 3) = exponent t :=
  le_antisymm (pack_upper (by decide : 0 < 2) (by decide) ht)
    ((visits_three ht).ge.trans (haus_pack _))

theorem pack_estimate {J : ℕ} (hJ : 2 ≤ J) :
    packDim (visits J) ≤ ENNReal.ofReal (upperValue J) := by
  let d := Nat.log 2 (J-1) + 1
  have hd : 0 < d := Nat.succ_pos _
  have hlo : 2^(d-1) < J := by
    have h := Nat.pow_log_le_self 2 (show J-1 ≠ 0 by omega)
    dsimp only [d]; rw [Nat.add_sub_cancel]
    omega
  have hhi : J ≤ 2^d := by
    have he : J-1 < 2^d := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (J-1)
    omega
  obtain ⟨t,ht,_⟩ := unique_distance_rate d (show (0:ℝ)<1 by norm_num)
  exact (pack_upper hd hlo ht).trans
    (ENNReal.ofReal_le_ofReal (rate_excess hd ht (by omega) hhi))

theorem exceptional_packing : packDim exceptional = exponent (Real.sqrt 2) := by
  refine le_antisymm (ge_of_tendsto upper_tendsto ?_)
    (exceptional_dimension.ge.trans (haus_pack _))
  exact (eventually_ge_atTop 2).mono fun J h =>
    (pack_mono (exceptional_visits J)).trans (pack_estimate h)

theorem pack_limit : Tendsto (fun J => packDim (visits J)) atTop
    (𝓝 (exponent (Real.sqrt 2))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper_tendsto ?_ ?_
  · exact Eventually.of_forall fun J =>
      exceptional_packing.ge.trans (pack_mono (exceptional_visits J))
  exact (eventually_ge_atTop 2).mono fun _ h => pack_estimate h

end TritCantor
