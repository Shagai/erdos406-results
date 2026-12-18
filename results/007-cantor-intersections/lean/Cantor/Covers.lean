import Cantor.Metric

/-! The mass estimate for arbitrary covers follows by counting a common
refinement of a finite cylinder subcover. Singleton sets are charged to an
arbitrarily small summable budget. No invariant measure is assumed. -/
noncomputable section
namespace TritCantor
open scoped MeasureTheory ENNReal NNReal Topology Classical
open MeasureTheory MeasureTheory.Measure Filter Finset

variable {X : Set Z3} {t C K : ℝ}

theorem refinement (hg : Growth X t C) (ht : 0 < t)
    (s : Finset ℕ) (n p : ℕ → ℕ) (hc : X ⊆ ⋃ i ∈ s, cylinder (n i) (p i)) :
    ((boxes X (s.sup n)).card : ℝ) ≤ t^(s.sup n)*C * (∑ i ∈ s, t⁻¹ ^ n i) := by
  let N := s.sup n
  let V := fun i => boxes (X ∩ cylinder (n i) (p i)) N
  have hsub : boxes X N ⊆ s.biUnion V := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_boxes.mp hj
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hc hx)
    obtain ⟨h,h'⟩ := Set.mem_iUnion.mp hi
    exact mem_biUnion.mpr ⟨i,h,mem_boxes.mpr ⟨x,⟨hx,h'⟩,rfl⟩⟩
  have hcard : ((boxes X N).card : ℝ) ≤ ∑ i ∈ s, ((V i).card : ℝ) := by
    exact_mod_cast ((card_le_card hsub).trans card_biUnion_le)
  apply le_trans hcard
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hle : n i ≤ N := le_sup hi
  have h := hg.2 (n i) (p i) (N - n i)
  rw [Nat.add_sub_of_le hle] at h
  apply le_trans h
  change t^(N-n i)*C ≤ t^N*C*(t⁻¹)^n i
  have he : t^(N-n i)*(t^n i) = t^N := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [← he, inv_pow]
  exact le_of_eq (by field_simp; ring)

theorem cylinder_cost (hg : Growth X t C) (hk : Thick X t K) (ht : 0 < t)
    (s : Finset ℕ) (n p : ℕ → ℕ) (hc : X ⊆ ⋃ i ∈ s, cylinder (n i) (p i)) :
    (K*C)⁻¹ ≤ ∑ i ∈ s, t⁻¹ ^ n i := by
  have hK := hk.1
  have hC := hg.1
  have hl := (hk.2 (s.sup n)).trans
    (mul_le_mul_of_nonneg_right (refinement hg ht s n p hc) hK.le)
  have h : 1 ≤ K*C * ∑ i ∈ s, t⁻¹ ^ n i := by
    apply le_of_mul_le_mul_left _ (pow_pos ht (s.sup n))
    rw [mul_one]
    exact hl.trans (le_of_eq (by ring))
  rw [← one_div, div_le_iff₀ (by positivity), mul_comm]
  exact h

theorem thin_cylinder (ht : 1 < t) {ε : ℝ≥0∞} (hε : 0 < ε)
    (s : Set Z3) (hs : s.Subsingleton) :
    ∃ n p, s ⊆ cylinder n p ∧ ENNReal.ofReal (t⁻¹^n) ≤ ε := by
  have ht' : 0 < t := by linarith
  have hz : Tendsto (fun n : ℕ => ENNReal.ofReal (t⁻¹^n)) atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr ht').le (by rw [← one_div,div_lt_iff ht',one_mul]; exact ht)
    simpa using ENNReal.tendsto_ofReal hh
  obtain ⟨n,hn⟩ := (hz.eventually (gt_mem_nhds hε)).exists
  by_cases h : s.Nonempty
  · obtain ⟨x,hx⟩ := h
    exact ⟨n,pre x n,fun y hy => congrArg (fun z => pre z n) (hs hy hx),hn.le⟩
  exact ⟨n,0,fun x hx => False.elim (h ⟨x,hx⟩),hn.le⟩

theorem round_cover (ht : 1 < t) {ε : ℝ≥0∞} (hε : 0 < ε) (s : Set Z3) :
    ∃ n p, s ⊆ cylinder n p ∧ ENNReal.ofReal (t⁻¹^n) ≤
      (⨆ _ : s.Nonempty, EMetric.diam s ^ Real.logb 3 t) + ε := by
  by_cases hs : s.Subsingleton
  · obtain ⟨n,p,h,he⟩ := thin_cylinder ht hε s hs
    exact ⟨n,p,h,he.trans le_add_self⟩
  have he : ∃ n, ∃ x ∈ s, ∃ y ∈ s, dist x y = rad n := by
    unfold Set.Subsingleton at hs
    push_neg at hs
    obtain ⟨x,hx,y,hy,ne⟩ := hs
    obtain ⟨n,hn⟩ := level ne
    exact ⟨n,x,hx,y,hy,hn⟩
  let n := Nat.find he
  obtain ⟨x,hx,y,hy,eq⟩ := Nat.find_spec he
  refine ⟨n,pre x n,?_,?_⟩
  · intro z hz
    by_cases h : z = x
    · rw [h]; exact rfl
    obtain ⟨j,hj⟩ := level h
    exact pre_eq.mpr (hj.le.trans (rad_decreasing.antitone
      (Nat.find_min' he ⟨z,hz,x,hx,hj⟩)))
  have hdiam := EMetric.edist_le_diam_of_mem hx hy
  rw [edist_dist,eq] at hdiam
  rw [← scale_cost ht]
  exact (ENNReal.rpow_le_rpow hdiam (Real.logb_pos (by norm_num) ht).le).trans
    ((le_iSup (fun _ : s.Nonempty => EMetric.diam s ^ Real.logb 3 t) ⟨x,hx⟩).trans le_self_add)

theorem countable_cost (hg : Growth X t C) (hk : Thick X t K) (ht : 1 < t)
    (hc : IsCompact X) (U : ℕ → Set Z3) (hu : X ⊆ ⋃ i, U i) :
    ENNReal.ofReal ((K*C)⁻¹) ≤
      ∑' i, ⨆ _ : (U i).Nonempty, EMetric.diam (U i) ^ Real.logb 3 t := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨δ,hδ,hsmall⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.coe_pos.mpr hε).ne' ℕ
  choose n p hn hp using fun i => round_cover ht (hδ i) (U i)
  have hsub : X ⊆ ⋃ i, cylinder (n i) (p i) := hu.trans (Set.iUnion_mono hn)
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover _ (fun i => open_cylinder (n i) (p i)) hsub
  have ht' : 0 < t := by linarith
  have h := ENNReal.ofReal_le_ofReal (cylinder_cost hg hk ht' s n p hs)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)] at h
  refine le_trans (h.trans (ENNReal.sum_le_tsum s)) ?_
  refine le_trans (ENNReal.tsum_le_tsum hp) ?_
  rw [ENNReal.tsum_add]
  exact add_le_add le_rfl hsmall.le

section Borel
variable [MeasurableSpace Z3] [BorelSpace Z3]

theorem measure_lower (hg : Growth X t C) (hk : Thick X t K) (ht : 1 < t)
    (hc : IsCompact X) :
    ENNReal.ofReal ((K*C)⁻¹) ≤ μH[Real.logb 3 t] X := by
  rw [hausdorffMeasure_apply]
  refine le_iSup_of_le 1 (le_iSup_of_le (by exact zero_lt_one) ?_)
  refine le_iInf fun U => le_iInf fun hu => le_iInf fun _ => ?_
  exact countable_cost hg hk ht hc U hu

end Borel

theorem exact_dimension (hg : Growth X t C) (hk : Thick X t K) (ht : 1 < t)
    (hc : IsCompact X) : dimH X = exponent t := by
  borelize Z3
  have hK := hk.1
  have hC := hg.1
  have hpos : 0 < ENNReal.ofReal ((K*C)⁻¹) := ENNReal.ofReal_pos.mpr (by positivity)
  refine le_antisymm (hg.dimension ht) ?_
  let d : ℝ≥0 := ⟨Real.logb 3 t, (Real.logb_pos (by norm_num) ht).le⟩
  have h : exponent t = d := ENNReal.ofReal_coe_nnreal (p:=d)
  rw [h]
  exact le_dimH_of_hausdorffMeasure_ne_zero (hpos.trans_le (measure_lower hg hk ht hc)).ne'

end TritCantor
