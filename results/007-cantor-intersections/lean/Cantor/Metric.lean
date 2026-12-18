import Cantor.Attainment
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Cylinder estimates in the actual metric of the 3-adic integers. -/
noncomputable section
namespace TritCantor
open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory MeasureTheory.Measure Filter
open Erdos406Lab.Pressure

def exponent (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.logb 3 t)

variable {t C : ℝ} {X : Set Z3}

theorem rate_one {d : ℕ} (h : DistanceRate d 1 t) : 1 < t := by
  nlinarith [h.2.1,h.2.2.1]

theorem rad_tendsto : Tendsto rad atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3:ℝ)⁻¹) (by norm_num)

theorem scale_cost (ht : 1 < t) (n : ℕ) :
    ENNReal.ofReal (rad n) ^ Real.logb 3 t = ENNReal.ofReal (t⁻¹ ^ n) := by
  have h3 : (1:ℝ) < 3 := by norm_num
  have ht' : 0 < t := by linarith
  rw [ENNReal.ofReal_rpow_of_nonneg (rad_pos n).le (Real.logb_pos h3 ht).le, rad,
    ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (3:ℝ)⁻¹),mul_comm,
    Real.rpow_mul_natCast (by norm_num : 0 ≤ (3:ℝ)⁻¹),
    Real.inv_rpow (by norm_num : 0 ≤ (3:ℝ)),Real.rpow_logb (by norm_num) h3.ne' ht']

theorem diam_cylinder (n p : ℕ) : EMetric.diam (cylinder n p) ≤ ENNReal.ofReal (rad n) := by
  apply EMetric.diam_le
  intro x hx y hy
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal
    (pre_eq.mp ((hx : pre x n = p).trans (hy : pre y n = p).symm))

theorem open_cylinder (n p : ℕ) : IsOpen (cylinder n p) := by
  refine Metric.isOpen_iff.mpr ?_
  intro x hx
  refine ⟨rad n,rad_pos _,?_⟩
  intro y hy
  exact (pre_eq.mpr (Metric.mem_ball.mp hy).le).trans (hx : pre x n = p)

theorem closed_clean : IsClosed cantorSet := by
  rw [← isOpen_compl_iff]
  refine Metric.isOpen_iff.mpr ?_
  intro x hx
  change ¬ ∀ i, trit x i ≤ 1 at hx
  obtain ⟨i,hi⟩ := not_forall.mp hx
  refine ⟨rad i,rad_pos _,?_⟩
  intro y hy hc
  exact hi ((trit_eq (Metric.mem_ball.mp hy)) ▸ (hc : Clean y) i)

theorem compact_shape (D : Finset ℤ) : IsCompact (shape D) := by
  have e : shape D = cantorSet ∩ ⋂ k ∈ D,
      (fun x : Z3 => (1+3^k.toNat)*x) ⁻¹' cantorSet := by
    ext x
    simp only [shape,Set.mem_setOf_eq,Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage,cantorSet]
  rw [e]
  exact (closed_clean.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    closed_clean.preimage (continuous_const.mul continuous_id))).isCompact

section Borel
variable [MeasurableSpace Z3] [BorelSpace Z3]

theorem global_measure_le (hg : ∀ n, ((boxes X n).card : ℝ) ≤ t^n*C) (ht : 1 < t) :
    μH[Real.logb 3 t] X ≤ ENNReal.ofReal C := by
  let U : (n : ℕ) → ↥(boxes X n) → Set Z3 := fun n p => cylinder n p.val
  have hr : Tendsto (fun n => ENNReal.ofReal (rad n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal rad_tendsto
  have hU (n : ℕ) : X ⊆ ⋃ i, U n i := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨pre x n,mem_boxes.mpr ⟨x,hx,rfl⟩⟩,rfl⟩
  apply le_trans (hausdorffMeasure_le_liminf_sum (Real.logb 3 t) X _ hr U
    (Eventually.of_forall (fun n i => diam_cylinder n i.val)) (Eventually.of_forall hU))
  refine liminf_le_of_le (by isBoundedDefault) ?_
  intro b hb
  obtain ⟨n,hn⟩ := hb.exists
  have hp : 0 < t := by linarith
  have hcost : (↑(boxes X n).card : ℝ) * t⁻¹ ^ n ≤ C := by
    apply le_trans (mul_le_mul_of_nonneg_right (hg n) (by positivity))
    rw [mul_comm (t^n),mul_assoc,← mul_pow,mul_inv_cancel₀ hp.ne',one_pow,mul_one]
  refine le_trans hn ?_
  calc
    (∑ i, EMetric.diam (U n i) ^ Real.logb 3 t)
        ≤ ∑ _i : ↥(boxes X n), ENNReal.ofReal (t⁻¹^n) := by
          apply Finset.sum_le_sum
          intro i _
          rw [← scale_cost ht]
          exact ENNReal.rpow_le_rpow (diam_cylinder _ _) (Real.logb_pos (by norm_num) ht).le
    _ = ENNReal.ofReal ((↑(boxes X n).card : ℝ) * t⁻¹ ^ n) := by
          rw [Finset.sum_const, Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
            ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hcost

theorem Growth.measure_le (hg : Growth X t C) (ht : 1 < t) :
    μH[Real.logb 3 t] X ≤ ENNReal.ofReal C := global_measure_le hg.global_bound ht

end Borel

theorem Growth.dimension (hg : Growth X t C) (ht : 1 < t) : dimH X ≤ exponent t := by
  borelize Z3
  let d : ℝ≥0 := ⟨Real.logb 3 t, (Real.logb_pos (by norm_num) ht).le⟩
  have h : exponent t = d := ENNReal.ofReal_coe_nnreal (p:=d)
  rw [h]
  exact dimH_le_of_hausdorffMeasure_ne_top
    (ne_of_lt ((hg.measure_le ht).trans_lt ENNReal.ofReal_lt_top))

end TritCantor
