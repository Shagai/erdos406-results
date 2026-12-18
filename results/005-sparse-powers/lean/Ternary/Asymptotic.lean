import Ternary.Main
import Ternary.Signed.Main

/-! Summability gives a strict asymptotic improvement, without an
effective rate. This uses the complete set of exponents at each K. -/
namespace Ternary
open Finset Filter

variable {α : Type} [DecidableEq α] {μ : α → ℝ}

theorem tail_mass (hs : Summable μ) (hn : ∀ i, 0 ≤ μ i) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset α, ∀ E : Finset α, ∑ n ∈ E \ F, μ n < ε := by
  have h : ∀ᶠ F : Finset α in atTop, (∑' n, μ n) - ε < ∑ n ∈ F, μ n :=
    (tendsto_order.mp hs.hasSum).1 _ (by linarith)
  obtain ⟨F,hF⟩ := h.exists
  refine ⟨F,fun E => ?_⟩
  have hd : Disjoint (E \ F) F := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
  have hh := hs.sum_le_tsum ((E \ F) ∪ F) (fun i _ => hn i)
  rw [sum_union hd] at hh
  linarith

theorem threshold_limit (S : ℕ → Set α) (hf : ∀ K, (S K).Finite)
    (hs : Summable μ) (hn : ∀ i, 0 ≤ μ i)
    (hm : ∀ K, ∀ i ∈ S K, 1/(K:ℝ)^10 ≤ μ i) :
    Tendsto (fun K : ℕ => ((S K).ncard:ℝ)/(K:ℝ)^10) atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun K => ha.trans_le (by positivity))
  intro ε hε
  have hp : 0 < ε/2 := by positivity
  obtain ⟨F,hF⟩ := tail_mass hs hn hp
  obtain ⟨b,hb⟩ := exists_nat_gt ((F.card:ℝ)/(ε/2))
  apply eventually_atTop.mpr
  refine ⟨b+1,fun K hK => ?_⟩
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hk' : 0 < (K:ℝ)^10 := by positivity
  have small : (F.card:ℝ)/(K:ℝ)^10 < ε/2 := by
    have hlo : (b:ℝ) ≤ K := by exact_mod_cast (by omega : b ≤ K)
    have hh := hb.trans_le (hlo.trans (le_self_pow₀ hk (by decide : 10 ≠ 0)))
    rw [div_lt_iff₀ hp,mul_comm] at hh
    exact (div_lt_iff₀ hk').mpr hh
  let E := (hf K).toFinset
  have big : ((E \ F).card:ℝ)/(K:ℝ)^10 < ε/2 := by
    apply lt_of_le_of_lt _ (hF E)
    calc
      _ = ∑ _n ∈ E \ F, 1/(K:ℝ)^10 := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      _ ≤ _ := by
        apply sum_le_sum
        intro n hn
        exact hm K n ((hf K).mem_toFinset.mp (mem_sdiff.mp hn).1)
  have hc : (E.card:ℝ) ≤ ((E \ F).card:ℝ)+F.card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := E) (t := F))
  rw [Set.ncard_eq_toFinset_card (S K) (hf K)]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right hc hk'.le)
  rw [add_div]
  linarith

theorem sparse_limit :
    Tendsto (fun K : ℕ => ((sparse K).ncard:ℝ)/(K:ℝ)^10) atTop (nhds 0) := by
  apply threshold_limit sparse sparse_finite moment.1 (fun _ => by unfold mass; positivity)
  intro K n hn
  have hw : (0:ℝ) < weight n := by exact_mod_cast weight_pos n
  exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < (weight n:ℝ)^10)
    (pow_le_pow_left₀ hw.le (Nat.cast_le.mpr (show weight n ≤ K from hn)) _)

namespace Signed

theorem few_limit {u : ℝ} {W : ℕ} (hu : u ≠ 0) (hw : 0 < W) :
    Tendsto (fun K : ℕ => ((few u W K).ncard:ℝ)/(K:ℝ)^10) atTop (nhds 0) := by
  let f := fun n : ℤ => 1/(least u W n:ℝ)^10
  have hs : Summable ((orbit u W).indicator f) :=
    summable_subtype_iff_indicator.mp (moment hu hw).1
  apply threshold_limit (few u W) (fun K => (covering hu hw K).1) hs
    (Set.indicator_nonneg (fun n _ => by unfold f; positivity))
  intro K n hn
  obtain ⟨k,hk,hr⟩ := hn
  have ho : n ∈ orbit u W := ⟨k,hr⟩
  rw [Set.indicator_of_mem ho]
  have ht := least_spec ho
  have hp : (0:ℝ) < least u W n := by exact_mod_cast ht.1.1
  exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < (least u W n:ℝ)^10)
    (pow_le_pow_left₀ hp.le (Nat.cast_le.mpr ((ht.2 k hr).trans hk)) _)

end Signed
end Ternary
