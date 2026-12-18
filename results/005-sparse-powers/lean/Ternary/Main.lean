import Ternary.Long
import Ternary.Weighted.Tenth
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Set.Card

/-! Unconditional statements for ordinary ternary digits, including n = 0. -/
namespace Ternary
open Finset Word Scale Weighted Filter

def sparse (K : ℕ) : Set ℕ := {n | weight n ≤ K}
noncomputable def mass (n : ℕ) : ℝ := 1 / (weight n : ℝ)^10

theorem profiles :
    ∃ N : ℕ → ℝ → ℕ, (∀ n a, 0 < N n a) ∧ (∀ n, Antitone (N n)) ∧
      (∀ E, PairGrowth E 1 N) ∧ ∀ n, N n 256 ≤ weight n := by
  choose P f good eq count using Word.repr
  refine ⟨fun n => profile (P n),?_,?_,?_,?_⟩
  · intro n a
    apply packing_pos
    by_contra! he
    have h := eq n
    simp only [he,Word.val,sum_empty] at h
    exact (by positivity : 0 < 2^n).ne h
  · exact fun n => (packing_antitone (P n)).comp_monotone Nat.floor_mono
  · intro E s hs j u hu hu' hu'' x _ y _ hxy hv hv'
    have he : Word.val (P y) (f y) = 2^(y-x) * Word.val (P x) (f x) := by
      rw [eq,eq,← pow_add,Nat.sub_add_cancel hxy.le]
    exact choose_endpoint long (good x) (good y) he (by simpa using hs) hu hu' hu'' hv hv'
  · intro n
    exact (packing_le_card (P n) _).trans_eq (count n)

theorem weight_pos (n : ℕ) : 0 < weight n := by
  obtain ⟨N,hp,_,_,hi⟩ := profiles
  exact (hp n _).trans_le (hi n)

theorem finite_moment (E : Finset ℕ) :
    (∑ n ∈ E, mass n ≤ 41000) ∧
    ((∀ x ∈ E, ∀ y ∈ E, x < y → 410 ≤ y-x) → ∑ n ∈ E, mass n ≤ 100) := by
  obtain ⟨N,hp,hm,hg,hi⟩ := profiles
  simpa [mass] using tenth_moment E 1 N weight (by decide) (fun x _ a _ => hp x a)
    (fun x _ _ _ _ h => hm x h) (by simpa using hg E) (fun n _ => by simpa using hi n)

theorem moment : Summable mass ∧ (∑' n : ℕ, mass n) ≤ 41000 := by
  have hfin := fun E => (finite_moment E).1
  have hs : Summable mass := summable_of_sum_le (by intro n; unfold mass; positivity) hfin
  exact ⟨hs, le_of_tendsto hs.hasSum (Eventually.of_forall hfin)⟩

theorem finite_cover (E : Finset ℕ) (K : ℕ) (hE : (↑E : Set ℕ) ⊆ sparse K) :
    ∃ F ⊆ E, F.card ≤ 100*K^10 ∧
    (∀ y ∈ E, ∃ x ∈ F, x ≤ y ∧ y-x < 410) ∧ E.card ≤ 41000*K^10 := by
  by_cases hk : K = 0
  · have he : E = ∅ := by
      refine eq_empty_of_forall_notMem fun n hn => ?_
      have hh : weight n ≤ K := hE hn
      have := weight_pos n
      omega
    exact ⟨∅,by simp [he]⟩
  obtain ⟨N,hp,hm,hg,hi⟩ := profiles
  simpa using tenth_cover E 1 K N (by decide) (by omega) (fun x _ a _ => hp x a)
    (fun x _ _ _ _ h => hm x h) (by simpa using hg E)
    (fun x hx => by simpa using (hi x).trans (show weight x ≤ K from hE hx))

theorem sparse_finite (K : ℕ) : (sparse K).Finite := by
  by_contra hinf
  obtain ⟨E,he,hcard⟩ := Set.Infinite.exists_subset_card_eq (s := sparse K) hinf (41000*K^10+1)
  obtain ⟨_,_,_,_,h⟩ := finite_cover E K he
  omega

theorem sparse_bound (K : ℕ) : (sparse K).ncard ≤ 41000*K^10 ∧
    ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ sparse K ∧ F.card ≤ 100*K^10 ∧
      ∀ y ∈ sparse K, ∃ x ∈ F, x ≤ y ∧ y-x < 410 := by
  let S := (sparse_finite K).toFinset
  have hs : (↑S : Set ℕ) = sparse K := Set.Finite.coe_toFinset _
  obtain ⟨F,hF,hcard,hcov,hcnt⟩ := finite_cover S K hs.subset
  rw [Set.ncard_eq_toFinset_card (sparse K) (sparse_finite K)]
  exact ⟨hcnt,F,fun _ hn => hs.subset (hF hn),hcard,fun y hy => hcov y (hs.symm.subset hy)⟩

end Ternary
