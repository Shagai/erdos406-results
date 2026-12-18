import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-! A causal bound for products summed over subsets of a finite integer interval. -/

namespace Erdos406Lab.Pressure

open Finset

/-- Integer positions from 0 through n−1, with all differences taken in ℤ. -/
noncomputable def sites (n : ℕ) : Finset ℤ := (range n).image Nat.cast

theorem mem_sites {n : ℕ} {a : ℤ} : a ∈ sites n ↔ 0 ≤ a ∧ a < n := by
  simp only [sites, mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    have he := Int.toNat_of_nonneg h.1
    exact ⟨a.toNat, by omega, he⟩

theorem sites_succ (n : ℕ) : sites (n + 1) = insert (n : ℤ) (sites n) := by
  rw [sites, range_add_one, image_insert, sites]

theorem card_sites (n : ℕ) : (sites n).card = n := by
  rw [sites, card_image_of_injective _ (show Function.Injective (Nat.cast : ℕ → ℤ) from Int.ofNat_injective), card_range]

theorem sum_fork (n : ℕ) (f : Finset ℤ → ℝ) :
    (∑ A ∈ (sites (n+1)).powerset, f A) =
      ∑ A ∈ (sites n).powerset, (f A + f (insert (n : ℤ) A)) := by
  have hn (A : Finset ℤ) (h : A ∈ (sites n).powerset) : (n : ℤ) ∉ A := by
    intro ha
    exact lt_irrefl _ (mem_sites.mp ((mem_powerset.mp h) ha)).2
  rw [sites_succ, powerset_insert, sum_union, sum_image, sum_add_distrib]
  · intro A hA B hB heq
    have hh := congrArg (fun U : Finset ℤ => U.erase n) heq
    simpa only [erase_insert (hn A hA), erase_insert (hn B hB)] using hh
  · apply disjoint_left.mpr
    intro A hA h
    obtain ⟨B, _, rfl⟩ := mem_image.mp h
    exact hn _ hA (mem_insert_self _ _)

/-- The first n positions are free. Only the zero branch is taken thereafter.
The first causal hypothesis lets us compute a prefix before choosing the next bit. -/
theorem bound_tree (W : Finset ℤ → ℕ → ℝ) (R T : ℝ)
    (hr : 0 ≤ R) (ht : 0 ≤ T) (hw : ∀ A i, 0 ≤ W A i)
    (hpast : ∀ (A : Finset ℤ) (i j : ℕ), i < j → W (insert (j : ℤ) A) i = W A i)
    (hfork : ∀ (A : Finset ℤ) (i : ℕ), (i : ℤ) ∉ A →
      W A i + W (insert (i : ℤ) A) i ≤ R)
    (hzero : ∀ (A : Finset ℤ) (i : ℕ), (i : ℤ) ∉ A → W A i ≤ T)
    (n p : ℕ) :
    (∑ A ∈ (sites n).powerset, ∏ i ∈ range (n + p), W A i) ≤ R ^ n * T ^ p := by
  have hbase (m : ℕ) : (∑ A ∈ (sites m).powerset, ∏ i ∈ range m, W A i) ≤ R ^ m := by
    induction m with
    | zero => simp [sites]
    | succ m ih =>
      rw [sum_fork, pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih hr)
      rw [sum_mul]
      refine sum_le_sum ?_
      intro A hA
      have hn : (m : ℤ) ∉ A := fun ha =>
        lt_irrefl _ (mem_sites.mp (mem_powerset.mp hA ha)).2
      have he : (∏ i ∈ range m, W (insert (m : ℤ) A) i) = ∏ i ∈ range m, W A i :=
        prod_congr rfl (fun i hi => hpast A i m (mem_range.mp hi))
      rw [prod_range_succ, prod_range_succ, he, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hfork A m hn) (prod_nonneg fun i _ => hw A i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hbase n) (pow_nonneg ht p))
  rw [sum_mul]
  refine sum_le_sum ?_
  intro A hA
  rw [prod_range_add]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hw A i)
  have hh (i : ℕ) : ((n+i : ℕ) : ℤ) ∉ A := by
    intro ha
    have := (mem_sites.mp (mem_powerset.mp hA ha)).2
    omega
  calc
    _ ≤ ∏ _i ∈ range p, T := prod_le_prod (fun i _ => hw A _) (fun i _ => hzero A _ (hh i))
    _ = T ^ p := by rw [prod_const, card_range]

end Erdos406Lab.Pressure
