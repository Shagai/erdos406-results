import Cantor.SixSharp
import Cantor.Cubic

/-! Normalize the endpoint factors to recover an explicit prefactor
at most 2^l, where l is the repeated level. -/
noncomputable section
namespace TritCantor.Normalized
open Finset Paired
open scoped Classical

variable {X : Set Z3} {f : Form} {a b r s i : ℕ} {S T : Finset Z3} {u v C K : ℝ}

theorem promote (h : Growth X u C) (hu : 0 < u) (rate : u ≤ v) (bound : C ≤ K) :
    Growth X v K := by
  refine ⟨lt_of_lt_of_le h.1 bound,?_⟩
  intro m p n
  exact (h.2 m p n).trans (mul_le_mul (pow_le_pow_left hu.le rate n) bound h.1.le
    (pow_nonneg (hu.le.trans rate) n))

theorem lower {g : Scorer} {c : ℕ} (h : ∀ S i, c ≤ g S i) (S i n) :
    (c:ℝ)^n ≤ seg g S i n := by
  have e : (∏ _j ∈ range n, (c:ℝ)) ≤ seg g S i n :=
    prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_le.mpr (h _ _))
  simpa using e

theorem floor_bound (ha : a < b) (S i) :
    (560000:ℝ)^(a+b) ≤ weight a b S i := by
  have a0 : ∀ S i, 700 ≤ aScore S i := fun S i => by unfold aScore; cases live S i <;> decide
  have b0 : ∀ S i, 700 ≤ bScore S i := fun S i => by unfold bScore; cases live S i <;> decide
  have c0 : ∀ S i, 700 ≤ cScore S i := fun S i => by unfold cScore; cases live S i <;> decide
  have d0 : ∀ S i, 800 ≤ dScore a S i := fun S i => by
    unfold dScore
    exact (by decide : ∀ x y, 800 ≤ D x y) _ _
  have e0 : ∀ S i, 800 ≤ eScore b S i := fun S i => by
    unfold eScore
    exact (by decide : ∀ x y, 800 ≤ E x y) _ _
  have h1 := lower a0 S i a
  have h2 := lower b0 S (i+a) (b-a)
  have h3 := lower c0 S (i+b) a
  have h4 := lower d0 S i b
  have h5 := lower e0 S i a
  have h12 := mul_le_mul h1 h2 (by positivity) (seg_pos _ _ _ _)
  have h123 := mul_le_mul h12 h3 (by positivity)
    (mul_nonneg (seg_pos _ _ _ _) (seg_pos _ _ _ _))
  have h45 := mul_le_mul h4 h5 (by positivity) (seg_pos _ _ _ _)
  rw [← pow_add,Nat.add_sub_of_le ha.le,← pow_add,add_comm b a] at h123
  rw [← pow_add,add_comm b a] at h45
  unfold weight
  rw [mul_assoc _ (seg (dScore a) S i b),show (560000:ℝ)=700*800 by norm_num,mul_pow]
  exact mul_le_mul h123 h45 (by positivity) ((by positivity : 0 ≤ (700:ℝ)^(a+b)).trans h123)

theorem ceiling_bound (ha : a < b) (S i) :
    weight a b S i ≤ (1000000:ℝ)^(a+b) := by
  have h := (bounds a b S i).2
  rw [← pow_add,Nat.add_sub_of_le ha.le,← pow_add,← pow_add,← pow_add,
    show b+a+b+a=(a+b)+(a+b) by omega,pow_add,← mul_pow,
    show (1000:ℝ)*1000=1000000 by norm_num] at h
  exact h

theorem sharper (wf : Works f X) (ha : 0 < a) (hb : a < b)
    (br : Block X r) (bl : Block X (a+b)) (cs : Coupled X (a+b) s)
    (order : r=a ∧ s=b ∨ r=b ∧ s=a) : Growth X Extra.L (2^(a+b)) := by
  let K := (560000:ℝ)^(a+b)
  have hk : 0 < K := by dsimp only [K]; positivity
  refine weight_growth wf Extra.lpos (by positivity) (fun U j => weight a b U j / K) ?_ ?_ ?_
  · intro U j
    refine ⟨(one_le_div hk).mpr (floor_bound hb _ _),(div_le_iff₀ hk).mpr ?_⟩
    dsimp only [K]
    rw [← mul_pow]
    exact (ceiling_bound hb U j).trans (pow_le_pow_left (by norm_num) (by norm_num) _)
  · intro U V j sub
    dsimp only
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (one_step ha hb sub _) hk.le
  · intro V L R j sub hl hr cr live
    dsimp only
    rw [← add_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (two_step ha hb br bl cs order sub hl hr cr live) hk.le

end TritCantor.Normalized
