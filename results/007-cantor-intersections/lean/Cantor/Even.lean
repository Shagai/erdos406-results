import Cantor.Convergence

/-! Bolshakov's lower construction. The closure is taken in ℤ₃. -/
noncomputable section
namespace TritCantor
open Finset Erdos406Lab.Pressure

noncomputable def twice (A : Finset ℤ) := A.image (fun a : ℤ => 2*a)
def core : Set Z3 := {x | ∃ A : Finset ℤ, (∀ a ∈ A, 0 ≤ a) ∧ x = word (twice A)}
def evenSet := closure core

theorem even_core {A : Finset ℤ} (h : ∀ a ∈ A, 0 ≤ a) : ∀ i ∈ twice A, 0 ≤ i := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  have := h a ha
  omega

theorem even_in_shape (d : ℕ) : evenSet ⊆ shape (odds d 1) := by
  apply closure_minimal _ (compact_shape _).isClosed
  rintro _ ⟨A,hA,rfl⟩
  apply word_mem (even_core hA) (fun k hk => (odds_valid d (by decide : 0 < 1) k hk).1)
  intro a ha b hb he
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  obtain ⟨l,_,e⟩ := mem_image.mp he
  simp only [Nat.cast_one,mul_one] at e
  omega

theorem even_zero {x : Z3} (hx : x ∈ evenSet) {i : ℕ} (hi : i % 2 = 1) :
    trit x i = 0 := by
  obtain ⟨y,⟨A,hA,rfl⟩,h⟩ := Metric.mem_closure_iff.mp hx (rad i) (rad_pos i)
  have hn : (i:ℤ) ∉ twice A := by
    intro hh
    obtain ⟨a,_,e⟩ := mem_image.mp hh
    omega
  rw [trit_eq h, (word_digits (even_core hA)).2,if_neg hn]

theorem even_both : Both evenSet 1 := by
  intro x y z hx hy hz i hxy hxz
  by_cases h : i%2=1
  · exact (split_iff hxy.le).mp hxy ((even_zero hx h).trans (even_zero hy h).symm)
  have hi : (i+1)%2=1 := by omega
  exact (split_iff hxz.le).mp hxz ((even_zero hx hi).trans (even_zero hz hi).symm)

theorem even_growth : Growth evenSet (Real.sqrt 2) (2^1) := by
  have hw : Works identityForm evenSet := by
    intro x hx
    simpa [Form.atPoint, identityForm] using (even_in_shape 1 hx).1
  refine growth_of_samples (by norm_num) ?_
  intro S m n hs hp
  exact half_to_real _ _ _ (half_bound hw hs hp even_both)
    (by positivity) (Real.sq_sqrt (by norm_num)).ge

theorem even_lower (n : ℕ) : 2^(n/2) ≤ (boxes evenSet n).card := by
  have aux (A) (hA : A ∈ (sites (n/2)).powerset) : twice A ⊆ sites n := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have := mem_sites.mp (mem_powerset.mp hA ha)
    rw [mem_sites]
    omega
  rw [← card_sites (n/2),← card_powerset]
  refine card_le_card_of_injOn (fun A => pre (word (twice A)) n) ?_ ?_
  · intro A ha
    exact mem_boxes.mpr ⟨_,subset_closure (s:=core)
      ⟨A,fun _ h => (mem_sites.mp (mem_powerset.mp ha h)).1,rfl⟩,rfl⟩
  intro A ha B hb e
  have hi : Function.Injective (fun x : ℤ => 2*x) := by
    intro x y h
    dsimp at h
    omega
  exact image_injective hi (word_injection (aux A ha) (aux B hb) e)

theorem sqrt_gt_one : 1 < Real.sqrt 2 := by
  nlinarith [Real.sqrt_pos_of_pos (by norm_num : (0:ℝ)<2),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem even_thick : Thick evenSet (Real.sqrt 2) 2 := by
  refine ⟨by norm_num,fun n => ?_⟩
  calc
    Real.sqrt 2 ^ n ≤ Real.sqrt 2 ^ (2*(n/2+1)) := pow_le_pow_right sqrt_gt_one.le (by omega)
    _ = (2:ℝ)^(n/2)*2 := by rw [pow_mul,Real.sq_sqrt (by norm_num),pow_succ]
    _ ≤ ((boxes evenSet n).card : ℝ)*2 := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast even_lower n) (by norm_num)

theorem even_dimension : dimH evenSet = exponent (Real.sqrt 2) :=
  exact_dimension even_growth even_thick sqrt_gt_one isClosed_closure.isCompact

end TritCantor
