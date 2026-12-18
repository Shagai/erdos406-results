import Cantor.ExtraCost

/-! Zero-padding preserves each one-point count and makes two-point
products depend only on the absolute separation of the lags. -/
noncomputable section
namespace TritCantor.Extra
open Finset Erdos406Lab.Pressure

variable {A : Finset ℤ} {n M : ℕ} {d e : ℤ}

noncomputable def corr (z : ℝ) (A : Finset ℤ) (d : ℤ) :=
  ∏ j ∈ A, bit z (hit A j d)

theorem shift (hA : A ⊆ sites n) (hd : 0 ≤ d) (hm : d ≤ M)
    (g : ℤ → ℝ) (hg : ∀ i, i-d ∉ A → g i = 1) :
    (∏ i ∈ sites (n+M), g i) = ∏ j ∈ A, g (j+d) := by
  have sub : (A.image (· + d)) ⊆ sites (n+M) := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have := mem_sites.mp (hA ha)
    exact mem_sites.mpr (by omega)
  rw [← prod_subset sub,prod_image]
  · intro x _ y _ h
    exact add_right_cancel h
  · intro i _ hi
    exact hg i (fun hh => hi (mem_image.mpr ⟨i-d,hh,sub_add_cancel _ _⟩))

theorem single_prod (hA : A ⊆ sites n) (hd : 0 ≤ d) (hm : d ≤ M) (z : ℝ) :
    (∏ i ∈ sites (n+M), bit z (hit A i d)) = z ^ A.card := by
  rw [shift hA hd hm _ (by intro i hi; simp [bit,hit,hi])]
  calc
    _ = ∏ _j ∈ A, z := by
      apply prod_congr rfl
      intro j hj
      simp [hit,bit,hj]
    _ = _ := prod_const _

theorem pair_le (hA : A ⊆ sites n) (hd : 0 ≤ d) (hm : d ≤ M) (he : d ≤ e) (z : ℝ) :
    (∏ i ∈ sites (n+M), bit z (hit A i d && hit A i e)) = corr z A |d-e| := by
  rw [shift hA hd hm _ (by intro i hi; simp [bit,hit,hi]), abs_of_nonpos (by omega : d-e ≤ 0)]
  apply prod_congr rfl
  intro j hj
  simp [hit,hj,show j+d-e=j - -(d-e) by omega]

theorem pair_prod (hA : A ⊆ sites n) (hd : 0 ≤ d) (hm : d ≤ M)
    (he : 0 ≤ e) (hn : e ≤ M) (z : ℝ) :
    (∏ i ∈ sites (n+M), bit z (hit A i d && hit A i e)) = corr z A |d-e| := by
  rcases le_total d e with h|h
  · exact pair_le hA hd hm h z
  rw [abs_sub_comm,← pair_le hA he hn h]
  exact prod_congr rfl fun i _ => by rw [Bool.and_comm]

theorem corr_ne {z : ℝ} (hz : 0 < z) (A d) : corr z A d ≠ 0 :=
  ne_of_gt (prod_pos (fun _ _ => bpos hz _))

theorem corr_one (A d) : corr 1 A d = 1 := by simp [corr,bit]

end TritCantor.Extra
