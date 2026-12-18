import Erdos406Lab.Pressure.Progression
import Erdos406Lab.Pressure.Distances
import Erdos406Lab.Pressure.Bipartite

/-! The odd distances, with any common dilation, attain the upper exponential rate. -/

namespace Erdos406Lab.Pressure

open Finset

noncomputable def odds (d q : ℕ) : Finset ℤ :=
  (range d).image (fun j : ℕ => (2 * (j : ℤ) + 1) * (q : ℤ))

noncomputable def balanced (d q j : ℕ) : ℤ := (2 * (j : ℤ) + 1 - 2 * (d : ℤ)) * (q : ℤ)

theorem signed_odds (d q : ℕ) : offsets (balanced d q) (2*d) = signedDistances (odds d q) := by
  ext a
  rw [mem_offsets, signedDistances, mem_union]
  constructor
  · rintro ⟨j, hj, rfl⟩
    by_cases hjd : j < d
    · right
      refine mem_image.mpr ⟨_, mem_image.mpr ⟨d-1-j, mem_range.mpr (by omega), rfl⟩, ?_⟩
      unfold balanced
      rw [← neg_mul, show -(2 * ((d-1-j : ℕ) : ℤ) + 1) = 2*(j : ℤ) + 1 - 2*d by omega]
    · left
      refine mem_image.mpr ⟨j-d, mem_range.mpr (by omega), ?_⟩
      unfold balanced
      rw [show 2 * ((j-d : ℕ) : ℤ) + 1 = 2*(j : ℤ) + 1 - 2*d by omega]
  · rintro (h | h)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have := mem_range.mp hj
      refine ⟨d+j, by omega, ?_⟩
      unfold balanced
      rw [show 2 * ((d+j : ℕ) : ℤ) + 1 - 2*d = 2*(j : ℤ) + 1 by omega]
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      have := mem_range.mp hj
      refine ⟨d-1-j, by omega, ?_⟩
      unfold balanced
      rw [← neg_mul, show 2 * ((d-1-j : ℕ) : ℤ) + 1 - 2*d = -(2*(j : ℤ) + 1) by omega]

variable {d q : ℕ}

theorem balanced_sorted (hd : 0 < d) (hq : 0 < q) :
    Sorted (balanced d q) (2*d-1) ((2*d-1)*q) ((2*d-1)*q) := by
  have hq' : 0 < (q : ℤ) := by omega
  constructor
  · intro i j hij _
    exact mul_lt_mul_of_pos_right (by omega : 2*(i : ℤ)+1-2*d < 2*(j : ℤ)+1-2*d) hq'
  · intro j hj
    unfold balanced
    rw [Nat.cast_mul, ← neg_mul]
    exact ⟨mul_le_mul_of_nonneg_right (by omega) hq'.le,
      mul_le_mul_of_nonneg_right (by omega) hq'.le⟩

theorem balanced_prog (d q : ℕ) : Progression (balanced d q) (2*d-1) := by
  refine ⟨(1-2*(d : ℤ)) * q, 2*(q : ℤ), ?_⟩
  intro j _
  unfold balanced
  ring

theorem odds_colored (d : ℕ) (hq : 0 < q) : TwoColors (signedDistances (odds d q)) := by
  refine ⟨fun a => decide ((a / (q : ℤ)) % 2 = 0), ?_⟩
  intro a b h
  rw [← signed_odds, mem_offsets] at h
  obtain ⟨j,_,he⟩ := h
  unfold balanced at he
  have heq : a / (q : ℤ) = b / q + (2*(j : ℤ)+1-2*d) := by
    rw [← Int.add_mul_ediv_right b _ (by omega : (q : ℤ) ≠ 0)]
    congr 1
    omega
  by_cases hb : b / (q : ℤ) % 2 = 0
  · have ha : a / (q : ℤ) % 2 ≠ 0 := by omega
    simp [ha, hb]
  · have ha : a / (q : ℤ) % 2 = 0 := by omega
    simp [ha, hb]

theorem signed_neg (D : Finset ℤ) (s : ℤ) (hs : s ∈ signedDistances D) :
    -s ∈ signedDistances D := by
  rcases mem_union.mp hs with h | h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_union_left _ (by rwa [neg_neg])

theorem odds_card (d : ℕ) (hq : 0 < q) : (odds d q).card = d := by
  have hi : Function.Injective (fun j : ℕ => (2 * (j : ℤ) + 1) * (q : ℤ)) := by
    intro i j he
    have hh := mul_right_cancel₀ (by omega : (q : ℤ) ≠ 0) he
    omega
  rw [odds, card_image_of_injective _ hi, card_range]

theorem odds_valid (d : ℕ) (hq : 0 < q) (a : ℤ) (ha : a ∈ odds d q) :
    0 < a ∧ a ≤ (((2*d-1)*q : ℕ) : ℤ) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have := mem_range.mp hi
  rw [Nat.cast_mul]
  exact ⟨mul_pos (by omega) (by omega), mul_le_mul_of_nonneg_right (by omega) (by omega)⟩

/-- The upper and lower estimates differ only by endpoint factors independent
of n. In particular no smaller exponential base can work uniformly in n. -/
theorem sharp_odds (hd : 0 < d) (hq : 0 < q) {z t : ℝ} (h : DistanceRate d z t) (n : ℕ) :
    t ^ n ≤ single (sites n) (odds d q) z * (1+z) ^ ((2*d-1)*q) ∧
    single (sites n) (odds d q) z ≤ t ^ n * (1+z) ^ ((2*d-1)*q) := by
  classical
  constructor
  · have hh := progression_lower (balanced_sorted hd hq) (balanced_prog d q) (square_rate h) n
    rw [show 2*d-1+1 = 2*d by omega, signed_odds, bipartite_cover (odds_colored d hq)
      (signed_neg _), single_signed, ← pow_mul, Nat.mul_comm 2 n, pow_mul, pow_add, ← pow_two,
      ← mul_pow] at hh
    have hn : 0 ≤ single (sites n) (odds d q) z := by
      unfold single
      exact sum_nonneg fun A _ => ite_nonneg (pow_nonneg h.1.le _) le_rfl
    have hp := mul_nonneg hn (pow_nonneg (add_pos zero_lt_one h.1).le ((2*d-1)*q))
    exact le_trans (le_abs_self _) (by rw [← abs_of_nonneg hp]; exact sq_le_sq.mp hh)
  · exact single_bound (card_pos.mp (by rw [odds_card d hq]; exact hd)) (odds_valid d hq)
      (by rw [odds_card d hq]; exact h) n

end Erdos406Lab.Pressure
