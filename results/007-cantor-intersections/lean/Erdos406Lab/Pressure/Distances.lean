import Erdos406Lab.Pressure.Roots

/-! Distinct positive forbidden distances. The bound is uniform over their positions. -/

namespace Erdos406Lab.Pressure

open Finset

/-- Include both signs of every distance. -/
noncomputable def signedDistances (D : Finset ℤ) : Finset ℤ := D ∪ D.image Neg.neg

theorem signed_card {D : Finset ℤ} (hd : ∀ a ∈ D, 0 < a) :
    (signedDistances D).card = 2 * D.card := by
  have h : Disjoint D (D.image Neg.neg) := by
    apply disjoint_left.mpr
    intro a ha hn
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hn
    have := hd b hb
    have := hd _ ha
    omega
  rw [signedDistances, card_union_of_disjoint h, card_image_of_injective _ neg_injective, two_mul]

theorem avoids_signed (D A : Finset ℤ) :
    avoids (signedDistances D) A A ↔ avoids D A A := by
  constructor
  · intro h a ha b hb hh
    exact h a ha b hb (mem_union_left _ hh)
  · intro h a ha b hb hh
    rcases mem_union.mp hh with h1 | h2
    · exact h a ha b hb h1
    · obtain ⟨t, ht, he⟩ := mem_image.mp h2
      apply h b hb a ha
      rwa [show b - a = t by omega]

theorem single_signed (D J : Finset ℤ) (z : ℝ) :
    single J (signedDistances D) z = single J D z := by
  classical
  simp only [single, avoids_signed]

/-- Weighted independent subsets of the first n integer sites. M bounds
the distances and can be taken equal to their maximum. -/
theorem single_bound {D : Finset ℤ} {M : ℕ} (hne : D.Nonempty)
    (hd : ∀ a ∈ D, 0 < a ∧ a ≤ M) {z t : ℝ} (h : DistanceRate D.card z t) (n : ℕ) :
    single (sites n) D z ≤ t ^ n * (1+z) ^ M := by
  have hc : (signedDistances D).card = (2 * D.card - 1) + 1 := by
    rw [signed_card (fun _ ha => (hd _ ha).1)]
    have := card_pos.mpr hne
    omega
  have hs (a : ℤ) (ha : a ∈ signedDistances D) : -(M : ℤ) ≤ a ∧ a ≤ M := by
    rcases mem_union.mp ha with hh | hh
    · have := hd _ hh
      omega
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp hh
      have := hd b hb
      omega
  have hz := h.1
  have hp := pairs_bound hc hs (square_rate h) n
  have hh := (Cover.double_cover_directed (sites n) (signedDistances D) z hz.le).trans hp
  rw [single_signed, min_self, ← pow_mul, Nat.mul_comm 2, pow_mul, ← Nat.mul_two,
    pow_mul, ← mul_pow] at hh
  have hnn := mul_nonneg (pow_nonneg h.2.1.le n) (pow_nonneg (add_pos zero_lt_one hz).le M)
  exact le_trans (le_abs_self _) (by rw [← abs_of_nonneg hnn]; exact sq_le_sq.mp hh)

open Classical in
/-- Unweighted count. Each positive difference is tested once in each subset. -/
theorem distance_bound {D : Finset ℤ} {M : ℕ} (hne : D.Nonempty)
    (hd : ∀ a ∈ D, 0 < a ∧ a ≤ M) {t : ℝ} (h : DistanceRate D.card 1 t) (n : ℕ) :
    (((sites n).powerset.filter (fun A => avoids D A A)).card : ℝ) ≤ t ^ n * 2 ^ M := by
  have hh := single_bound hne hd h n
  simpa only [single, one_pow, sum_boole, one_add_one_eq_two] using hh

end Erdos406Lab.Pressure
