import Erdos406Lab.Pressure.Cover
import Erdos406Lab.Pressure.Word

/-! Sharp finite upper bound for weighted pairs avoiding arbitrary integer offsets. -/

namespace Erdos406Lab.Pressure

open Finset

theorem available (J S A B : Finset ℤ) :
    B ⊆ J ∧ avoids S A B ↔ B ⊆ J \ blocked A S := by
  constructor
  · rintro ⟨hb, h⟩ b hbt
    refine mem_sdiff.mpr ⟨hb hbt, ?_⟩
    intro hx
    obtain ⟨a, ha, t, ht, he⟩ := mem_blocked.mp hx
    apply h a ha b hbt
    rwa [show a - b = t by omega]
  · intro h
    refine ⟨fun b hb => (mem_sdiff.mp (h hb)).1, ?_⟩
    intro a ha b hb hab
    exact (mem_sdiff.mp (h hb)).2 (mem_blocked.mpr ⟨a, ha, a-b, hab, by omega⟩)

theorem pairs_sum (J S : Finset ℤ) (x y : ℝ) :
    pairs J S x y =
    ∑ A ∈ J.powerset, x ^ A.card * (1+y) ^ (J \ blocked A S).card := by
  classical
  unfold pairs
  refine sum_congr rfl ?_
  intro A _
  have he : J.powerset.filter (avoids S A) = (J \ blocked A S).powerset := by
    ext B
    rw [mem_filter, mem_powerset, mem_powerset, available]
  have hp (T : Finset ℤ) : (1+y) ^ T.card = ∑ B ∈ T.powerset, y ^ B.card := by
    simpa only [prod_const, one_pow, mul_one, add_comm y] using
      prod_add (fun _ : ℤ => y) (fun _ => (1 : ℝ)) T
  rw [← sum_filter, he, hp, mul_sum]

variable {S : Finset ℤ} {k L U : ℕ} {x y R : ℝ}

theorem pairs_right (hc : S.card = k+1)
    (hs : ∀ t ∈ S, -(L : ℤ) ≤ t ∧ t ≤ U)
    (h : Rate k x y R) (n : ℕ) :
    pairs (sites n) S x y ≤ R ^ n * (1+y) ^ (L+U) := by
  obtain ⟨s, hsort, he⟩ := sort_offsets hc hs
  refine le_trans ?_ (sum_weights hsort h n (L+U))
  rw [pairs_sum]
  refine sum_le_sum ?_
  intro A hA
  have ha := mem_powerset.mp hA
  rw [word_product hsort h ha, he]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg h.x_pos.le _)
  exact pow_le_pow_right (le_add_of_nonneg_right h.y_pos.le) (available_le hs ha)

theorem pairs_swap (J S : Finset ℤ) (x y : ℝ) :
    pairs J S x y = pairs J (S.image Neg.neg) y x := by
  classical
  have he (A B : Finset ℤ) : avoids S A B ↔ avoids (S.image Neg.neg) B A := by
    constructor
    · intro h b hb a ha hx
      obtain ⟨t, ht, he⟩ := mem_image.mp hx
      apply h a ha b hb
      rwa [show a - b = t by omega]
    · intro h a ha b hb hx
      exact h b hb a ha (mem_image.mpr ⟨a-b, hx, by omega⟩)
  unfold pairs
  rw [sum_comm]
  refine sum_congr rfl (fun B _ => sum_congr rfl (fun A _ => ?_))
  simp only [he, mul_comm (x ^ _)]

theorem Rate.swap (h : Rate k x y R) : Rate k y x R := by
  have hxy := mul_pos h.x_pos h.y_pos
  have hp := pow_pos h.pos k
  have hx : 0 < R - 1 - x := by linarith only [h.large]
  refine ⟨h.y_pos, h.x_pos, ?_, ?_⟩
  · by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hx.le (show R - 1 - y ≤ 0 by linarith)) hp.le
    linarith only [h.eq, hh, hxy]
  · rw [mul_comm (R - 1 - y), h.eq, mul_comm]

/-- Finite comparison with the progression rate. Zero must be inside the
padding interval, even if all forbidden offsets have the same sign. -/
theorem pairs_bound (hc : S.card = k+1)
    (hs : ∀ t ∈ S, -(L : ℤ) ≤ t ∧ t ≤ U)
    (h : Rate k x y R) (n : ℕ) :
    pairs (sites n) S x y ≤ R ^ n * (1 + min x y) ^ (L+U) := by
  rcases le_total y x with hy | hx
  · rw [min_eq_right hy]
    exact pairs_right hc hs h n
  · rw [min_eq_left hx, pairs_swap, Nat.add_comm L U]
    apply pairs_right _ _ h.swap
    · rwa [card_image_of_injective _ neg_injective]
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
      have := hs u hu
      omega

end Erdos406Lab.Pressure
