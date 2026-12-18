import Erdos406Lab.Pressure.Pairs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Instances.Real

/-! Existence and uniqueness of both positive rates. -/

namespace Erdos406Lab.Pressure

variable {k d : ℕ} {x y z R T : ℝ}

theorem Rate.le (h : Rate k x y R) (g : Rate k x y T) : R ≤ T := by
  by_contra! ht
  have hx : 0 < T - 1 - x := by linarith only [g.large]
  have hy : 0 < T - 1 - y := by linarith only [g.swap.large]
  have ht' : (T - 1 - x) * (T - 1 - y) < (R - 1 - x) * (R - 1 - y) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith only [ht] : T - 1 - x < R - 1 - x) hy)
      (mul_le_mul_of_nonneg_left (by linarith only [ht]) (by linarith only [hx, ht]))
  have ha := mul_lt_mul_of_pos_right ht' (pow_pos g.pos k)
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left g.pos.le ht.le k)
    (le_trans (mul_pos hx hy).le ht'.le)
  exact (ne_of_lt (lt_of_lt_of_le ha hb)) (g.eq.trans h.eq.symm)

theorem unique_rate (k : ℕ) (hx : 0 < x) (hy : 0 < y) : ∃! R, Rate k x y R := by
  let f (u : ℝ) := (u - 1 - x) * (u - 1 - y) * u ^ k
  have hf : Continuous f :=
    (((continuous_id.sub continuous_const).sub continuous_const).mul
      ((continuous_id.sub continuous_const).sub continuous_const)).mul (continuous_id.pow k)
  have he : f (1 + max x y) = 0 := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]
      dsimp only [f]
      ring
    · rw [max_eq_left h]
      dsimp only [f]
      ring
  have hu : x * y ≤ f (1+x+y) := by
    have hpow : 1 ≤ (1+x+y) ^ k := by
      simpa using (pow_le_pow_right (show 1 ≤ 1+x+y by linarith) (Nat.zero_le k))
    dsimp only [f]
    rw [show 1+x+y-1-x = y by ring, show 1+x+y-1-y = x by ring, mul_comm y x]
    exact le_mul_of_one_le_right (mul_pos hx hy).le hpow
  have hab : 1 + max x y ≤ 1+x+y :=
    add_le_add_left (max_le (by linarith : x ≤ x+y) (by linarith)) 1 |>.trans (by linarith)
  have hxy := mul_pos hx hy
  obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc hab hf.continuousOn
    (show x * y ∈ Set.Icc (f (1 + max x y)) (f (1+x+y)) from ⟨by rw [he]; exact hxy.le, hu⟩)
  have hlarge : 1 + max x y < r := by
    apply lt_of_le_of_ne hr.1
    intro hh
    rw [← hh, he] at hr'
    exact hxy.ne hr'
  have h : Rate k x y r := ⟨hx, hy, lt_of_le_of_lt (add_le_add_left (le_max_left _ _) _) hlarge, hr'⟩
  exact ⟨r, h, fun _ a => le_antisymm (a.le h) (h.le a)⟩

/-- Positive single-set rate. The equation is written with natural exponents. -/
def DistanceRate (d : ℕ) (z t : ℝ) : Prop :=
  0 < z ∧ 0 < t ∧ 1 + z < t ^ 2 ∧ (t ^ 2 - 1 - z) * t ^ (2*d-1) = z

theorem square_rate {t : ℝ} (h : DistanceRate d z t) :
    Rate (2*d-1) z z (t^2) := by
  obtain ⟨hz, _, hl, he⟩ := h
  refine ⟨hz, hz, hl, ?_⟩
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← sq, ← mul_pow, he, sq]

theorem unique_distance_rate (d : ℕ) (hz : 0 < z) : ∃! t, DistanceRate d z t := by
  obtain ⟨r, h, hu⟩ := unique_rate (2*d-1) hz hz
  let t := Real.sqrt r
  have ht : 0 < t := Real.sqrt_pos_of_pos h.pos
  have hs : t ^ 2 = r := Real.sq_sqrt h.pos.le
  have he : ((r - 1 - z) * t ^ (2*d-1)) ^ 2 = z ^ 2 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hs, sq, sq z]
    exact h.eq
  have hp := mul_pos (show 0 < r - 1 - z by linarith only [h.large]) (pow_pos ht (2*d-1))
  have hab := (sq_le_sq.mp he.le).antisymm (sq_le_sq.mp he.ge)
  rw [abs_of_pos hp, abs_of_pos hz] at hab
  refine ⟨t, ⟨hz, ht, by rw [hs]; exact h.large, by rw [hs]; exact hab⟩, ?_⟩
  intro t' h'
  have he' := (hu _ (square_rate h')).trans hs.symm
  have hh := (sq_le_sq.mp he'.le).antisymm (sq_le_sq.mp he'.ge)
  rwa [abs_of_pos h'.2.1, abs_of_pos ht] at hh

end Erdos406Lab.Pressure
