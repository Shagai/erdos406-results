import BinomialDescent.Descent
import BinomialDescent.Table

/-!
An interior ternary unit in any of the first fourteen binary strata forces
an earlier clean power. No existence of such an index is assumed or proved.
-/
namespace BinomialDescent

theorem earlier_clean {n j : ℕ} (hn : 8 ≤ n) (hc : Clean (2^n))
    (hj : 0 < j) (hjt : j < 2^n) (hu : ¬3 ∣ (2^n).choose j)
    (hv : ((2^n).choose j).factorization 2 ≤ 14) :
    Clean (2^(n-2)) ∨ Clean (2^(n-8)) := by
  have grid := (grid_iff n j 14 hj hjt.le).mpr hv
  exact smaller_power hn (descent_grid covered14 hj hjt hc hu grid)

/-- At a least new exponent, every entry in the first fourteen binary strata
vanishes in characteristic three. The two endpoint entries are excluded. -/
theorem first_hit_vanishes {n : ℕ} (hn : 8 < n) (hc : Clean (2^n))
    (hfirst : ∀ k : ℕ, 8 < k → k < n → ¬Clean (2^k))
    {j : ℕ} (hj : 0 < j) (hjt : j < 2^n)
    (hv : ((2^n).choose j).factorization 2 ≤ 14) :
    3 ∣ (2^n).choose j := by
  have hn' := above_sixteen hn hc
  by_contra hu
  rcases earlier_clean hn.le hc hj hjt hu hv with h | h
  · exact hfirst (n-2) (by omega) (by omega) h
  · exact hfirst (n-8) (by omega) (by omega) h

/-- Equivalent ordinary divisibility formulation, with the index on a dyadic grid. -/
theorem first_hit_grid {n : ℕ} (hn : 8 < n) (hc : Clean (2^n))
    (hfirst : ∀ k : ℕ, 8 < k → k < n → ¬Clean (2^k))
    {j : ℕ} (hj : 0 < j) (hjt : j < 2^n)
    (hg : 2^(n-14) ∣ j) :
    3 ∣ (2^n).choose j := by
  have hn' := above_sixteen hn hc
  apply first_hit_vanishes hn hc hfirst hj hjt
  rw [← grid_iff n j 14 hj hjt.le]
  have hd := Nat.mul_dvd_mul_left (2^14) hg
  rwa [mul_comm (2^14) (2^(n-14)), Nat.pow_sub_mul_pow _ (by omega : 14 ≤ n)] at hd

end BinomialDescent
