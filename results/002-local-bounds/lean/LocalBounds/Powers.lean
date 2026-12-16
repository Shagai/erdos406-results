import LocalBounds.Basics

/-! Elementary lifting and recurrence, avoiding a discrete-log oracle. -/
namespace LocalBounds

/-- A principal unit whose first nonconstant digit is 1. -/
theorem period_expansion (k : Nat) :
    ∃ v, v % 3 = 1 ∧ 4^(3^k) = 1 + 3^(k+1)*v := by
  induction k with
  | zero => exact ⟨1, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨v,hv,eq⟩ := ih
    refine ⟨v+3*(3^k*v*v + 3^k*3^k*v*v*v), ?_, ?_⟩
    · rw [Nat.add_mul_mod_self_left, hv]
    · rw [Nat.pow_succ 3 k, Nat.pow_mul, eq, Nat.pow_succ 3 (k+1), Nat.pow_succ 3 k]
      grind

theorem period_congr (k : Nat) : Cong (3^(k+1)) (4^(3^k)) 1 := by
  obtain ⟨v,_,eq⟩ := period_expansion k
  exact eq ▸ (show Cong (3^(k+1)) (1 + 3^(k+1)*v) 1 from Nat.add_mul_mod_self_left ..)

theorem scale_congr {a b n : Nat} (m : Nat) (h : Cong n a b) :
    Cong (m*n) (m*a) (m*b) := by
  unfold Cong
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h]

theorem shift_digit (s k i : Nat) :
    Cong (3^(k+1)*3) (4^(s+3^k*i)) (4^s + 3^(k+1)*i) := by
  induction i with
  | zero => simp [Cong]
  | succ i ih =>
    obtain ⟨v,hv,eq⟩ := period_expansion k
    rw [Nat.mul_succ (3^k), ← Nat.add_assoc, Nat.pow_add _ (s+_), eq]
    let y := 4^(s+3^k*i)
    have h : Cong 3 (y*v) 1 := by
      unfold Cong y
      rw [Nat.mul_mod, pow4_unit, hv]
    have h₁ : y * (1 + 3^(k+1)*v) = y + 3^(k+1)*(y*v) := by grind
    rw [h₁, Nat.mul_succ (3^(k+1)) i, ← Nat.add_assoc]
    simpa only [Nat.mul_one] using Cong.add ih (scale_congr (3^(k+1)) h)

theorem choose_digit {x y m : Nat} (hm : 0 < m) (he : Cong m x y) :
    ∃ i, i < 3 ∧ Cong (m*3) x (y+m*i) := by
  let i := (x/m + 2*(y/m)) % 3
  refine ⟨i, Nat.mod_lt _ (by decide), ?_⟩
  have hi : x/m % 3 = (y/m + i) % 3 := by unfold i; omega
  unfold Cong
  rw [Nat.mod_mul (x:=x), Nat.mod_mul (x:=y+m*i), Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ hm, hi, he]

/-- Every unit congruent to 1 mod 3 occurs, in the indicated first period. -/
theorem power_rep (k x : Nat) (hx : x % 3 = 1) :
    ∃ s < 3^k, Cong (3^(k+1)) x (4^s) := by
  induction k with
  | zero => exact ⟨0, by decide, hx⟩
  | succ k ih =>
    obtain ⟨s,hs,he⟩ := ih
    obtain ⟨i,hi,d⟩ := choose_digit (Nat.pow_pos (by decide)) he
    refine ⟨s+3^k*i, ?_, ?_⟩
    · rw [Nat.pow_succ]
      have le := Nat.mul_le_mul_left (3^k) (show i ≤ 2 by omega)
      omega
    · rw [Nat.pow_succ 3 (k+1)]
      exact d.trans (shift_digit s k i).symm

/-- Divide the representative exponent into one complete period and a quotient.
Only existence is needed for the upper bound. -/
theorem label_exists (k x : Nat) (hx : x % 3 = 1) :
    ∃ p < 3^k, ∃ z, Cong (3^57) x ((1+3^(k+1)*z)*4^p) := by
  obtain ⟨s,_,hs⟩ := power_rep 56 x hx
  let y := (4^(3^k))^(s/3^k)
  have ym : y % 3^(k+1) = 1 := by
    have h := Cong.pow (period_congr k) (s/3^k)
    have hm := Nat.pow_lt_pow_right (by decide : 1 < 3) (Nat.zero_lt_succ k)
    simp only [Nat.pow_zero] at hm
    rw [h, Nat.one_pow, Nat.mod_eq_of_lt hm]
  refine ⟨s % 3^k, Nat.mod_lt _ (Nat.pow_pos (by decide)), y / 3^(k+1), ?_⟩
  have e : 1 + 3^(k+1)*(y/3^(k+1)) = y := by
    simpa only [ym] using Nat.mod_add_div y (3^(k+1))
  rw [e]
  unfold y
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_comm, Nat.mod_add_div]
  exact hs

/-- Periodic shifts of ordinary powers. The extra factor 3 lets this work
uniformly even at width zero. -/
theorem recurring (l j n : Nat) :
    Cong (3^l) (2^(2*(3^l*j)+n)) (2^n) := by
  rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
  have h := Cong.pow (Cong.down (period_congr l) (Nat.pow_dvd_pow 3 (Nat.le_succ _))) j
  have t := Cong.mul h (show Cong (3^l) (2^n) (2^n) from rfl)
  simpa only [Nat.one_pow, Nat.one_mul] using t

end LocalBounds
