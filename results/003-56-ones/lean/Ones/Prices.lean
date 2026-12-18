import Ones.Cyclic

/-! Phase prices, their block evaluation, and the joint tests. For each
phase we can take the largest of several lower bounds for the SAME tail. -/
namespace Ones
set_option autoImplicit false
noncomputable section

def rate (d j i : Nat) := 3^((i+j)%d)
def denom (d : Nat) := total (fun j => 3^j) d

theorem rate_ok (d j : Nat) : Admissible (rate d j) := by
  intro i
  unfold rate
  rw [Nat.mul_comm 3, ← Nat.pow_succ, show i+1+j = i+j+1 by omega, ← Nat.mod_add_mod]
  exact Nat.pow_le_pow_right (by decide) (Nat.mod_le _ _)

theorem rate_period (d k j i : Nat) : rate d j ((k+1)*d+i) = rate d j i := by
  unfold rate
  rw [Nat.add_assoc, Nat.add_comm ((k+1)*d), Nat.add_mul_mod_self_right]

theorem rate_total {d : Nat} (_hd : 0 < d) (i : Nat) :
    total (fun j => rate d j i) d = denom d := by
  induction i with
  | zero =>
    exact total_congr fun j hj => by
      rw [rate, Nat.zero_add, Nat.mod_eq_of_lt hj]
  | succ i ih =>
    have he : (fun j => rate d j (i+1)) = (fun j => rate d (1+j) i) := by
      funext j
      rw [rate,rate,Nat.add_assoc]
    have ht := total_split (fun j => rate d j i) 1 d
    have wrap : rate d d i = rate d 0 i := by
      rw [rate, rate, Nat.add_mod_right, Nat.add_zero]
    rw [Nat.add_comm 1 d, total_succ, wrap, ih, total_succ, total_zero] at ht
    rw [he]
    omega

theorem rate_price {d : Nat} (hd : 0 < d) (N x : Nat) :
    total (fun j => price (rate d j) N x) d = s3 x N * denom d := by
  unfold price s3
  rw [total_comm (fun j i => digit x i * rate d j i), ← total_mul_right]
  exact total_congr fun i _ => by rw [total_mul, rate_total hd]

/-- Reading an ordinary block gives its value. -/
theorem block_value (x n : Nat) :
    total (fun i => digit x i * 3^i) n = x % 3^n := by
  induction n with
  | zero => simp [total_zero, Nat.mod_one]
  | succ n ih =>
    rw [total_succ, ih, Nat.pow_succ, Nat.mod_mul, Nat.add_comm, Nat.mul_comm _ (3^n), digit]

theorem block_rate {d j : Nat} (hj : j < d) (x k l : Nat) (hl : l ≤ d) :
    total (fun i => digit x (d-j+k*d+i) * rate d j (d-j+k*d+i)) l =
      x / 3^(d-j+k*d) % 3^l := by
  rw [← block_value]
  apply total_congr
  intro i hi
  rw [digit_shift, rate, show d-j+k*d+i+j = i+d+k*d by omega,
    Nat.add_mul_mod_self_right, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hl)]

theorem group_value {d j : Nat} (hj : j < d) (x k : Nat) :
    price (rate d j) (d-j+k*d) x =
      x % 3^(d-j) * 3^j + groups x (d-j) d k := by
  induction k with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero, show groups x (d-j) d 0 = 0 from rfl,
      Nat.add_zero, ← block_value, ← total_mul_right]
    apply total_congr
    intro i hi
    rw [rate, Nat.mod_eq_of_lt (show i+j < d by omega), Nat.pow_add, Nat.mul_assoc]
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, price, total_split, block_rate hj x k d (Nat.le_refl _)]
    rw [price] at ih
    rw [ih, show groups x (d-j) d (k+1) =
      x/3^(d-j+k*d) % 3^d + groups x (d-j) d k from rfl]
    omega

theorem phase_eq {d j : Nat} (hj : j < d) (x k : Nat) :
    phase d k x j = price (rate d j) ((k+1)*d) x := by
  rw [show (k+1)*d = d-j+k*d+j by rw [Nat.succ_mul]; omega, price, total_split,
    block_rate hj x k j (by omega)]
  have e := group_value hj x k
  rw [price] at e
  rw [e, Nat.add_assoc]
  rfl

theorem phase_le {d j V N : Nat} (hj : j < d) (hV : 0 < V) (bd : V < 3^N)
    (k : Nat) : phase d k (rep ((k+1)*d) V) j ≤ price (rate d j) N V := by
  rw [phase_eq hj]
  have hk : 0 < (k+1)*d := Nat.mul_pos (by omega) (by omega)
  exact cyclic_price hk hV bd (rate_period _ _ _) (rate_ok _ _)

theorem high_le {x y z : Nat} (hx : x ≤ z) (hy : y ≤ z) : high x y ≤ z := by
  change x + (y-x) ≤ z
  omega

theorem joint_bound {d V N : Nat} {f : Nat → Nat} (hd : 0 < d)
    (ok : ∀ j, j < d → f j ≤ price (rate d j) N V) :
    total f d ≤ s3 V N * denom d :=
  Nat.le_trans (total_le ok) (Nat.le_of_eq (rate_price hd N V))

theorem bound6 {V N : Nat} (h : 0 < V) (bd : V < 3^N) :
    pair6 (rep 72 V) (rep 78 V) ≤ s3 V N * 364 := by
  change _ ≤ s3 V N * denom 6
  apply joint_bound (by decide)
  intro j hj
  exact high_le (phase_le hj h bd 11) (phase_le hj h bd 12)

theorem bound_triple {V N : Nat} (h : 0 < V) (bd : V < 3^N) :
    triple6 (rep 72 V) (rep 78 V) (rep 54 V) ≤ s3 V N * 364 := by
  change _ ≤ s3 V N * denom 6
  apply joint_bound (by decide)
  intro j hj
  exact high_le (high_le (phase_le hj h bd 11) (phase_le hj h bd 12)) (phase_le hj h bd 8)

theorem bound18 {V N : Nat} (h : 0 < V) (bd : V < 3^N) :
    pair18 (rep 72 V) (rep 54 V) ≤ s3 V N * 193710244 := by
  change _ ≤ s3 V N * denom 18
  apply joint_bound (by decide)
  intro j hj
  exact high_le (phase_le hj h bd 3) (phase_le hj h bd 2)

end
end Ones
