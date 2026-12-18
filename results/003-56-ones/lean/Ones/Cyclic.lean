import Ones.Digits

/-! The analytic part of the proof. Normalizing digits in a periodic
system of prices cannot increase their total cost. This works for all
positive tails, including multiples of the modulus. -/
namespace Ones
set_option autoImplicit false
noncomputable section

def rep (K V : Nat) := 1 + (V - 1) % (3^K - 1)
def price (p : Nat → Nat) (N x : Nat) :=
  total (fun i => digit x i * p i) N
def cost (p : Nat → Nat) (N x : Nat) := price p N x + x / 3^N * p N
def Admissible (p : Nat → Nat) := ∀ i, p (i+1) ≤ 3 * p i

theorem cost_step {p : Nat → Nat} (hp : Admissible p) (N x : Nat) :
    cost p (N+1) x + x / 3^(N+1) * (3 * p N - p (N+1)) = cost p N x := by
  unfold cost price digit
  rw [total_succ, Nat.add_assoc _ _ (_ * (_ - _)), ← Nat.mul_add, Nat.add_sub_of_le (hp N),
    Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.mul_assoc, Nat.mul_comm (_ / 3) 3,
    Nat.add_comm (_ * p N) (total _ _), Nat.add_assoc, ← Nat.add_mul, Nat.mod_add_div]

theorem cost_more {p : Nat → Nat} (hp : Admissible p) (x : Nat)
    {m n : Nat} (h : m ≤ n) : cost p n x ≤ cost p m x := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction v with
  | zero => exact Nat.le_refl _
  | succ v ih =>
    rw [← Nat.add_assoc m v 1]
    have := cost_step hp (m+v) x
    omega

theorem quotient_add (x y d : Nat) (hd : 0 < d) :
    x / d + y / d ≤ (x+y) / d := by
  rw [Nat.le_div_iff_mul_le hd, Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

theorem cost_add {p : Nat → Nat} (hp : Admissible p) (N x y : Nat) :
    cost p N (x+y) ≤ cost p N x + cost p N y := by
  induction N with
  | zero => simp [cost,price,total_zero,Nat.add_mul]
  | succ n ih =>
    let d := 3^(n+1)
    let slack := 3 * p n - p (n+1)
    have hq : x / d * slack + y / d * slack ≤ (x+y) / d * slack := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (quotient_add _ _ _ (Nat.pow_pos (by decide)))
    have e := cost_step hp n (x+y)
    have f := cost_step hp n x
    have g := cost_step hp n y
    dsimp only [d, slack] at hq
    omega

theorem cost_split {K : Nat} {p : Nat → Nat} (per : ∀ i, p (K+i) = p i)
    (N R q : Nat) (hR : R < 3^K) :
    cost p (K+N) (R + 3^K*q) = price p K R + cost p N q := by
  have hq (i : Nat) : (R + 3^K*q) / 3^(K+i) = q / 3^i := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _
      (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hR, Nat.zero_add]
  unfold cost price
  rw [total_split, Nat.add_assoc, hq, per]
  congr 1
  · apply total_congr
    intro i hi
    rw [← low_digit _ i K hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hR]
  · congr 1
    apply total_congr
    intro i _
    rw [digit, hq, per, digit]

theorem rep_lt {K : Nat} (V : Nat) (hK : 0 < K) : rep K V < 3^K := by
  have h : 1 < 3^K := Nat.one_lt_pow (by omega) (by decide)
  have := Nat.mod_lt (V-1) (Nat.sub_pos_of_lt h)
  unfold rep
  omega

theorem rep_quotient (K : Nat) {V : Nat} (hV : 0 < V) :
    V + (V-1)/(3^K-1) = rep K V + 3^K*((V-1)/(3^K-1)) := by
  have := Nat.mod_add_div (V-1) (3^K-1)
  have hp : 0 < 3^K := Nat.pow_pos (by decide)
  have he (q : Nat) : 3^K*q = (3^K-1)*q+q := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
  unfold rep
  rw [he]
  omega

/-- A positive tail can be replaced by its positive cyclic representative.
The quotient correction is charged at the same prices on both sides. -/
theorem cyclic_price {K N V : Nat} {p : Nat → Nat} (hK : 0 < K)
    (hV : 0 < V) (bd : V < 3^N) (per : ∀ i, p (K+i) = p i)
    (hp : Admissible p) : price p K (rep K V) ≤ price p N V := by
  let q := (V-1)/(3^K-1)
  have add : V+q = rep K V + 3^K*q := rep_quotient K hV
  have full : cost p N V = price p N V := by
    rw [cost, Nat.div_eq_of_lt bd, Nat.zero_mul, Nat.add_zero]
  apply Nat.le_of_add_le_add_right (b := cost p N q)
  rw [← cost_split per N _ q (rep_lt V hK), ← add, ← full]
  exact Nat.le_trans (cost_add hp _ _ _) (Nat.add_le_add
    (cost_more hp V (Nat.le_add_left N K)) (cost_more hp q (Nat.le_add_left N K)))

theorem cyclic_sum {K N V : Nat} (hK : 0 < K) (hV : 0 < V) (bd : V < 3^N) :
    s3 (rep K V) K ≤ s3 V N := by
  have := cyclic_price (p := fun _ => 1) hK hV bd (fun _ => rfl) (fun _ => by change 1 ≤ 3*1; decide)
  simpa only [price, Nat.mul_one, s3] using this

end
end Ones
