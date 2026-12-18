import Ones.Arithmetic
import Ones.Prices

/-! From a hypothetical small digit sum to every exclusion inequality
used by the finite search. A counterexample has one residual tail at
each prefix length. Every comparison at that length uses this tail. -/
namespace Ones
set_option autoImplicit false
noncomputable section

structure Counter (n : Nat) : Prop where
  large : 31 ≤ n
  low : Clean (2^n) 19
  scarce : s3 (2^n) (n+1) ≤ 54

theorem fits (n : Nat) : 2^n < 3^(n+1) :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by decide) n)
    (Nat.pow_lt_pow_right (by decide) (by omega))

structure Budget (n b h : Nat) : Prop where
  small : b < low19
  pos : 0 < 2^n-b
  fitsTail : 2^n-b < 3^(n+1)
  cap : h + s3 (2^n-b) (n+1) ≤ 54

theorem Counter.atLeast {n : Nat} (c : Counter n) : 8 ≤ n :=
  Nat.le_trans (by decide) c.large

theorem Counter.prefix {n : Nat} (c : Counter n) (u k : Nat) (hu : u ≤ 19) (hk : u ≤ k) :
    Budget n (2^n % 3^u) (s3 (2^n % 3^u) k) := by
  have h : 2^n % 3^u < 3^u := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have sml : 2^n % 3^u < low19 := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right
    (n := 3) (by decide) hu)
  have l : low19 < 2^n := Nat.lt_of_lt_of_le (show low19 < 2^31 by decide)
    (Nat.pow_le_pow_right (by decide) c.large)
  refine ⟨sml, Nat.sub_pos_of_lt (Nat.lt_trans sml l),
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (fits n), ?_⟩
  have hn := c.large
  rw [s3_width (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hk))
    (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (fits n)), s3_remove]
  exact c.scarce

theorem Counter.short {n : Nat} (c : Counter n) :
    Budget n (2^n%low13) (w18 (2^n%low13)) := by
  rw [w18_eq]
  exact c.prefix 13 18 (by decide) (by decide)

theorem Counter.long {n : Nat} (c : Counter n) :
    Budget n (2^n%low19) (w24 (2^n%low19)) := by
  rw [w24_eq]
  exact c.prefix 19 24 (by decide) (by decide)

theorem trim_eq {x b m K : Nat} (hx : 0 < x-b) (hb : b < m) (hm : m = 3^K-1) :
    trim m (adjust m b) (x%m) = rep K (x-b) := by
  change (x%m + (m-1-b))%m + 1 = _
  rw [Nat.mod_add_mod, show x+(m-1-b) = x-b-1+m by omega, Nat.add_mod_right, Nat.add_comm,hm]
  rfl

namespace Budget
variable {n b h : Nat}

theorem r54 (c : Budget n b h) :
    trim m54 (adjust m54 b) (2^n%m54) = rep 54 (2^n-b) :=
  trim_eq c.pos (Nat.lt_trans c.small (by decide)) rfl
theorem r72 (c : Budget n b h) :
    trim m72 (adjust m72 b) (2^n%m72) = rep 72 (2^n-b) :=
  trim_eq c.pos (Nat.lt_trans c.small (by decide)) rfl
theorem r78 (c : Budget n b h) :
    trim m78 (adjust m78 b) (2^n%m78) = rep 78 (2^n-b) :=
  trim_eq c.pos (Nat.lt_trans c.small (by decide)) rfl
theorem r108 (c : Budget n b h) :
    trim m108 (adjust m108 b) (2^n%m108) = rep 108 (2^n-b) :=
  trim_eq c.pos (Nat.lt_trans c.small (by decide)) rfl

theorem single (c : Budget n b h) {k : Nat} (hk : 0 < k) :
    Nat.ble (Nat.sub 55 h) (s3 (rep k (2^n-b)) k) = false := by
  rw [← Bool.not_eq_true,Nat.ble_eq]
  change ¬55-h ≤ _
  have := cyclic_sum hk c.pos c.fitsTail
  have := c.cap
  omega

theorem within (c : Budget n b h) {g z : Nat}
    (hz : z ≤ s3 (2^n-b) (n+1)*g) : over h g z = false := by
  have cap := c.cap
  have hi := Nat.le_trans hz (Nat.mul_le_mul_right g
    (show s3 (2^n-b) (n+1) ≤ 54-h by omega))
  change Nat.ble ((54-h)*g+1) z = false
  rw [← Bool.not_eq_true,Nat.ble_eq]
  omega

theorem pair (c : Budget n b h) :
    over h 364 (pair6 (rep 72 (2^n-b)) (rep 78 (2^n-b))) = false :=
  c.within (bound6 c.pos c.fitsTail)

theorem together (c : Budget n b h) :
    joint h (rep 72 (2^n-b)) (rep 78 (2^n-b)) (rep 54 (2^n-b)) = false := by
  rw [joint, c.within (bound_triple c.pos c.fitsTail), c.within (bound18 c.pos c.fitsTail)]
  rfl

end Budget
end
end Ones
