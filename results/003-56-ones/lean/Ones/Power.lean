import Ones.Front

/-! Repeated squaring and transient-safe representatives. We check
sufficient periods. Their minimality is immaterial. -/
namespace Ones
set_option autoImplicit false
noncomputable section

theorem binary_eq (m i n : Nat) (h : n < 2^i) : binary m i n = 2^n % m := by
  induction i generalizing n with
  | zero =>
    have hn : n = 0 := by rw [Nat.pow_zero] at h; omega
    subst n
    rfl
  | succ i ih =>
    rw [Nat.pow_succ] at h
    have hd : n/2 < 2^i := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    have he : 2^(n%2) = 1+n%2 := by
      rcases Nat.mod_two_eq_zero_or_one n with u|u <;> rw [u] <;> rfl
    have hp : 2^n = 2^(n/2) * 2^(n/2) * (1+n%2) := by
      rw [← he, ← Nat.pow_add, ← Nat.pow_add]
      congr 1
      omega
    change (binary m i (n/2) * binary m i (n/2) * (1+n%2)) % m = _
    rw [ih _ hd, hp, Nat.mul_assoc, Nat.mod_mul_mod, ← Nat.mul_mod_mod (2^(n/2))
      ((2^(n/2)%m) * (1 + n%2)), Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem bits (m n : Nat) (hn : n ≤ F+F) : p2 m n = 2^n % m :=
  binary_eq m 86 n (Nat.lt_of_le_of_lt hn (by decide))

theorem times (m i j : Nat) : (2^i % m * (2^j % m)) % m = 2^(i+j) % m := by
  rw [Nat.pow_add, Nat.mod_mul_mod, Nat.mul_mod_mod]

structure Period (m S : Nat) : Prop where
  pos : 0 < S
  le : S ≤ F
  dvd : S ∣ F
  base : p2 m (8+S) = p2 m 8

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem low_period : Period low13 H := by constructor <;> decide +kernel
theorem per72 : Period m72 A := by constructor <;> decide +kernel
theorem per78 : Period m78 B := by constructor <;> decide +kernel
theorem per54 : Period m54 C := by constructor <;> decide +kernel
theorem longer_period : Period low19 D := by constructor <;> decide +kernel
theorem per108 : Period m108 F := by constructor <;> decide +kernel

theorem Period.skip {m S n : Nat} (p : Period m S) (hn : 8 ≤ n) (k : Nat) :
    2^(n+S*k) % m = 2^n % m := by
  have hb := p.base
  have hu : 8 ≤ F := by decide
  have hl := p.le
  rw [bits m _ (by omega), bits m _ (by omega)] at hb
  induction k with
  | zero => simp
  | succ k ih =>
    have e : n+S*k.succ = 8+S+(n+S*k-8) := by rw [Nat.mul_succ]; omega
    rw [e, ← times, hb, times, show 8+(n+S*k-8) = n+S*k by omega, ih]

theorem Period.shift {m S n : Nat} (p : Period m S) (hn : 8 ≤ n) :
    2^((n%S)+F) % m = 2^n % m := by
  have hu : 8 ≤ F := by decide
  have e := p.skip (n := n%S+F) (by omega) (n/S)
  have he : n%S+F+S*(n/S) = n+F := by
    have := Nat.mod_add_div n S
    omega
  rw [he] at e
  obtain ⟨k,hk⟩ := p.dvd
  exact e.symm.trans (by rw [hk, p.skip hn k])

theorem Period.read {m S T n a : Nat} (p : Period m S) (hn : 8 ≤ n)
    (hdiv : S ∣ T) (ht' : 0 < T) (ht : T ≤ F) (ha : n%T = a) :
    start m a = 2^n % m := by
  subst a
  have hlt := Nat.mod_lt n ht'
  change p2 m (n%T+F) = _
  rw [bits _ _ (by omega)]
  have hu : 8 ≤ F := by decide
  have e := p.skip (n := n%T%S+F) (by omega) (n%T/S)
  have h : n%T%S+F+S*(n%T/S) = n%T+F := by
    have := Nat.mod_add_div (n%T) S
    omega
  rw [h,Nat.mod_mod_of_dvd _ hdiv] at e
  exact e.trans (p.shift hn)

end
end Ones
