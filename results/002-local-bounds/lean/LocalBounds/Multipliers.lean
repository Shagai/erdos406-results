import LocalBounds.Windows

/-!
A 3-adic integer is represented by its coherent least nonnegative residues
modulo every 3^l. Only this inverse-limit description is needed. Digit i is
computed from the residue at width i+1, before division by any power of 3.
-/
namespace LocalBounds

structure Adic where
  res : Nat → Nat
  reduced : ∀ l, res l < 3^l
  compatible : ∀ l m, l ≤ m → res m % 3^l = res l

namespace Adic

def Nonzero (u : Adic) := ∃ l, u.res l ≠ 0
def Order (u : Adic) (v : Nat) := u.res v = 0 ∧ u.res (v+1) ≠ 0

def ofNat (x : Nat) : Adic where
  res l := x % 3^l
  reduced _ := Nat.mod_lt _ (Nat.pow_pos (by decide))
  compatible _ _ le := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 le)

theorem order_exists (u : Adic) (h : u.Nonzero) : ∃ v, u.Order v := by
  obtain ⟨l,hl⟩ := h
  induction l with
  | zero =>
    have lt := u.reduced 0
    simp only [Nat.pow_zero] at lt
    omega
  | succ l ih =>
    by_cases h₀ : u.res l = 0
    · exact ⟨l,h₀,hl⟩
    · exact ih h₀

theorem order_unique {u : Adic} {v w : Nat} (hv : u.Order v) (hw : u.Order w) : v = w := by
  have le : ∀ {a b}, u.Order a → u.Order b → b ≤ a := by
    intro a b ha hb
    apply Nat.le_of_not_lt
    intro h
    have f := u.compatible (a+1) b h
    rw [hb.1, Nat.zero_mod] at f
    exact ha.2 f.symm
  exact Nat.le_antisymm (le hw hv) (le hv hw)

/-- Least representative of the unit after stripping v zero trits. -/
def unitAt (u : Adic) (v l : Nat) := u.res (v+l) / 3^v

theorem factor {u : Adic} {v : Nat} (hv : u.Order v) (l : Nat) :
    u.res (v+l) = 3^v * u.unitAt v l := by
  have h := Nat.mod_add_div (u.res (v+l)) (3^v)
  rw [u.compatible v _ (by omega), hv.1, Nat.zero_add] at h
  exact h.symm

theorem is_unit {u : Adic} {v l : Nat} (hv : u.Order v) (pos : 0 < l) :
    u.unitAt v l % 3 ≠ 0 := by
  intro bad
  apply hv.2
  rw [← u.compatible (v+1) (v+l) (by omega), factor hv l,
      Nat.pow_succ, Nat.mul_mod_mul_left, bad, Nat.mul_zero]

def productDigit (u : Adic) (n i : Nat) := (u.res (i+1)*2^n) / 3^i % 3

theorem productDigit_eq (u : Adic) (n i m : Nat) (hi : i < m) :
    u.productDigit n i = u.res m * 2^n / 3^i % 3 := by
  rw [productDigit, ← u.compatible (i+1) m hi, Nat.pow_succ]
  have eq := Nat.mod_mul_mod (u.res m) (2^n) (3^i*3)
  rw [← Nat.mod_mul_right_div_self _ (3^i) 3, eq, Nat.mod_mul_right_div_self]

theorem strip_digit {u : Adic} {v l i : Nat} (hv : u.Order v) (hi : i < l) (n : Nat) :
    u.productDigit n (v+i) = u.unitAt v l * 2^n / 3^i % 3 := by
  rw [productDigit_eq _ _ _ (v+l) (by omega), factor hv l, Nat.pow_add,
    ← Nat.div_div_eq_div_mul, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

def passing (u : Adic) (v a W L : Nat) : List Nat :=
  hits (u.unitAt v L) a W L

/-- The count is exactly the one testing trits beginning at the original valuation. -/
theorem mem_passing {u : Adic} {v a W L n : Nat} (hv : u.Order v) :
    n ∈ u.passing v a W L ↔ (a ≤ n ∧ n < a+W) ∧
      ∀ i < L, u.productDigit n (v+i) ≤ 1 := by
  rw [passing, mem_hits_digits]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by
    rw [strip_digit hv hi]

theorem ordinary (a W L : Nat) :
    (ofNat 1).passing 0 a W L = hits 1 a W L := by
  simp only [passing, ofNat, unitAt, Nat.zero_add, Nat.pow_zero, Nat.div_one, hits]
  congr 1
  funext n
  exact good_congr (Nat.mod_mul_mod ..)

end Adic
end LocalBounds
