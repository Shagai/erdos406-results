import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
A selector in a clean ternary word is a choice of some of its occupied positions.
The row theorem uses ordinary natural numbers and ordinary binomial coefficients.
-/
namespace BinomialDescent

/-- No digit 2, including all leading zeros. -/
def Clean (N : ℕ) : Prop := ∀ i : ℕ, N / 3 ^ i % 3 ≤ 1

theorem clean_zero : Clean 0 := by
  intro i
  simp

theorem clean_cons {N d : ℕ} (hc : Clean N) (hd : d ≤ 1) :
    Clean (3 * N + d) := by
  intro i
  cases i with
  | zero => simp only [pow_zero, Nat.div_one]; omega
  | succ i =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, show (3 * N + d) / 3 = N by omega]
    exact hc i

theorem clean_tail {N : ℕ} (hc : Clean N) : Clean (N / 3) := by
  intro i
  rw [Nat.div_div_eq_div_mul, ← pow_succ']
  exact hc (i + 1)

/-- The index chooses each trit separately, with no carry. -/
inductive Picks : ℕ → ℕ → Prop
  | zero : Picks 0 0
  | next {N A d x : ℕ} (h : Picks N A) (hd : d ≤ 1) (hx : x ≤ d) :
      Picks (3 * N + d) (3 * A + x)

/-- Lucas at three transfers a unit binomial entry to a ternary selection. -/
theorem picks_of_choose {N A : ℕ} (hc : Clean N) (ha : A ≤ N)
    (hu : ¬3 ∣ N.choose A) : Picks N A := by
  induction N using Nat.strong_induction_on generalizing A with
  | h N ih =>
    by_cases hn : N = 0
    · have hA : A = 0 := by omega
      rw [hn, hA]
      exact Picks.zero
    have hc0 : N % 3 ≤ 1 := by simpa using hc 0
    have he := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := N) (k := A)
    have hv := mt (he.dvd_iff (dvd_refl 3)).mpr hu
    have hx : A % 3 ≤ N % 3 := by
      by_contra! hh
      exact hv (by rw [Nat.choose_eq_zero_of_lt hh, zero_mul]; exact dvd_zero _)
    have hh : ¬3 ∣ (N / 3).choose (A / 3) :=
      fun h => hv (dvd_mul_of_dvd_right h _)
    have hp := Picks.next (ih (N / 3) (by omega) (clean_tail hc) (by omega : A/3 ≤ N/3) hh)
      hc0 hx
    rwa [show 3 * (N / 3) + N % 3 = N by omega, show 3 * (A / 3) + A % 3 = A by omega] at hp

/-- The digit of the total and the increment encoding the choice, respectively. -/
def Digit (q m r d : ℕ) : Prop :=
  (r = m ∧ d = 0) ∨ (r = 0 ∧ d = 1) ∨ (r = q ∧ d = 1)

/-- A local invariant for any length. After consuming one low digit the new
state is z' and satisfies 3 z' = z + 2 r. The state is offset so it is positive. -/
def Invariant (q m : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  P m 0 ∧ ∀ z z' r d U : ℕ, 0 < z → z < q → Digit q m r d →
    3 * z' = z + 2 * r → P z' U → P z (3 * U + d)

theorem invariant_picks {q m : ℕ} (hm : m < q) {P : ℕ → ℕ → Prop}
    (hp : Invariant q m P) {N A : ℕ} (hs : Picks N A)
    {z : ℕ} (hz : 0 < z) (hb : z < q)
    (he : z + 2 * q * A = m + 2 * m * N) : P z N := by
  induction hs generalizing z with
  | zero =>
    have : z = m := by simpa using he
    exact this.symm ▸ hp.1
  | @next N A d x _ hd hx ih =>
    have hc : ∃ r : ℕ, Digit q m r d ∧ r ≤ q ∧
        z + 2*r + 3*(2*q*A) = 3 * (m + 2*m*N) := by
      rcases (show (d = 0 ∧ x = 0) ∨ (d = 1 ∧ x = 0) ∨ (d = 1 ∧ x = 1) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨m, Or.inl ⟨rfl,rfl⟩, hm.le, ?_⟩
        ring_nf at he ⊢
        omega
      · refine ⟨0, Or.inr (Or.inl ⟨rfl,rfl⟩), Nat.zero_le _, ?_⟩
        ring_nf at he ⊢
        omega
      · refine ⟨q, Or.inr (Or.inr ⟨rfl,rfl⟩), le_rfl, ?_⟩
        ring_nf at he ⊢
        omega
    obtain ⟨r, hdr, hqr, hr⟩ := hc
    let z' := (z + 2 * r) / 3
    have hz' : 3 * z' = z + 2 * r := by dsimp [z']; omega
    exact hp.2 z z' r d N hz hb hdr hz' (ih (z := z') (by omega) (by omega) (by omega))

theorem invariant_at_root {q m : ℕ} (h₀ : 0 < m) (hm : m < q)
    {P : ℕ → ℕ → Prop} (hp : Invariant q m P)
    {N A : ℕ} (hs : Picks N A) (he : q * A = m * N) : P m N := by
  apply invariant_picks hm hp hs h₀ hm
  rw [mul_assoc, he, mul_assoc]

end BinomialDescent
