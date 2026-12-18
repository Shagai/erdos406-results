import BinomialDescent.Main
import Mathlib.Data.Nat.Digits

/-!
The hypotheses below use Mathlib's ordinary, unpadded digit list.
The first theorem links that convention to the quotient test.
-/

namespace BinomialDescent

theorem digits_iff_clean (N : ℕ) : Nat.digits 3 N ⊆ [0, 1] ↔ Clean N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hz : N = 0
    · subst N
      simp [clean_zero]
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hz]
    have tail := ih (N / 3) (by omega)
    constructor
    · intro hs
      have d : N % 3 ∈ ([0, 1] : List ℕ) := hs (List.mem_cons_self _ _)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at d
      have h := tail.mp (fun _ hx => hs (List.mem_cons_of_mem _ hx))
      have c := clean_cons h (d := N % 3) (by rcases d with d | d <;> omega)
      rwa [show 3 * (N / 3) + N % 3 = N by omega] at c
    · intro hc x hx
      rcases List.mem_cons.mp hx with e | e
      · have h : N % 3 ≤ 1 := by simpa using hc 0
        simp only [List.mem_cons, List.not_mem_nil]
        omega
      · exact tail.mpr (clean_tail hc) e

/-- The unrestricted descent assertion has no minimality hypothesis. -/
theorem descent {n j : ℕ} (hn : 8 ≤ n) (hc : Nat.digits 3 (2^n) ⊆ [0, 1])
    (hj : 0 < j) (hjt : j < 2^n) (hu : ¬3 ∣ (2^n).choose j)
    (hv : ((2^n).choose j).factorization 2 ≤ 14) :
    Nat.digits 3 (2^(n-2)) ⊆ [0, 1] ∨ Nat.digits 3 (2^(n-8)) ⊆ [0, 1] := by
  rw [digits_iff_clean, digits_iff_clean]
  exact earlier_clean hn ((digits_iff_clean _).mp hc) hj hjt hu hv

theorem first_divisible {n j : ℕ} (hn : 8 < n) (hc : Nat.digits 3 (2^n) ⊆ [0, 1])
    (hfirst : ∀ k : ℕ, 8 < k → k < n → ¬ Nat.digits 3 (2^k) ⊆ [0, 1])
    (hj : 0 < j) (hjt : j < 2^n) (hg : 2^(n-14) ∣ j) :
    3 ∣ (2^n).choose j :=
  first_hit_grid hn ((digits_iff_clean _).mp hc)
    (fun k a b c => hfirst k a b ((digits_iff_clean _).mpr c)) hj hjt hg

/-- The exact 16,383 indices. No truncated exponent can occur under these hypotheses. -/
theorem first_grid {n : ℕ} (hn : 8 < n) (hc : Nat.digits 3 (2^n) ⊆ [0, 1])
    (hfirst : ∀ k : ℕ, 8 < k → k < n → ¬ Nat.digits 3 (2^k) ⊆ [0, 1]) :
    ∀ m : ℕ, 1 ≤ m → m < 16384 → 3 ∣ (2^n).choose (m * 2^(n-14)) := by
  have ht := above_sixteen hn ((digits_iff_clean _).mp hc)
  intro m hm hm'
  have he : 16384 * 2^(n-14) = 2^n := by
    rw [mul_comm, show 16384 = 2^14 by decide, Nat.pow_sub_mul_pow _ (by omega : 14 ≤ n)]
  have hp : 0 < 2^(n-14) := Nat.pow_pos (by decide)
  exact first_divisible hn hc hfirst (Nat.mul_pos hm hp)
    ((Nat.mul_lt_mul_of_pos_right hm' hp).trans_eq he) (dvd_mul_left _ _)

/-- Lucas's converse for a selected subword, with the precise residue. -/
theorem Picks.mod_three {N A : ℕ} (h : Picks N A) : N.choose A % 3 = 1 := by
  induction h with
  | zero => decide
  | @next N A d x _ hd hx ih =>
    have e := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := 3) (n := 3*N+d) (k := 3*A+x)
    have step : d.choose x = 1 := by
      rcases (show (d = 0 ∧ x = 0) ∨ (d = 1 ∧ x = 0) ∨ (d = 1 ∧ x = 1) by omega) with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
    rw [show (3*N+d)%3 = d by omega, show (3*A+x)%3 = x by omega, step, one_mul,
      show (3*N+d)/3 = N by omega, show (3*A+x)/3 = A by omega] at e
    exact Eq.trans e ih

theorem picks_iff {N A : ℕ} (hc : Clean N) (ha : A ≤ N) :
    Picks N A ↔ ¬3 ∣ N.choose A :=
  ⟨fun h => by have := h.mod_three; omega, picks_of_choose hc ha⟩

end BinomialDescent
