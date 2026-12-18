import BinomialDescent.Certificate

/-!
Arithmetic transfer for the finite certificate. The valuation is the exponent
of 2 in Nat.factorization. The complementary index uses the same ordinary row.
-/
namespace BinomialDescent

theorem odd_predecessor (n k : ℕ) (hk : k < 2^n) : (2^n-1).choose k % 2 = 1 := by
  induction n generalizing k with
  | zero =>
    have he : k = 0 := by simpa using hk
    rw [he]
    decide
  | succ n ih =>
    have hp : 0 < 2^n := Nat.pow_pos (by decide)
    rw [pow_succ] at hk ⊢
    have he := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := 2) (n := 2^n*2-1) (k := k)
    have h1 : (1 : ℕ).choose (k % 2) = 1 := by
      rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with h | h <;> rw [h] <;> decide
    rw [show (2^n*2-1)%2 = 1 by omega, h1, one_mul, show (2^n*2-1)/2 = 2^n-1 by omega] at he
    exact Eq.trans he (ih (k/2) (by omega))

theorem choose_edge {N A : ℕ} (hp : 0 < A) (hl : A ≤ N) :
    N.choose A * A = N * (N-1).choose (A-1) := by
  cases N with
  | zero => omega
  | succ n =>
    cases A with
    | zero => omega
    | succ a => exact (Nat.succ_mul_choose_eq n a).symm

/-- Exact binary valuation, including the right endpoint. -/
theorem choose_valuation (n A : ℕ) (hp : 0 < A) (hl : A ≤ 2^n) :
    ((2^n).choose A).factorization 2 + A.factorization 2 = n := by
  have hn : 0 < 2^n := Nat.pow_pos (by decide)
  have ho := odd_predecessor n (A-1) (by omega)
  have hu : ¬ 2 ∣ (2^n-1).choose (A-1) := by omega
  have hnz : (2^n-1).choose (A-1) ≠ 0 := by omega
  have hf := congrArg (fun x : ℕ => x.factorization 2) (choose_edge hp hl)
  simp only [Nat.factorization_mul (Nat.choose_pos hl).ne' hp.ne',
    Nat.factorization_mul hn.ne' hnz, Finsupp.add_apply, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul, Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hu, mul_one, add_zero] at hf
  exact hf

/-- An index is on the indicated dyadic grid exactly in these binary strata. -/
theorem grid_iff (n A h : ℕ) (hp : 0 < A) (hl : A ≤ 2^n) :
    2^n ∣ 2^h * A ↔ ((2^n).choose A).factorization 2 ≤ h := by
  have hh : 0 < 2^h := Nat.pow_pos (by decide)
  rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_pos hh hp).ne',
      Nat.factorization_mul hh.ne' hp.ne', Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul, Nat.prime_two.factorization_self, mul_one]
  have := choose_valuation n A hp hl
  omega

/-- The table covers only the first half. The second half follows by symmetry. -/
theorem descent_grid (tab : Covered 16384 1 8193)
    {N A : ℕ} (hp : 0 < A) (hl : A < N) (hc : Clean N)
    (hu : ¬3 ∣ N.choose A) (hg : N ∣ 16384 * A) : Descent N := by
  obtain ⟨m,hm⟩ := hg
  have h₀ : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ Nat.mul_pos (by decide) hp : 0 < N*m)
  have hb : m < 16384 := by
    apply Nat.lt_of_mul_lt_mul_left (a := N)
    rw [← hm, mul_comm N]
    exact Nat.mul_lt_mul_of_pos_left hl (by decide)
  by_cases hs : m ≤ 8192
  · apply tab m h₀ (by omega) h₀ hb N A (picks_of_choose hc hl.le hu)
    rw [hm, mul_comm]
  · have hcomp : ¬3 ∣ N.choose (N-A) := by rwa [Nat.choose_symm hl.le]
    apply tab (16384-m) (by omega) (by omega) (by omega) (by omega)
      N (N-A) (picks_of_choose hc (by omega) hcomp)
    rw [Nat.mul_sub_left_distrib, hm, Nat.mul_sub_right_distrib, mul_comm N]

theorem smaller_power {n : ℕ} (h : 8 ≤ n) (hd : Descent (2^n)) :
    Clean (2^(n-2)) ∨ Clean (2^(n-8)) := by
  rcases hd with ⟨V,hv,h4 | h256⟩ | ⟨o,ho,ho2,hdiv⟩
  · have he : 4 * 2^(n-2) = 2^n := by
      rw [mul_comm, show 4 = 2^2 by decide, Nat.pow_sub_mul_pow _ (by omega : 2 ≤ n)]
    have hh := Nat.mul_left_cancel (by decide : 0 < 4) (he.trans h4)
    exact Or.inl (hh.symm ▸ hv)
  · have he : 256 * 2^(n-8) = 2^n := by
      rw [mul_comm, show 256 = 2^8 by decide, Nat.pow_sub_mul_pow _ h]
    have hh := Nat.mul_left_cancel (by decide : 0 < 256) (he.trans h256)
    exact Or.inr (hh.symm ▸ hv)
  · have := (ho2.pow_right n).eq_one_of_dvd hdiv
    omega

theorem above_sixteen {n : ℕ} (h : 8 < n) (hc : Clean (2^n)) : 16 < n := by
  have short : ∀ k : Fin 17, 8 < k.val → ∃ i : Fin 11, 2^k.val / 3^i.val % 3 = 2 := by decide
  by_contra! he
  obtain ⟨i,hi⟩ := short ⟨n, by omega⟩ h
  change 2^n / 3^i.val % 3 = 2 at hi
  have := hc i.val
  omega

end BinomialDescent
