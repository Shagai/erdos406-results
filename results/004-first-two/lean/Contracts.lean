import FirstTwo

/- Independent specification checks. Quotient and remainder are on natural numbers. -/

open FirstTwo

namespace TritProbes

theorem meaning (i j l q : ℕ) :
    digit (T i j l) q = (2 ^ (3^i + 3^j + 3^l - 1) / 3^q) % 3 := by
  rw [T_power]
  rfl

theorem ordinary (i j l : ℕ) (a : i ≤ j) (b : j ≤ l)
    (c : 3^i + 3^j + 3^l ≠ 3) (d : 3^i + 3^j + 3^l ≠ 9) :
    ∃ q ≤ j+25, (2 ^ (3^i + 3^j + 3^l - 1) / 3^q) % 3 = 2 :=
  three_base a b c d

theorem shared (i j l : ℕ) (a : i ≤ j) (b : j ≤ l)
    (c : 3^i + 3^j + 3^l ≠ 3) (d : 3^i + 3^j + 3^l ≠ 9) :
    ∃ q ≤ j+25, ∀ n : ℕ,
      n % (2 * 3^(j+25)) = (3^i + 3^j + 3^l - 1) % (2 * 3^(j+25)) →
        (2^n / 3^q) % 3 = 2 :=
  three a b c d

theorem first_common (i j l : ℕ) (a : i ≤ j) (b : j ≤ l)
    (c : 3^i + 3^j + 3^l ≠ 3) (d : 3^i + 3^j + 3^l ≠ 9) :
    ∃ q ≤ j+25, ∀ n : ℕ,
      n % (2 * 3^q) = (3^i + 3^j + 3^l - 1) % (2 * 3^q) →
        (2^n / 3^q) % 3 = 2 ∧ ∀ m < q, (2^n / 3^m) % 3 ≠ 2 :=
  three_first a b c d

theorem fixed_common (i j l : ℕ) (a : i ≤ j) (b : j ≤ l)
    (c : 3^i + 3^j + 3^l ≠ 3) (d : 3^i + 3^j + 3^l ≠ 9) :
    ∃ q ≤ j+25, ∀ n : ℕ,
      n % (2 * 3^(j+25)) = (3^i + 3^j + 3^l - 1) % (2 * 3^(j+25)) →
        (2^n / 3^q) % 3 = 2 ∧ ∀ m < q, (2^n / 3^m) % 3 ≠ 2 := by
  obtain ⟨q,hq,h⟩ := three_first a b c d
  exact ⟨q,hq,fun n hn => first_exponent (show n ≡ _ [MOD 2 * 3^(j+25)] from hn)
    hq (h _ Nat.ModEq.rfl)⟩

theorem original_window (i j l : ℕ) (a : i ≤ j) (b : j ≤ l)
    (c : 3^i + 3^j + 3^l ≠ 3) (d : 3^i + 3^j + 3^l ≠ 9) :
    ∃ q ≤ j+64, ∀ n : ℕ,
      n % (2 * 3^(j+64)) = (3^i + 3^j + 3^l - 1) % (2 * 3^(j+64)) →
        (2^n / 3^q) % 3 = 2 :=
  three64 a b c d

theorem exact_order (k p : ℕ) :
    ((2 : ℕ)^p % 3^(k+1) = 1 % 3^(k+1)) ↔ 2 * 3^k ∣ p :=
  exponent_order k p

theorem exact_period (k p : ℕ) :
    (∀ n : ℕ, 2^(n+p) % 3^(k+1) = 2^n % 3^(k+1)) ↔ 2 * 3^k ∣ p :=
  least_period k p

theorem one (r n : ℕ) (a : 4 ≤ r)
    (h : n % (2 * 3^(r+5)) = (3^r - 1) % (2 * 3^(r+5))) :
    (2^n / 3^(r+5)) % 3 = 2 ∧ ∀ m < r+5, (2^n / 3^m) % 3 ≠ 2 :=
  single a h

theorem early :
    (2^26 / 3^10 : ℕ) % 3 = 2 ∧ ∀ m < 10, (2^26 / 3^m : ℕ) % 3 ≠ 2 :=
  single3

theorem clean_cases (n : ℕ) (h : n = 0 ∨ n = 2 ∨ n = 8) :
    ∀ m : ℕ, (2^n / 3^m) % 3 ≠ 2 := by
  have hc := corners (t:=n+1) (by omega)
  rw [Nat.add_sub_cancel] at hc
  exact hc

theorem high (i j l q : ℕ) (a : i ≤ j) (b : j ≤ l) :
    (((2 ^ (3^i + 3^j + 3^l - 1) / 3^q) % 3 = 2 ∧
      ∀ m < q, (2 ^ (3^i + 3^j + 3^l - 1) / 3^m) % 3 ≠ 2) ∧ j+20 ≤ q) ↔
    (i=11 ∧ j=14 ∧ l=19 ∧ q=34) ∨ (i=13 ∧ j=16 ∧ l=34 ∧ q=36) ∨
    (i=18 ∧ j=21 ∧ l=27 ∧ q=44) ∨ (i=20 ∧ j=23 ∧ l=29 ∧ q=48) :=
  beyond a b

theorem equality (i j l : ℕ) (a : i ≤ j) (b : j ≤ l) :
    ((2 ^ (3^i + 3^j + 3^l - 1) / 3^(j+25)) % 3 = 2 ∧
      ∀ m < j+25, (2 ^ (3^i + 3^j + 3^l - 1) / 3^m) % 3 ≠ 2) ↔
    i=20 ∧ j=23 ∧ l=29 :=
  maximal a b

theorem large (i j l : ℕ) (a : i ≤ j) (b : j ≤ l) (c : 24 ≤ j) :
    ∃ q ≤ j+19, (q = j+19 ↔ i+3=j ∧ l=j+6) ∧
      ∀ n : ℕ, n % (2 * 3^(j+19)) = (3^i + 3^j + 3^l - 1) % (2 * 3^(j+19)) →
        (2^n / 3^q) % 3 = 2 ∧ ∀ m < q, (2^n / 3^m) % 3 ≠ 2 :=
  late a b c

theorem attained (j n : ℕ) (a : 24 ≤ j)
    (h : n % (2 * 3^(j+19)) = (3^(j-3) + 3^j + 3^(j+6) - 1) % (2 * 3^(j+19))) :
    (2^n / 3^(j+19)) % 3 = 2 ∧ ∀ m < j+19, (2^n / 3^m) % 3 ≠ 2 :=
  late_attained a h

theorem sharp_residue :
    (2:ℕ)^68728007328110 % 3^49 = 187558174834321221390298 := by
  rw [show (68728007328110 : ℕ) = 3^20 + 3^23 + 3^29 - 1 by decide]
  exact extremal_residue

theorem unpack {x q : ℕ} (h : First x q) :
    (x / 3^q) % 3 = 2 ∧ ∀ m < q, (x / 3^m) % 3 ≠ 2 := h

theorem unpack_zero {x q : ℕ} (h : digit x q = 0) :
    (x / 3^q) % 3 = 0 := h

theorem sharp_first :
    (2^68728007328110 / 3^48 : ℕ) % 3 = 2 ∧
      ∀ m < 48, (2^68728007328110 / 3^m : ℕ) % 3 ≠ 2 := by
  rw [show (68728007328110 : ℕ) = 3^20 + 3^23 + 3^29 - 1 by decide]
  exact unpack extremal

theorem shortened_modulus :
    ∃ n : ℕ, n % (2 * 3^47) = 68728007328110 % (2 * 3^47) ∧
      ∀ m ≤ 48, (2^n / 3^m) % 3 ≠ 2 :=
  shortened

theorem sharp_universal (c : ℕ)
    (h : ∀ i j l : ℕ, i ≤ j → j ≤ l → 3^i + 3^j + 3^l ≠ 3 → 3^i + 3^j + 3^l ≠ 9 →
      ∃ q ≤ j+c, (2 ^ (3^i + 3^j + 3^l - 1) / 3^q) % 3 = 2) : 25 ≤ c :=
  minimal h

theorem sharp_progression (c : ℕ)
    (h : ∀ i j l : ℕ, i ≤ j → j ≤ l → 3^i + 3^j + 3^l ≠ 3 → 3^i + 3^j + 3^l ≠ 9 →
      ∃ q ≤ j+c, ∀ n : ℕ, n % (2 * 3^(j+c)) = (3^i + 3^j + 3^l - 1) % (2 * 3^(j+c)) →
        (2^n / 3^q) % 3 = 2) : 25 ≤ c :=
  minimal_progression h

theorem sharp_late (c J : ℕ)
    (h : ∀ i j l : ℕ, 24 ≤ j → J ≤ j → i ≤ j → j ≤ l →
      ∃ q ≤ j+c, (2 ^ (3^i + 3^j + 3^l - 1) / 3^q) % 3 = 2) : 19 ≤ c :=
  late_minimal h

theorem list_classification (n : ℕ) (h : (Nat.digits 3 (n+1)).sum ≤ 4) :
    Nat.digits 3 (2^n) ⊆ [0,1] ↔ n = 0 ∨ n = 2 ∨ n = 8 :=
  ordinary_classification n h

theorem list_first (i j l : ℕ) (a : i ≤ j) (b : j ≤ l)
    (c : 3^i + 3^j + 3^l ≠ 3) (d : 3^i + 3^j + 3^l ≠ 9) :
    ∃ q ≤ j+25, ∀ n : ℕ,
      n % (2 * 3^q) = (3^i + 3^j + 3^l - 1) % (2 * 3^q) →
      (Nat.digits 3 (2^n))[q]? = some 2 ∧
      ∀ p < q, (Nat.digits 3 (2^n))[p]? ≠ some 2 :=
  ordinary_window a b c d

end TritProbes

namespace TritProbes

theorem parity (n : ℕ) (h : ∀ q : ℕ, (2^n / 3^q) % 3 ≠ 2) : n % 2 = 0 :=
  clean_parity (h 0)

theorem low_list (ds : List ℕ) :
    (ds.sum = 0 → Nat.ofDigits 3 ds = 0) ∧
    (ds.sum = 1 → ∃ i : ℕ, Nat.ofDigits 3 ds = 3^i) ∧
    (ds.sum = 2 → ∃ i j : ℕ, i ≤ j ∧ Nat.ofDigits 3 ds = 3^i+3^j) ∧
    (ds.sum = 3 → ∃ i j l : ℕ, i ≤ j ∧ j ≤ l ∧ Nat.ofDigits 3 ds = 3^i+3^j+3^l) :=
  low_word ds

theorem single_bound (i : ℕ) (h : 3 ≤ i) :
    ∃ q ≤ i+7, (2^(3^i-1) / 3^q) % 3 = 2 := single_low h

theorem separated (x r : ℕ) :
    Away x r ↔ (x % 3^r ≠ 0 ∧ x % 3^r ≠ 1 % 3^r ∧
      x % 3^r ≠ 3 % 3^r ∧ x % 3^r ≠ 9 % 3^r) := by
  constructor
  · intro h
    refine ⟨?_, h 1 (by decide), h 3 (by decide), h 9 (by decide)⟩
    simpa only [Nat.ModEq, Nat.zero_mod] using h 0 (by decide)
  · rintro ⟨a,b,c,d⟩ s hs
    rcases hs with rfl|rfl|rfl|rfl
    · simpa only [Nat.ModEq, Nat.zero_mod] using a
    · exact b
    · exact c
    · exact d

theorem separation_transfer (x y r k : ℕ)
    (h : ∀ s : ℕ, s = 0 ∨ s = 1 ∨ s = 3 ∨ s = 9 → x % 3^r ≠ s % 3^r)
    (e : x % 3^k = y % 3^k) (le : r ≤ k) :
    ∀ s : ℕ, s = 0 ∨ s = 1 ∨ s = 3 ∨ s = 9 → y % 3^r ≠ s % 3^r :=
  away_transfer h e le

theorem separated_one (i r : ℕ)
    (h : ∀ s : ℕ, s = 0 ∨ s = 1 ∨ s = 3 ∨ s = 9 → 3^i % 3^r ≠ s % 3^r) :
    3 ≤ i ∧ i < r := away_single h

theorem separated_three (i j l r : ℕ) (a : i ≤ j) (b : j ≤ l)
    (h : ∀ s : ℕ, s = 0 ∨ s = 1 ∨ s = 3 ∨ s = 9 →
      (3^i+3^j+3^l) % 3^r ≠ s % 3^r) :
    ∃ q ≤ r+27, (2^(3^i+3^j+3^l-1) / 3^q) % 3 = 2 := three_away a b h

theorem odd_three (i : ℕ) : 3^i % 2 = 1 := power_three_parity i

theorem residue (n t k q : ℕ) (a : n%2 = 0) (b : t%2 = 1)
    (h : (n+1)%3^k = t%3^k) (le : q ≤ k) :
    (2^n / 3^q)%3 = (2^(t-1) / 3^q)%3 := residue_word a b h le

theorem sparse_prefix (n r : ℕ)
    (a : (n+1) % 3^r ≠ 0)
    (b : (n+1) % 3^r ≠ 1 % 3^r)
    (c : (n+1) % 3^r ≠ 3 % 3^r)
    (d : (n+1) % 3^r ≠ 9 % 3^r)
    (h : (Nat.digits 3 ((n+1) % 3^(r+27))).sum ≤ 3) :
    ∃ q ≤ r+27, (2^n / 3^q)%3 = 2 :=
  prefix_three ((separated _ _).mpr ⟨a,b,c,d⟩) h

theorem total (n : ℕ) (h : (Nat.digits 3 (n+1)).sum ≤ 4) :
    (∀ q : ℕ, (2^n / 3^q) % 3 ≠ 2) ↔ n=0 ∨ n=2 ∨ n=8 :=
  digit_sum_four h

theorem prefix_witness :
    (∀ s : ℕ, s = 0 ∨ s = 1 ∨ s = 3 ∨ s = 9 →
      (68728007328110+1) % 3^21 ≠ s % 3^21) ∧
    (Nat.digits 3 ((68728007328110+1) % 3^(21+27))).sum ≤ 3 ∧
    (2^68728007328110 / 3^48 : ℕ) % 3 = 2 ∧
      ∀ m < 48, (2^68728007328110 / 3^m : ℕ) % 3 ≠ 2 :=
  ⟨weight_example.1, weight_example.2.1, unpack weight_example.2.2⟩

theorem monotone (k n : ℕ) :
    (Nat.digits 3 (n % 3^k)).sum ≤ (Nat.digits 3 n).sum := prefix_cost k n

theorem sharp_prefix (c : ℕ)
    (h : ∀ n r : ℕ, (n+1) % 3^r ≠ 0 → (n+1) % 3^r ≠ 1 % 3^r →
      (n+1) % 3^r ≠ 3 % 3^r → (n+1) % 3^r ≠ 9 % 3^r →
      (Nat.digits 3 ((n+1) % 3^(r+c))).sum ≤ 3 →
      ∃ q ≤ r+c, (2^n / 3^q) % 3 = 2) : 27 ≤ c := by
  apply prefix_minimal
  intro n r hn
  obtain ⟨a,b,c',d⟩ := (separated _ _).mp hn
  exact h n r a b c' d

theorem next (k n u : ℕ) :
    (2^(n+2*3^k*u) / 3^(k+1)) % 3 =
      ((2^n / 3^(k+1))%3 + (2^n%3)*u) % 3 := next_digit k n u

theorem explicit_loss :
    (2^(68728007328110+2*3^47) / 3^48 : ℕ) % 3 = 0 := by
  rw [show (68728007328110 : ℕ) = 3^20 + 3^23 + 3^29 - 1 by decide]
  exact unpack_zero exact_loss

theorem larger (i j l d : ℕ) (a : i ≤ j) (b : j ≤ l)
    (c : 3^i + 3^j + 3^l ≠ 3) (e : 3^i + 3^j + 3^l ≠ 9) (f : j+25 ≤ d) :
    ∃ q ≤ j+25, ∀ n : ℕ, n % (2 * 3^d) = (3^i + 3^j + 3^l - 1) % (2 * 3^d) →
      (2^n / 3^q) % 3 = 2 ∧ ∀ m < q, (2^n / 3^m) % 3 ≠ 2 :=
  shared_window a b c e f

end TritProbes
