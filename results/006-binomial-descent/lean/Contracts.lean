import BinomialDescent

/- Read the statements here without relying on shorthand for a first solution. -/
open BinomialDescent
namespace VIProbes

theorem digits (N : ℕ) :
    Nat.digits 3 N ⊆ [0, 1] ↔ ∀ i : ℕ, N / 3^i % 3 ≤ 1 :=
  digits_iff_clean N

theorem selection {N j : ℕ} (hc : Nat.digits 3 N ⊆ [0, 1]) (hj : j ≤ N) :
    Picks N j ↔ ¬3 ∣ N.choose j :=
  picks_iff ((digits_iff_clean _).mp hc) hj

theorem valuation (n j : ℕ) (hj : 0 < j) (hb : j ≤ 2^n) :
    ((2^n).choose j).factorization 2 + j.factorization 2 = n :=
  choose_valuation n j hj hb

theorem levels (n j h : ℕ) (hj : 0 < j) (hb : j ≤ 2^n) :
    2^n ∣ 2^h * j ↔ ((2^n).choose j).factorization 2 ≤ h :=
  grid_iff n j h hj hb

theorem coverage :
    ∀ m : ℕ, 1 ≤ m → m ≤ 8192 → ∀ N j : ℕ, Picks N j → 16384 * j = m * N →
      (∃ V : ℕ, Nat.digits 3 V ⊆ [0, 1] ∧ (N = 4 * V ∨ N = 256 * V)) ∨
      ∃ o : ℕ, 1 < o ∧ o.Coprime 2 ∧ o ∣ N := by
  intro m hm hhi N j hs he
  rcases covered14 m hm (by omega) hm (by omega) N j hs he with ⟨V,hv,h⟩ | ho
  · exact .inl ⟨V,(digits_iff_clean _).mpr hv,h⟩
  · exact .inr ho

theorem descent (n j : ℕ) (hn : 8 ≤ n) (hc : Nat.digits 3 (2^n) ⊆ [0, 1])
    (hj : 0 < j) (hb : j < 2^n) (hu : ¬3 ∣ (2^n).choose j)
    (hv : ((2^n).choose j).factorization 2 ≤ 14) :
    Nat.digits 3 (2^(n-2)) ⊆ [0, 1] ∨ Nat.digits 3 (2^(n-8)) ⊆ [0, 1] :=
  BinomialDescent.descent hn hc hj hb hu hv

theorem small (n : ℕ) (hn : 8 < n) (hc : Nat.digits 3 (2^n) ⊆ [0, 1]) :
    16 < n :=
  above_sixteen hn ((digits_iff_clean _).mp hc)

theorem binary (n j : ℕ) (hn : 8 < n) (hc : Nat.digits 3 (2^n) ⊆ [0, 1])
    (hm : ∀ k : ℕ, 8 < k → k < n → ¬ Nat.digits 3 (2^k) ⊆ [0, 1])
    (hj : 0 < j) (hb : j < 2^n) (hv : ((2^n).choose j).factorization 2 ≤ 14) :
    3 ∣ (2^n).choose j :=
  first_hit_vanishes hn ((digits_iff_clean _).mp hc)
    (fun k a b c => hm k a b ((digits_iff_clean _).mpr c)) hj hb hv

theorem divisible (n j : ℕ) (hn : 8 < n) (hc : Nat.digits 3 (2^n) ⊆ [0, 1])
    (hm : ∀ k : ℕ, 8 < k → k < n → ¬ Nat.digits 3 (2^k) ⊆ [0, 1])
    (hj : 0 < j) (hb : j < 2^n) (hg : 2^(n-14) ∣ j) :
    3 ∣ (2^n).choose j :=
  first_divisible hn hc hm hj hb hg

theorem grid (n : ℕ) (hn : 8 < n) (hc : Nat.digits 3 (2^n) ⊆ [0, 1])
    (hm : ∀ k : ℕ, 8 < k → k < n → ¬ Nat.digits 3 (2^k) ⊆ [0, 1]) :
    ∀ m : ℕ, 1 ≤ m → m < 16384 → 3 ∣ (2^n).choose (m * 2^(n-14)) :=
  first_grid hn hc hm

theorem expansion (N : ℕ) (hc : Nat.digits 3 N ⊆ [0, 1]) :
    ∃ S : Finset ℕ, (∑ i ∈ S, 3^i : ℕ) = N :=
  support_exists hc

theorem subsum (n : ℕ) (hn : 8 < n) (hc : Nat.digits 3 (2^n) ⊆ [0, 1])
    (hm : ∀ k : ℕ, 8 < k → k < n → ¬ Nat.digits 3 (2^k) ⊆ [0, 1])
    (S T : Finset ℕ) (hs : (∑ i ∈ S, 3^i : ℕ) = 2^n)
    (ht : T.Nonempty) (hp : T ⊂ S) :
    ¬ 2^(n-14) ∣ (∑ i ∈ T, 3^i : ℕ) :=
  first_no_subsum hn hc hm hs ht hp

end VIProbes
