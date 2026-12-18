import FirstTwo.Sharp
import Mathlib.Data.Nat.Digits

/-!
# Low digit sums of the exponent plus one

The input digit sum is Mathlib's ordinary base-three digit sum. The output
digit test uses division by the appropriate power of three, starting at zero.
-/

namespace FirstTwo

/-- Decomposition of a small digit sum, even for a word padded at its high end. -/
theorem low_word (ds : List ℕ) :
    (ds.sum = 0 → Nat.ofDigits 3 ds = 0) ∧
    (ds.sum = 1 → ∃ i : ℕ, Nat.ofDigits 3 ds = 3^i) ∧
    (ds.sum = 2 → ∃ i j : ℕ, i ≤ j ∧ Nat.ofDigits 3 ds = 3^i+3^j) ∧
    (ds.sum = 3 → ∃ i j l : ℕ, i ≤ j ∧ j ≤ l ∧ Nat.ofDigits 3 ds = 3^i+3^j+3^l) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    simp only [List.sum_cons, Nat.ofDigits_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      rw [h0 (by omega)]
      omega
    · intro h
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
      · obtain ⟨i, hi⟩ := h1 (by omega)
        exact ⟨i+1, by rw [hi, pow_succ', zero_add]⟩
      · exact ⟨0, by rw [h0 (by omega)]; rfl⟩
    · intro h
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
      · obtain ⟨i,j,hij,he⟩ := h2 (by omega)
        exact ⟨i+1,j+1,by omega, by rw [he, pow_succ', pow_succ']; omega⟩
      · obtain ⟨i, hi⟩ := h1 (by omega)
        exact ⟨0,i+1,by omega, by rw [hi, pow_succ', pow_zero]⟩
      · exact ⟨0,0,le_rfl, by rw [h0 (by omega)]; rfl⟩
    · intro h
      rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl
      · obtain ⟨i,j,l,hij,hjl,he⟩ := h3 (by omega)
        exact ⟨i+1,j+1,l+1,by omega,by omega,by rw [he,pow_succ',pow_succ',pow_succ']; omega⟩
      · obtain ⟨i,j,hij,he⟩ := h2 (by omega)
        exact ⟨0,i+1,j+1,by omega,by omega,by rw [he,pow_succ',pow_succ',pow_zero]; omega⟩
      · obtain ⟨i,hi⟩ := h1 (by omega)
        exact ⟨0,0,i+1,le_rfl,by omega,by rw [hi,pow_succ',pow_zero]; omega⟩
      · exact ⟨0,0,0,le_rfl,le_rfl,by rw [h0 (by omega)]; rfl⟩

theorem clean_parity {n : ℕ} (h : digit (2^n) 0 ≠ 2) : n % 2 = 0 := by
  by_contra hn
  have he : n ≡ 1 [MOD 2 * 3^0] := by
    change n % 2 = 1
    omega
  exact h ((exponent_digits he le_rfl).trans (by decide))

theorem single_low {i : ℕ} (hi : 3 ≤ i) : ∃ q ≤ i+7, digit (Q i) q = 2 := by
  rcases hi.eq_or_lt with h | h
  · subst i
    exact ⟨10, le_rfl, single3.1⟩
  · exact ⟨i+5, by omega, (Q_first h).1⟩

/-- The input is separated modulo 3^r from the four reference words. -/
def Away (x r : ℕ) : Prop :=
  ∀ s : ℕ, s = 0 ∨ s = 1 ∨ s = 3 ∨ s = 9 → ¬ x ≡ s [MOD 3^r]

theorem away_transfer {x y r k : ℕ} (h : Away x r)
    (he : x ≡ y [MOD 3^k]) (hr : r ≤ k) : Away y r := by
  intro s hs hc
  exact h s hs ((he.of_dvd (Nat.pow_dvd_pow _ hr)).trans hc)

theorem away_single {i r : ℕ} (h : Away (3^i) r) : 3 ≤ i ∧ i < r := by
  constructor
  · by_contra hi
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact h 1 (by decide) .rfl
    · exact h 3 (by decide) .rfl
    · exact h 9 (by decide) .rfl
  · by_contra hi
    exact h 0 (by decide) (Nat.pow_dvd_pow 3 (by omega : r ≤ i)).modEq_zero_nat

theorem three_away {i j l r : ℕ} (hij : i ≤ j) (hjl : j ≤ l)
    (h : Away (3^i+3^j+3^l) r) :
    ∃ q ≤ r+27, digit (2 ^ (3 ^ i + 3 ^ j + 3 ^ l - 1)) q = 2 := by
  have h3 : 3^i+3^j+3^l ≠ 3 := fun he => h 3 (by decide) (by rw [he])
  have h9 : 3^i+3^j+3^l ≠ 9 := fun he => h 9 (by decide) (by rw [he])
  obtain ⟨q,hq,f⟩ := three_first hij hjl h3 h9
  have hf := f _ Nat.ModEq.rfl
  by_cases hj : r ≤ j
  · have he : 3^i + 3^j + 3^l ≡ 3^i [MOD 3^r] := by
      have h0 := (Nat.pow_dvd_pow 3 hj).modEq_zero_nat
      have h1 := (Nat.pow_dvd_pow 3 (hj.trans hjl)).modEq_zero_nat
      exact (h0.add_left (3^i)).add h1
    obtain ⟨hi,hir⟩ := away_single (away_transfer h he le_rfl)
    by_cases hg : i+7 ≤ j
    · obtain ⟨k,hk,hd⟩ := single_low hi
      refine ⟨k, by omega, ?_⟩
      rw [← T_power]
      exact (T_low (hk.trans hg) hjl).trans hd
    refine ⟨q, ?_, hf.1⟩
    by_contra hq'
    have high := (beyond hij hjl).mp ⟨hf, by omega⟩
    omega
  · exact ⟨q, by omega, hf.1⟩

theorem power_three_parity (i : ℕ) : 3^i % 2 = 1 := by
  have h := (show 3 ≡ 1 [MOD 2] by decide).pow i
  rw [one_pow] at h
  exact h

theorem residue_word {n t k q : ℕ}
    (hn : n%2=0) (ht : t%2=1) (he : n+1 ≡ t [MOD 3^k]) (hq : q ≤ k) :
    digit (2^n) q = digit (2^(t-1)) q := by
  have h : n+1 ≡ t [MOD 2] := by unfold Nat.ModEq; omega
  have hc : Nat.Coprime 2 (3^k) := Nat.Coprime.pow_right k (by decide)
  have hs := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h,he⟩
  have hp : n ≡ t-1 [MOD 2 * 3^k] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
    exact hs
  exact exponent_digits hp hq

/-- Complete a two-term prefix by one summand at the first untested place. -/
theorem prefix_three {n r : ℕ} (h : Away (n+1) r)
    (hs : (Nat.digits 3 ((n+1) % 3^(r+27))).sum ≤ 3) :
    ∃ q ≤ r+27, digit (2^n) q = 2 := by
  by_cases hu : digit (2^n) 0 = 2
  · exact ⟨0, by omega, hu⟩
  have hn := clean_parity hu
  let k := r+27
  let u := (n+1) % 3^k
  have he : n+1 ≡ u [MOD 3^k] := (Nat.mod_modEq _ _).symm
  have ha := away_transfer h he (by omega)
  have hu' : u < 3^k := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hd := low_word (Nat.digits 3 u)
  rw [Nat.ofDigits_digits] at hd
  obtain ⟨h0,h1,h2,h3⟩ := hd
  change (Nat.digits 3 u).sum ≤ 3 at hs
  rcases (show (Nat.digits 3 u).sum = 0 ∨ (Nat.digits 3 u).sum = 1 ∨
      (Nat.digits 3 u).sum = 2 ∨ (Nat.digits 3 u).sum = 3 by omega) with hw|hw|hw|hw
  · exact (ha 0 (by decide) (by rw [h0 hw])).elim
  · obtain ⟨i,hi⟩ := h1 hw
    rw [hi] at ha he
    obtain ⟨hi3,hir⟩ := away_single ha
    obtain ⟨q,hq,f⟩ := single_low hi3
    exact ⟨q, by omega, (residue_word hn (power_three_parity i) he (by omega)).trans f⟩
  · obtain ⟨i,j,hij,ht⟩ := h2 hw
    rw [ht] at he
    have hlt : 3^i+3^j < 3^k := ht ▸ hu'
    have hjk : j ≤ k := by
      by_contra hgt
      exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : k ≤ j))) (lt_of_le_of_lt (Nat.le_add_left _ _) hlt)
    have hl : n+1 ≡ 3^i + 3^j + 3^k [MOD 3^k] :=
      he.trans ((dvd_refl (3^k)).modEq_zero_nat.symm.add_left _)
    have hp : (3^i + 3^j + 3^k) % 2 = 1 := by
      have := power_three_parity i
      have := power_three_parity j
      have := power_three_parity k
      omega
    obtain ⟨q,hq,f⟩ := three_away hij hjk (away_transfer h hl (by omega))
    exact ⟨q,hq,(residue_word hn hp hl hq).trans f⟩
  · obtain ⟨i,j,l,hij,hjl,ht⟩ := h3 hw
    rw [ht] at he ha
    have hp : (3^i + 3^j + 3^l) % 2 = 1 := by
      have := power_three_parity i
      have := power_three_parity j
      have := power_three_parity l
      omega
    obtain ⟨q,hq,f⟩ := three_away hij hjl ha
    exact ⟨q,hq,(residue_word hn hp he hq).trans f⟩

/-- An unconditional exclusion on the actual ternary digit sum of n+1. -/
theorem digit_sum_four {n : ℕ} (hs : (Nat.digits 3 (n+1)).sum ≤ 4) :
    (∀ q : ℕ, digit (2^n) q ≠ 2) ↔ n = 0 ∨ n = 2 ∨ n = 8 := by
  constructor
  · intro h
    have hn := clean_parity (h 0)
    have hc := Nat.modEq_digits_sum 2 3 (by decide) (n+1)
    unfold Nat.ModEq at hc
    have hw : (Nat.digits 3 (n+1)).sum ≤ 3 := by omega
    by_contra he
    have hpow : ∀ j : ℕ, j < 3^j := by
      intro j
      induction j with
      | zero => decide
      | succ j ih => rw [pow_succ]; omega
    let r := n+10
    have hr : n+1 < 3^r ∧ 9 < 3^r := by
      have := hpow r
      omega
    have ha : Away (n+1) r := by
      intro s h0 hm
      unfold Nat.ModEq at hm
      rw [Nat.mod_eq_of_lt hr.1,Nat.mod_eq_of_lt (by omega : s < 3^r)] at hm
      omega
    have hd : n+1 < 3^(r+27) :=
      lt_of_lt_of_le hr.1 (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨q,_,f⟩ := prefix_three ha (by rw [Nat.mod_eq_of_lt hd]; exact hw)
    exact h q f
  · intro he
    have hf := corners (t:=n+1) (by omega)
    rw [Nat.add_sub_cancel] at hf
    exact hf

theorem weight_example :
    Away (68728007328110+1) 21 ∧
    (Nat.digits 3 ((68728007328110+1) % 3^(21+27))).sum ≤ 3 ∧
    First (2 ^ 68728007328110) 48 := by
  refine ⟨?_, ?_, ?_⟩
  · intro s h
    rcases h with rfl|rfl|rfl|rfl <;> decide
  · let ds : List ℕ := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1]
    have hv : (68728007328110+1) % 3^(21+27) = Nat.ofDigits 3 ds := by
      dsimp only [ds]
      decide
    have hd : Nat.digits 3 (Nat.ofDigits 3 ds) = ds := by
      apply Nat.digits_ofDigits 3 (by decide)
      · dsimp only [ds]
        decide
      · intro _
        exact (show (1:ℕ) ≠ 0 by decide)
    rw [hv,hd]
    dsimp only [ds]
    decide
  · rw [show (68728007328110:ℕ) = 3^20+3^23+3^29-1 by decide]
    exact extremal

theorem prefix_cost (k n : ℕ) :
    (Nat.digits 3 (n % 3^k)).sum ≤ (Nat.digits 3 n).sum := by
  induction k generalizing n with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    by_cases h : n % 3^(k+1) = 0
    · simp [h]
    have hn : n ≠ 0 := by rintro rfl; simp at h
    rw [Nat.digits_def' (by decide : 1 < 3) (Nat.pos_of_ne_zero h), Nat.digits_def' (by decide : 1 < 3) (Nat.pos_of_ne_zero hn),
        List.sum_cons, List.sum_cons, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (Nat.succ_ne_zero k)),
        pow_succ', Nat.mod_mul_right_div_self]
    exact Nat.add_le_add_left (ih _) _

theorem prefix_minimal {c : ℕ}
    (h : ∀ n r : ℕ, Away (n+1) r → (Nat.digits 3 ((n+1) % 3^(r+c))).sum ≤ 3 →
      ∃ q ≤ r+c, digit (2^n) q = 2) : 27 ≤ c := by
  obtain ⟨ha, hw, hf⟩ := weight_example
  rw [Nat.mod_eq_of_lt (by decide : 68728007328110+1 < 3^(21+27))] at hw
  obtain ⟨q,hq,he⟩ := h _ 21 ha ((prefix_cost _ _).trans hw)
  by_contra hc
  exact hf.2 q (by omega) he

end FirstTwo
