import Ternary

/- Check the advertised statements directly against ordinary ternary digits.
This file deliberately gives the set and the summand without local definitions. -/
namespace TenthProbes

theorem positive (n : ℕ) : 0 < ((Nat.digits 3 (2^n)).filter (· != 0)).length :=
  Ternary.weight_pos n

theorem finite (K : ℕ) : {n : ℕ | ((Nat.digits 3 (2^n)).filter (· != 0)).length ≤ K}.Finite :=
  Ternary.sparse_finite K

theorem count (K : ℕ) :
    {n : ℕ | ((Nat.digits 3 (2^n)).filter (· != 0)).length ≤ K}.ncard ≤ 41000*K^10 :=
  (Ternary.sparse_bound K).1

theorem series :
    Summable (fun n : ℕ => 1 / (((Nat.digits 3 (2^n)).filter (· != 0)).length : ℝ)^10) ∧
    (∑' n : ℕ, 1 / (((Nat.digits 3 (2^n)).filter (· != 0)).length : ℝ)^10) ≤ 41000 :=
  Ternary.moment

theorem cover (K : ℕ) :
    ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ {n : ℕ | ((Nat.digits 3 (2^n)).filter (· != 0)).length ≤ K} ∧
      F.card ≤ 100*K^10 ∧ ∀ y : ℕ, ((Nat.digits 3 (2^y)).filter (· != 0)).length ≤ K →
      ∃ x ∈ F, x ≤ y ∧ y-x < 410 :=
  (Ternary.sparse_bound K).2

theorem separated (E : Finset ℕ)
    (h : ∀ x ∈ E, ∀ y ∈ E, x < y → 410 ≤ y-x) :
    (∑ n ∈ E, 1 / (((Nat.digits 3 (2^n)).filter (· != 0)).length : ℝ)^10) ≤ 100 :=
  (Ternary.finite_moment E).2 h

theorem asymptotic :
    Filter.Tendsto (fun K : ℕ =>
      ({n : ℕ | ((Nat.digits 3 (2^n)).filter (· != 0)).length ≤ K}.ncard:ℝ)/(K:ℝ)^10)
      Filter.atTop (nhds 0) :=
  Ternary.sparse_limit

end TenthProbes

namespace TenthProbes

/-- Independent specification. The exponent map e need not be injective. -/
def terms (u : ℝ) (W : ℕ) (n : ℤ) (k : ℕ) :=
  0 < k ∧ ∃ (B : ℕ) (c : Fin k → ℤ) (e : Fin k → ℕ), 0 < B ∧ B ≤ 3^W ∧
    (∀ i, (c i).natAbs ≤ 3^W) ∧ ((∑ i, c i*3^(e i) : ℤ) : ℝ) = B*u*(2:ℝ)^n

def labels (u : ℝ) (W : ℕ) : Set ℤ := {n | ∃ k, terms u W n k}

noncomputable def minimum (u : ℝ) (W : ℕ) (n : labels u W) : ℕ := by
  classical
  exact Nat.find (show ∃ k, terms u W n k from n.property)

theorem minimum_ok (u : ℝ) (W : ℕ) (n : labels u W) :
    terms u W n (minimum u W n) ∧
    (∀ k, terms u W n k → minimum u W n ≤ k) ∧
    minimum u W n = Ternary.Signed.least u W n := by
  classical
  have ht : ∃ k, terms u W n k := n.property
  have h := Ternary.Signed.least_spec (u := u) (W := W) (n := n) n.property
  unfold minimum
  exact ⟨Nat.find_spec ht, fun _ hk => Nat.find_min' ht hk,
    le_antisymm (Nat.find_min' ht h.1) (h.2 _ (Nat.find_spec ht))⟩

theorem signed_series (u : ℝ) (W : ℕ) (hu : u ≠ 0) (hw : 0 < W) :
    Summable (fun n : labels u W => 1/(minimum u W n:ℝ)^10) ∧
      (∑' n : labels u W, 1/(minimum u W n:ℝ)^10) ≤ 41000*(W:ℝ) := by
  have e : minimum u W = fun n : labels u W => Ternary.Signed.least u W n :=
    funext (fun n => (minimum_ok u W n).2.2)
  rw [e]
  exact Ternary.Signed.moment hu hw

theorem signed_count (u : ℝ) (W K : ℕ) (hu : u ≠ 0) (hw : 0 < W) :
    {n : ℤ | ∃ k ≤ K, terms u W n k}.Finite ∧
      {n : ℤ | ∃ k ≤ K, terms u W n k}.ncard ≤ 41000*W*K^10 :=
  ⟨(Ternary.Signed.covering hu hw K).1,(Ternary.Signed.covering hu hw K).2.1⟩

theorem signed_cover (u : ℝ) (W K : ℕ) (hu : u ≠ 0) (hw : 0 < W) :
    ∃ F : Finset ℤ, (↑F : Set ℤ) ⊆ {n : ℤ | ∃ k ≤ K, terms u W n k} ∧ F.card ≤ 100*K^10 ∧
      ∀ y : ℤ, (∃ k ≤ K, terms u W y k) → ∃ x ∈ F, 0 ≤ y-x ∧ y-x < 410*(W:ℤ) :=
  (Ternary.Signed.covering hu hw K).2.2

theorem signed_width (u : ℝ) (W K : ℕ) (hu : u ≠ 0) (hw : 0 < W) :
    ∃ F : Finset ℤ, F.card ≤ 41000*K^10 ∧ ∀ y : ℤ, (∃ k ≤ K, terms u W y k) →
      ∃ x ∈ F, 0 ≤ y-x ∧ y-x < (W:ℤ) :=
  Ternary.Signed.width_cover hu hw K

theorem signed_limit (u : ℝ) (W : ℕ) (hu : u ≠ 0) (hw : 0 < W) :
    Filter.Tendsto (fun K : ℕ =>
      ({n : ℤ | ∃ k ≤ K, terms u W n k}.ncard:ℝ)/(K:ℝ)^10) Filter.atTop (nhds 0) :=
  Ternary.Signed.few_limit hu hw

end TenthProbes

namespace TenthProbes

/-- Compare the word with its shift, using zero on both ends. -/
def distance (p n : ℕ) : ℕ :=
  let l := Nat.digits 3 (2^n)
  ((Finset.range (l.length+p)).filter (fun i =>
    ((List.replicate p 0 ++ l)[i]?).getD 0 ≠ (l[i]?).getD 0)).card

/-- In a word on 0 and 1, count places that start an interval of ones. -/
def blocks (n : ℕ) : ℕ :=
  let l := Nat.digits 3 (2^n)
  ((Finset.range (l.length+1)).filter (fun i =>
    ((0 :: l)[i]?).getD 0 = 0 ∧ (l[i]?).getD 0 = 1)).card

def exceptional (K : ℕ) := {n : ℕ | Nat.digits 3 (2^n) ⊆ [0,1] ∧ blocks n ≤ K}
def closeShift (W K : ℕ) := {n : ℕ | ∃ p, 0 < p ∧ p ≤ W ∧ distance p n ≤ K}

theorem edges (n : ℕ) (h : Nat.digits 3 (2^n) ⊆ [0,1]) :
    0 < blocks n ∧ distance 1 n = 2 * blocks n :=
  ⟨Ternary.Changes.runs_pos h, Ternary.Changes.twice_runs h⟩

theorem shift_series (p : ℕ) (hp : 0 < p) :
    Summable (fun n : ℕ => 1/(distance p n:ℝ)^10) ∧
    (∑' n : ℕ, 1/(distance p n:ℝ)^10) ≤ 41000 :=
  Ternary.Changes.moment hp

theorem shift_cover (p K : ℕ) (hp : 0 < p) :
    {n | distance p n ≤ K}.Finite ∧ {n | distance p n ≤ K}.ncard ≤ 41000*K^10 ∧
      ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ {n | distance p n ≤ K} ∧ F.card ≤ 100*K^10 ∧
        ∀ y : ℕ, distance p y ≤ K → ∃ x ∈ F, x ≤ y ∧ y-x < 410 :=
  Ternary.Changes.fixed_cover hp K

theorem variable_shift (W K : ℕ) (hw : 0 < W) :
    (closeShift W K).Finite ∧ (closeShift W K).ncard ≤ 41000*W*K^10 ∧
      ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ closeShift W K ∧ F.card ≤ 100*K^10 ∧
        ∀ y ∈ closeShift W K, ∃ x ∈ F, x ≤ y ∧ y-x < 410*W :=
  Ternary.Changes.variable_cover hw K

theorem runs_series :
    Summable (fun n : {n : ℕ // Nat.digits 3 (2^n) ⊆ [0,1]} => 1/(blocks n:ℝ)^10) ∧
    (∑' n : {n : ℕ // Nat.digits 3 (2^n) ⊆ [0,1]}, 1/(blocks n:ℝ)^10) ≤ 41984000 :=
  Ternary.Changes.runs_moment

theorem runs_count (K : ℕ) :
    (exceptional K).Finite ∧ (exceptional K).ncard ≤ 41000*(2*K)^10 ∧
      ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ exceptional K ∧ F.card ≤ 100*(2*K)^10 ∧
        ∀ y ∈ exceptional K, ∃ x ∈ F, x ≤ y ∧ y-x < 410 :=
  Ternary.Changes.runs_cover K

theorem runs_limit :
    Filter.Tendsto (fun K : ℕ => ((exceptional K).ncard:ℝ)/(K:ℝ)^10)
      Filter.atTop (nhds 0) :=
  Ternary.Changes.runs_limit

end TenthProbes
