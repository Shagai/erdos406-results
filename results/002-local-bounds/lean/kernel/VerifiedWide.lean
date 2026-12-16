import KernelWide.Range0_81
import Conclusions

/-!
Final assembly target. Requires the kernel proof of the complete range [0,81).
Every upper bound uses full search coverage. Attainment is for ordinary
powers, including windows with arbitrarily large initial exponents.
-/
namespace LocalBounds
open Wide Certificates
set_option autoImplicit false

theorem long_coverage : Covered long longTable := covered Proof.range0_81

theorem long_series : ExactSeries 4782969 5 57 longPages := series Proof.range0_81

theorem long_labels_verified :
    Manuscript.LabelCensus 14 42 4782969 5 620 Manuscript.longCoords :=
  Manuscript.long_labels long_series

theorem theorem_one_verified :
    (∀ W, W = 50001 ∨ W = 50002 → Sharp W 63 3) ∧
    (∀ W, W = 250001 ∨ W = 250002 → Sharp W 85 3) ∧
    (∀ W L, W = 9565939 ∨ W = 9565940 → 57 ≤ L ∧ L ≤ 62 → Sharp W L 5) ∧
    (∀ W L, W = 9565939 ∨ W = 9565940 → 63 ≤ L ∧ L ≤ 101 → Sharp W L 4) :=
  bounds_of_roots Proof.range0_81

theorem ordinary_corollary_verified :
    (∀ a, fullCount a 250002 ≤ 3) ∧ fullCount 0 250002 = 3 ∧
    (∀ a, fullCount a 9565940 ≤ 4) ∧ 3 ≤ fullCount 0 9565940 :=
  ordinary_of_roots Proof.range0_81

theorem all_digits_verified (u : Adic) (hu : u.Nonzero) (a : Nat) :
    (u.allHits a 250002).length ≤ 3 ∧ (u.allHits a 9565940).length ≤ 4 :=
  ⟨short_all_digits _ (.inr rfl) u hu a,
   (theorem_one_verified.2.2.2 _ 63 (.inr rfl) (by decide)).all_digits u hu a⟩

theorem censuses_verified :
    ExactSeries 25000 4 57 smallPages ∧
    ExactSeries 125000 4 57 shortPages ∧
    ExactSeries 4782969 5 57 longPages :=
  ⟨both_series.1, short_series, long_series⟩

/-!
For a direct comparison with Theorem 1, the next two public statements
use just natural numbers, functions and lists. All counts refer to
consecutive exponents, never to a range of offsets.
-/

private theorem count_explicit (a W L : Nat) :
    count 1 a W L =
    ((List.range' a W).filter fun n =>
      (List.range L).all fun j => decide (2^n / 3^j % 3 ≤ 1)).length := by
  unfold count hits
  congr 2
  funext n
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.one_mul,good_iff,List.all_eq_true,List.mem_range,decide_eq_true_eq]

private theorem passing_explicit (u : Adic) (v a W L : Nat) (hv : u.Order v) :
    (u.passing v a W L).length =
    ((List.range' a W).filter fun n => (List.range L).all fun j =>
      decide (u.res (v+j+1) * 2^n / 3^(v+j) % 3 ≤ 1)).length := by
  unfold Adic.passing hits
  congr 2
  funext n
  apply Bool.eq_iff_iff.mpr
  simp only [good_iff,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [← Adic.strip_digit hv hj]
  rfl

theorem theorem_one_explicit (W L c : Nat)
    (row : ((W = 50001 ∨ W = 50002) ∧ L = 63 ∧ c = 3) ∨
           ((W = 250001 ∨ W = 250002) ∧ L = 85 ∧ c = 3) ∨
           ((W = 9565939 ∨ W = 9565940) ∧ 57 ≤ L ∧ L ≤ 62 ∧ c = 5) ∨
           ((W = 9565939 ∨ W = 9565940) ∧ 63 ≤ L ∧ L ≤ 101 ∧ c = 4)) :
    (∀ a : Nat, ((List.range' a W).filter fun n =>
      (List.range L).all fun j => decide (2^n / 3^j % 3 ≤ 1)).length ≤ c) ∧
    (∀ A : Nat, ∃ a ≥ A, ((List.range' a W).filter fun n =>
      (List.range L).all fun j => decide (2^n / 3^j % 3 ≤ 1)).length = c) ∧
    (∀ u : Nat → Nat, (∀ i, u i < 3^i) → (∀ i j, i ≤ j → u j % 3^i = u i) →
      (∃ i, u i ≠ 0) → ∃ v : Nat, u v = 0 ∧ u (v+1) ≠ 0 ∧
        ∀ a : Nat, ((List.range' a W).filter fun n => (List.range L).all fun j =>
          decide (u (v+j+1) * 2^n / 3^(v+j) % 3 ≤ 1)).length ≤ c) := by
  have h : Sharp W L c := by
    obtain ⟨small,short,five,four⟩ := theorem_one_verified
    rcases row with ⟨w,rfl,rfl⟩ | ⟨w,rfl,rfl⟩ | ⟨w,lo,hi,rfl⟩ | ⟨w,lo,hi,rfl⟩
    · exact small _ w
    · exact short _ w
    · exact five _ _ w ⟨lo,hi⟩
    · exact four _ _ w ⟨lo,hi⟩
  refine ⟨fun a => ?_,fun A => ?_,?_⟩
  · rw [← count_explicit]
    exact h.uniform 1 a (by decide)
  · obtain ⟨a,le,eq⟩ := h.attained A
    exact ⟨a,le,(count_explicit a W L).symm.trans eq⟩
  · intro u bound compat nz
    let x : Adic := ⟨u,bound,compat⟩
    obtain ⟨v,hv,hi⟩ := h.nonzero x nz
    exact ⟨v,hv.1,hv.2,fun a => (passing_explicit x v a W L hv) ▸ hi a⟩

open Classical in
theorem ordinary_corollary_explicit :
    (∀ a : Nat, ((List.range' a 250002).filter fun n =>
      decide (∀ j : Nat, 2^n / 3^j % 3 ≤ 1)).length ≤ 3) ∧
    ((List.range' 0 250002).filter fun n =>
      decide (∀ j : Nat, 2^n / 3^j % 3 ≤ 1)).length = 3 ∧
    (∀ a : Nat, ((List.range' a 9565940).filter fun n =>
      decide (∀ j : Nat, 2^n / 3^j % 3 ≤ 1)).length ≤ 4) ∧
    3 ≤ ((List.range' 0 9565940).filter fun n =>
      decide (∀ j : Nat, 2^n / 3^j % 3 ≤ 1)).length :=
  ordinary_corollary_verified

end LocalBounds
