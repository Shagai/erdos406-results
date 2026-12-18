import Contracts
import SpacingResult

/- The count on page 44. Checks the interval bound
   exactly as printed, including both roundings and the minimum.
   No proof input is added to either dependency. -/
noncomputable section
open Finset TritCantor
open scoped Classical
namespace CombinedBound

theorem adic (x : ℤ_[3]) (hx : x ≠ 0) (B N : ℕ) (hn : 0 < N) :
    (((Ico B (B+N)).filter fun e =>
      Clean (2^e*x) ∧ Clean (2^(e+2)*x) ∧ Clean (2^(e+8)*x)).card : ℝ) ≤
    min (((N+158750992637)/158750992638 : ℕ) : ℝ)
      ((((N+1)/2 : ℕ) : ℝ) ^ ((228391397608:ℝ)/10^12)) := by
  refine le_min ?_ (VIIProbes.orbitSpecial x B N hx hn)
  let F := (Ico B (B+N)).filter fun e =>
    Clean (2^e*x) ∧ Clean (2^(e+2)*x) ∧ Clean (2^(e+8)*x)
  have cover : F.card ≤ (range ((N+158750992637)/158750992638)).card := by
    refine card_le_card_of_injOn (fun e => (e-B)/158750992638) ?_ ?_
    · intro e he
      have a := mem_Ico.mp (mem_filter.mp he).1
      rw [mem_range]
      change (e-B)/158750992638 < (N+158750992637)/158750992638
      omega
    · intro e he f hf h
      obtain ⟨a,b⟩ := mem_filter.mp (show e ∈ F from he)
      obtain ⟨c,d⟩ := mem_filter.mp (show f ∈ F from hf)
      have := (mem_Ico.mp a).1
      have := (mem_Ico.mp c).1
      change (e-B)/158750992638 = (f-B)/158750992638 at h
      rcases lt_trichotomy e f with lt|eq|gt
      · have gap := VIIInterval.separation x hx e f lt b d
        omega
      · exact eq
      · have gap := VIIInterval.separation x hx f e gt d b
        omega
  rw [card_range] at cover
  exact Nat.cast_le.mpr cover

theorem digits (m B N : ℕ) (hm : 0 < m) (hn : 0 < N) :
    (((Ico B (B+N)).filter fun e =>
      Nat.digits 3 (m * 2^e) ⊆ [0,1] ∧ Nat.digits 3 (m * 2^(e+2)) ⊆ [0,1] ∧
      Nat.digits 3 (m * 2^(e+8)) ⊆ [0,1]).card : ℝ) ≤
    min (((N+158750992637)/158750992638 : ℕ) : ℝ)
      ((((N+1)/2 : ℕ) : ℝ) ^ ((228391397608:ℝ)/10^12)) := by
  have nz : (m:ℤ_[3]) ≠ 0 := by exact_mod_cast hm.ne'
  simpa only [← digit_bridge,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm] using
    adic m nz B N hn

end CombinedBound

#print axioms CombinedBound.adic
#print axioms CombinedBound.digits
