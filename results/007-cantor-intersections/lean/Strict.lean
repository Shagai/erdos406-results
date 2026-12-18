import Boundary
import SpacingResult

/- Combine two independently stated results. The theorem in Boundary does
   not use the spacing table. The theorem in SpacingResult does not use
   the 42-digit computation. -/
noncomputable section
open Finset TritCantor TritCantor.Blocks
open scoped Classical
namespace Strict

theorem gap (x : ℤ_[3]) (hx : x ≠ 0) (e f : ℕ) (lt : e < f)
    (he : Clean (2^e*x) ∧ Clean (2^(e+2)*x) ∧ Clean (2^(e+8)*x))
    (hf : Clean (2^f*x) ∧ Clean (2^(f+2)*x) ∧ Clean (2^(f+8)*x)) :
    158750993124 ≤ f-e := by
  have base := VIIInterval.separation x hx e f lt he hf
  have div := spacing hx ((visit x e).mpr he) ((visit x f).mpr hf)
  have ne : f-e ≠ 158750992638 := by
    intro eq
    apply Boundary.cannot x hx e 158750992638 (Nat.ModEq.refl _) he
    rwa [show e+158750992638=f by omega]
  omega

theorem interval (x : ℤ_[3]) (hx : x ≠ 0) (B : ℕ) :
    ((Ico B (B+158750993124)).filter (fun e =>
        Clean (2^e*x) ∧ Clean (2^(e+2)*x) ∧ Clean (2^(e+8)*x))).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro e he f hf
  obtain ⟨p,a⟩ := mem_filter.mp he
  obtain ⟨q,b⟩ := mem_filter.mp hf
  rw [mem_Ico] at p q
  rcases lt_trichotomy e f with lt|eq|gt
  · have := gap x hx e f lt a b
    omega
  · exact eq
  · have := gap x hx f e gt b a
    omega

theorem digits (B : ℕ) :
    ((Ico B (B+158750993124)).filter (fun e =>
        Nat.digits 3 (2^e) ⊆ [0,1] ∧ Nat.digits 3 (2^(e+2)) ⊆ [0,1] ∧
        Nat.digits 3 (2^(e+8)) ⊆ [0,1])).card ≤ 1 := by
  simpa only [← digit_bridge,Nat.cast_pow,Nat.cast_ofNat,mul_one] using
    interval 1 one_ne_zero B

end Strict
#print axioms Strict.gap
#print axioms Strict.interval
#print axioms Strict.digits
