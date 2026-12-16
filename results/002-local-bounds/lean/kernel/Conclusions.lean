import Wide.Collect
import VerifiedShort

/-!
Combine the proved short results with a theorem covering the long roots.
The inputs to this step are logical proofs, independent of the compiled replay.
-/
namespace LocalBounds
open Certificates
set_option autoImplicit false

def PaperBounds : Prop :=
  (∀ W, W = 50001 ∨ W = 50002 → Sharp W 63 3) ∧
  (∀ W, W = 250001 ∨ W = 250002 → Sharp W 85 3) ∧
  (∀ W L, W = 9565939 ∨ W = 9565940 → 57 ≤ L ∧ L ≤ 62 → Sharp W L 5) ∧
  (∀ W L, W = 9565939 ∨ W = 9565940 → 63 ≤ L ∧ L ≤ 101 → Sharp W L 4)

def OrdinaryCorollary : Prop :=
  (∀ a, fullCount a 250002 ≤ 3) ∧ fullCount 0 250002 = 3 ∧
  (∀ a, fullCount a 9565940 ≤ 4) ∧ 3 ≤ fullCount 0 9565940

theorem bounds_of_roots (h : Wide.Roots 0 81) : PaperBounds :=
  ⟨first_two_rows.1, first_two_rows.2, Wide.upper_five h, Wide.upper_four h⟩

theorem ordinary_of_roots (h : Wide.Roots 0 81) : OrdinaryCorollary := by
  have t := short_full 250002 (.inr rfl)
  exact ⟨t.1, t.2, Wide.full h 9565940 (.inr rfl)⟩

theorem after_prefix {n : Nat} (hn : n ≤ 81) (prefixDone : Wide.Roots 0 n)
    (tail : Wide.Roots n (81-n)) : PaperBounds ∧ OrdinaryCorollary ∧
    ExactSeries 4782969 5 57 longPages := by
  have all := Wide.append prefixDone (show Wide.Roots (0+n) (81-n) by rwa [Nat.zero_add])
  rw [Nat.add_sub_of_le hn] at all
  exact ⟨bounds_of_roots all,ordinary_of_roots all,Wide.series all⟩

end LocalBounds
