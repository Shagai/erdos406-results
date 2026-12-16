import KernelShort.Complete
import Manuscript

/-!
Both shorter spans and their ordinary full-expansion maxima.
The last two results use only the long search as an explicit premise.
-/
namespace LocalBounds

theorem short_coverage : Covered short shortTable := Wide.Mid.Proof.certified

theorem short_series : Certificates.ExactSeries 125000 4 57 Certificates.shortPages :=
  Wide.Mid.series Wide.Mid.Proof.all_roots

theorem both_series :
    Certificates.ExactSeries 25000 4 57 Certificates.smallPages ∧
    Certificates.ExactSeries 125000 4 57 Certificates.shortPages :=
  ⟨Certificates.small_chain.sound (Certificates.narrow (b:=125000) (b':=25000) (by decide)
    Certificates.short57_valid (Certificates.extract short_coverage)), short_series⟩

theorem first_two_rows :
    (∀ W, W = 50001 ∨ W = 50002 → Sharp W 63 3) ∧
    (∀ W, W = 250001 ∨ W = 250002 → Sharp W 85 3) := by
  constructor
  · intro W h
    exact sharp_of_offsets (close_table short_coverage (by decide) (by decide) tail_small)
      (by decide) (by omega) (by decide) (witness_frequent witness_three (by omega) (by decide))
  · intro W h
    exact sharp_of_offsets (close_table short_coverage (by decide) (by decide) tail_short)
      (by decide) (by omega) (by decide) (witness_frequent witness_three (by omega) (by decide))

theorem short_full (W : Nat) (hw : W = 250001 ∨ W = 250002) :
    (∀ a, fullCount a W ≤ 3) ∧ fullCount 0 W = 3 := by
  have hi : ∀ a, fullCount a W ≤ 3 := fun a =>
    Nat.le_trans (full_le a W 85) ((first_two_rows.2 W hw).uniform 1 a (by decide))
  exact ⟨hi, Nat.le_antisymm (hi 0) (three_full (by omega))⟩

theorem short_labels_verified :
    Manuscript.LabelCensus 11 45 125000 4 260 Manuscript.shortCoords :=
  Manuscript.short_labels short_series

theorem short_all_digits (W : Nat) (hw : W = 250001 ∨ W = 250002) (u : Adic) (hu : u.Nonzero)
    (a : Nat) : (u.allHits a W).length ≤ 3 :=
  (first_two_rows.2 W hw).all_digits u hu a

theorem theorem_one_after_short (l : LongOK) :
    (∀ W, W = 50001 ∨ W = 50002 → Sharp W 63 3) ∧
    (∀ W, W = 250001 ∨ W = 250002 → Sharp W 85 3) ∧
    (∀ W L, W = 9565939 ∨ W = 9565940 → 57 ≤ L ∧ L ≤ 62 → Sharp W L 5) ∧
    (∀ W L, W = 9565939 ∨ W = 9565940 → 63 ≤ L ∧ L ≤ 101 → Sharp W L 4) :=
  ⟨first_two_rows.1, first_two_rows.2, long_max_five l, long_max_four l⟩

theorem corollary_after_short (l : LongOK) :
    (∀ a, fullCount a 250002 ≤ 3) ∧ fullCount 0 250002 = 3 ∧
    (∀ a, fullCount a 9565940 ≤ 4) ∧ 3 ≤ fullCount 0 9565940 :=
  ⟨(short_full _ (.inr rfl)).1, (short_full _ (.inr rfl)).2, fun a =>
    Nat.le_trans (full_le a _ 63) ((long_max_four l _ _ (.inr rfl) (by decide)).uniform 1 a (by decide)),
    three_full (by decide)⟩

end LocalBounds
