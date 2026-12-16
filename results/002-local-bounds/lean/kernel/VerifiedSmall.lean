import KernelSmall.Complete
import LocalBounds.Certificates.Report

/-! The first row independently of the other two spans. -/
namespace LocalBounds

theorem small_coverage : Covered (Kernel.cfg 25000) shortTable :=
  check_sound (by decide) Kernel.Small.checked

theorem small_series : Certificates.ExactSeries 25000 4 57 Certificates.smallPages :=
  Certificates.small_census (Certificates.extract small_coverage)

theorem small_verified (W : Nat) (hw : W = 50001 ∨ W = 50002) : Sharp W 63 3 :=
  sharp_of_offsets (close_table small_coverage (by decide) (by decide) tail_small)
    (by decide) (by omega) (by decide)
    (witness_frequent witness_three (by omega) (by decide))

theorem small_full (W : Nat) (hw : W = 50001 ∨ W = 50002) :
    (∀ a, fullCount a W ≤ 3) ∧ fullCount 0 W = 3 := by
  have hi : ∀ a, fullCount a W ≤ 3 := fun a =>
    Nat.le_trans (full_le a W 63) ((small_verified W hw).uniform 1 a (by decide))
  exact ⟨hi, Nat.le_antisymm (hi 0) (three_full (by omega))⟩

end LocalBounds
