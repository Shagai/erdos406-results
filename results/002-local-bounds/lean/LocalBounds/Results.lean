import LocalBounds.Endgame
import LocalBounds.Multipliers
import LocalBounds.Witnesses

/-!
Theorem 1 and its corollary. All uses of the compiled computation are visible
in the types: ShortOK and LongOK are equalities with executable left sides.
Neither is postulated. The ordinary lower bounds do not use either equality.
-/
namespace LocalBounds

/-- The maximum over ordinary windows is attained arbitrarily far out.
The same upper bound holds for every unit and every normalized nonzero
3-adic multiplier. The unit may vary with the window. -/
structure Sharp (W L c : Nat) : Prop where
  uniform : ∀ u a : Nat, u%3 ≠ 0 → count u a W L ≤ c
  adic : ∀ u : Adic, ∀ v a : Nat, u.Order v → (u.passing v a W L).length ≤ c
  attained : ∀ A : Nat, ∃ a ≥ A, count 1 a W L = c

theorem Sharp.nonzero {W L c : Nat} (h : Sharp W L c) (u : Adic) (hu : u.Nonzero) :
    ∃ v, u.Order v ∧ ∀ a : Nat, (u.passing v a W L).length ≤ c := by
  obtain ⟨v,hv⟩ := u.order_exists hu
  exact ⟨v,hv,fun a => h.adic u v a hv⟩

theorem sharp_of_offsets {b c d W L : Nat} (h : OffsetBound b d c)
    (pos : 0 < d) (width : W ≤ 2*b+2) (le : d ≤ L) (lo : Frequent W L c) :
    Sharp W L c := by
  have hi : ∀ u a : Nat, u%3 ≠ 0 → count u a W L ≤ c := by
    intro u a hu
    exact Nat.le_trans (count_antitone le) (from_offsets h pos hu width)
  refine ⟨hi, ?_, ?_⟩
  · intro u v a hv
    exact hi _ a (Adic.is_unit hv (Nat.lt_of_lt_of_le pos le))
  · intro A
    obtain ⟨a,ha,g⟩ := lo A
    exact ⟨a,ha,Nat.le_antisymm (hi 1 a (by decide)) g⟩

theorem small_max (h : ShortOK) (W : Nat) (hw : W = 50001 ∨ W = 50002) :
    Sharp W 63 3 :=
  sharp_of_offsets (small_offsets h) (by decide) (by omega) (by decide)
    (witness_frequent witness_three (by omega) (by decide))

theorem short_max (h : ShortOK) (W : Nat) (hw : W = 250001 ∨ W = 250002) :
    Sharp W 85 3 :=
  sharp_of_offsets (short_offsets h) (by decide) (by omega) (by decide)
    (witness_frequent witness_three (by omega) (by decide))

theorem long_max_five (h : LongOK) (W L : Nat)
    (hw : W = 9565939 ∨ W = 9565940) (hd : 57 ≤ L ∧ L ≤ 62) :
    Sharp W L 5 :=
  sharp_of_offsets (long_offsets_five h) (by decide) (by omega) hd.1
    (minimal_long (by omega) (by omega))

theorem long_max_four (h : LongOK) (W L : Nat)
    (hw : W = 9565939 ∨ W = 9565940) (hd : 63 ≤ L ∧ L ≤ 101) :
    Sharp W L 4 :=
  sharp_of_offsets (long_offsets_four h) (by decide) (by omega) hd.1
    (long_lower (by omega) hd.2)

/-- The exact rows of the paper, including both possible endpoint lengths. -/
theorem theorem_one (s : ShortOK) (l : LongOK) :
    (∀ W, W = 50001 ∨ W = 50002 → Sharp W 63 3) ∧
    (∀ W, W = 250001 ∨ W = 250002 → Sharp W 85 3) ∧
    (∀ W L, W = 9565939 ∨ W = 9565940 → 57 ≤ L ∧ L ≤ 62 → Sharp W L 5) ∧
    (∀ W L, W = 9565939 ∨ W = 9565940 → 63 ≤ L ∧ L ≤ 101 → Sharp W L 4) :=
  ⟨small_max s, short_max s, long_max_five l, long_max_four l⟩

/-- No equality to four is asserted for the unrestricted long-window count. -/
theorem ordinary_corollary (s : ShortOK) (l : LongOK) :
    (∀ a, fullCount a 250002 ≤ 3) ∧ fullCount 0 250002 = 3 ∧
    (∀ a, fullCount a 9565940 ≤ 4) ∧ 3 ≤ fullCount 0 9565940 := by
  have upper : ∀ a, fullCount a 250002 ≤ 3 := fun a =>
    Nat.le_trans (full_le a 250002 85) ((short_max s _ (.inr rfl)).uniform 1 a (by decide))
  have bigger : ∀ a, fullCount a 9565940 ≤ 4 := fun a =>
    Nat.le_trans (full_le a 9565940 63)
      ((long_max_four l _ _ (.inr rfl) (by decide)).uniform 1 a (by decide))
  exact ⟨upper, Nat.le_antisymm (upper 0) (three_full (by decide)), bigger, three_full (by decide)⟩

end LocalBounds
