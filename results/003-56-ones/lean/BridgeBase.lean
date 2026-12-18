import Ones.Consequences
import Mathlib.Data.Nat.Digits.Lemmas

/-! Optional Mathlib adapter. The core proof has no Mathlib dependency. -/
namespace Ones
set_option autoImplicit false

theorem digit_at (x i : Nat) (hi : i < (Nat.digits 3 x).length) :
    digit x i = (Nat.digits 3 x)[i] := by
  rw [digit, ← Nat.getD_digits _ _ (by decide : 2 ≤ 3), List.getD,
    List.getElem?_eq_getElem hi]
  rfl

theorem word_eq_digits (x : Nat) :
    word x (Nat.digits 3 x).length = Nat.digits 3 x := by
  unfold word
  apply List.ext_getElem (by simp)
  intro i _ h
  rw [List.getElem_map, List.getElem_range, digit_at _ _ h]

theorem clean_iff_digits (x : Nat) :
    (∀ i, digit x i ≠ 2) ↔ Nat.digits 3 x ⊆ [0,1] := by
  constructor
  · intro h a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
    rw [← digit_at _ _ hi]
    have bd : digit x i < 3 := Nat.mod_lt _ (by decide)
    have ne := h i
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  · intro h i
    by_cases hi : i < (Nat.digits 3 x).length
    · rw [digit_at _ _ hi]
      have mem := h (List.getElem_mem hi)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      omega
    · have bd : x < 3^(Nat.digits 3 x).length := Nat.lt_base_pow_length_digits (by decide)
      rw [digit_zero (Nat.lt_of_lt_of_le bd (Nat.pow_le_pow_right (by decide) (by omega)))]
      decide

end Ones
