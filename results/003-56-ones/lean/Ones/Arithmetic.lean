import Ones.Digits

/-! Audited arithmetic specializations. The trit tables are checked
against division and remainder on every input, inside the kernel. -/
namespace Ones
set_option autoImplicit false
noncomputable section

def allBelow (f : Nat → Bool) : Nat → Bool :=
  Nat.rec (motive := fun _ => Bool) true fun i prev => f i && prev

theorem allBelow_iff (f : Nat → Bool) (n : Nat) :
    allBelow f n = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    change (f n && allBelow f n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h,g⟩ i hi
      by_cases e : i = n
      · exact e.symm ▸ h
      · exact g i (by omega)
    · exact fun h => ⟨h _ (by omega),fun i hi => h _ (by omega)⟩

def cleanBool (x n : Nat) := allBelow (fun i => !(Nat.beq (digit x i) 2)) n

theorem cleanBool_iff (x n : Nat) : cleanBool x n = true ↔ Clean x n := by
  simp only [cleanBool,allBelow_iff,Clean,Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem tables : allBelow (fun i =>
    Nat.beq (digit6 i) (s3 i 6) && (dirty6 i || cleanBool i 6) &&
      (!(dirty6 i) || !(cleanBool i 6))) 729 = true := by decide +kernel

theorem table_entry (i : Nat) (hi : i < 729) :
    digit6 i = s3 i 6 ∧ (Clean i 6 → dirty6 i = false) := by
  have e := (allBelow_iff _ _).mp tables i hi
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at e
  refine ⟨e.1.1,fun h => ?_⟩
  have c := (cleanBool_iff _ _).mpr h
  rcases e.2 with he|he
  · simpa using he
  · simp [c] at he

theorem s3_low (x u : Nat) : s3 (x % 3^u) u = s3 x u :=
  total_congr fun i hi => low_digit x i u hi

theorem mod_twice (x m : Nat) : Nat.mod (x % m) m = x % m := Nat.mod_mod _ _

theorem digit6_eq (x : Nat) : digit6 x = s3 x 6 := by
  have e := (table_entry (x%729) (Nat.mod_lt x (by decide))).1
  have he : digit6 (x%729) = digit6 x := by rw [digit6, mod_twice]; rfl
  rw [he] at e
  exact e.trans (s3_low x 6)

theorem mass_eq (x n : Nat) : mass x n = s3 x (n*6) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change digit6 (x / 729^n) + mass x n = _
    rw [digit6_eq, ih, Nat.succ_mul, s3_split, s3_low,
      Nat.mul_comm n 6, Nat.pow_mul, Nat.add_comm]

theorem w18_eq (x : Nat) : w18 x = s3 x 18 := (mass_eq x 3)
theorem w24_eq (x : Nat) : w24 x = s3 x 24 := (mass_eq x 4)
theorem w54_eq (x : Nat) : w54 x = s3 x 54 := (mass_eq x 9)
theorem w72_eq (x : Nat) : w72 x = s3 x 72 := (mass_eq x 12)
theorem w78_eq (x : Nat) : w78 x = s3 x 78 := (mass_eq x 13)
theorem w108_eq (x : Nat) : w108 x = s3 x 108 := (mass_eq x 18)

theorem dirty6_false {x : Nat} (h : Clean x 6) : dirty6 x = false := by
  have hc : Clean (x%729) 6 := by
    intro i hi
    change digit (x%3^6) i ≠ 2
    rw [low_digit x i 6 hi]
    exact h i hi
  have e := (table_entry (x%729) (Nat.mod_lt x (by decide))).2 hc
  rw [dirty6, mod_twice] at e
  exact e

theorem clean_low {x : Nat} (h : Clean x 19) (u n : Nat) (hu : u ≤ 19) :
    Clean (x%3^u) n := by
  intro i _
  by_cases hi : i < u
  · rw [low_digit x i u hi]
    exact h i (by omega)
  · have he : x%3^u < 3^i := Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [digit_zero he]
    decide

theorem clean_part {x : Nat} (u : Nat) (h : Clean x (u+6)) :
    dirty6 (x/3^u) = false := by
  apply dirty6_false
  intro i hi
  rw [digit_shift]
  exact h _ (by omega)

theorem dirty13_false {x : Nat} (h : Clean x 19) : dirty13 (x%low13) = false := by
  have a := dirty6_false (clean_low h 13 6 (by decide))
  have b := clean_part 6 (clean_low h 13 12 (by decide))
  have c := clean_part 12 (clean_low h 13 18 (by decide))
  change (dirty6 (x%3^13) || dirty6 (x%3^13 / 3^6) || dirty6 (x%3^13 / 3^12)) = false
  rw [a,b,c]
  rfl

theorem dirty19_false {x : Nat} (h : Clean x 19) :
    dirty6 (x%low19 / low13) = false := clean_part 13 (clean_low h 19 19 (by decide))

/- The only qualifying small exponents. -/
set_option maxRecDepth 8192 in
theorem small : allBelow (fun n => !(cleanBool (2^n) 19) ||
    Nat.beq n 0 || Nat.beq n 2 || Nat.beq n 8) 31 = true := by decide +kernel

theorem clean_small {n : Nat} (h : Clean (2^n) 19) (hn : n < 31) :
    n = 0 ∨ n = 2 ∨ n = 8 := by
  have e := (allBelow_iff _ _).mp small n hn
  have f := (cleanBool_iff _ _).mpr h
  simp [f, Nat.beq_eq] at e
  omega

end
end Ones
