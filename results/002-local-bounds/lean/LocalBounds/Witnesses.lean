import LocalBounds.Windows

/-!
The five ordinary-power witnesses use actual exponents of two. The proposed
next digits are checked too. All five checks are by kernel computation.
-/
namespace LocalBounds

def sample (l n : Nat) := mpow (3^(l+1)) 2 n

def Witness (w l c a : Nat) (steps following : List Nat) : Prop :=
  steps.length = c ∧ steps.Nodup ∧
  (steps.all fun t => decide (t < w) && good l (sample l (a+t))) = true ∧
  (steps.map fun t => sample l (a+t) / 3^l) = following

theorem witness_small :
    Witness 50001 62 4 161975149183754209852629643572
      [0,32646,32648,32654] [2,0,1,1] := by
  unfold Witness
  decide +kernel

theorem witness_short :
    Witness 250001 84 4 4777627949918779786406813661978952504466
      [0,104590,104592,104598] [0,1,2,0] := by
  unfold Witness
  decide +kernel

theorem witness_three : Witness 50001 85 3 0 [0,2,8] [0,0,0] := by
  unfold Witness
  decide +kernel

theorem witness_five :
    Witness 9565939 62 5 161843908573519797748185541826
      [0,2708290,7089480,7416574,9028782] [1,0,2,1,2] := by
  unfold Witness
  decide +kernel

theorem witness_four :
    Witness 9565939 101 4 305931248246440607372411865085386172260870933474
      [0,2,8759778,8759780] [1,2,0,0] := by
  unfold Witness
  decide +kernel

/-- The adjacent digit here is the digit of the ordinary power, not of a
different lift of the same suffix. -/
theorem sample_next (l n : Nat) : sample l n / 3^l = 2^n / 3^l % 3 := by
  rw [sample, mpow_eq, Nat.pow_succ, Nat.mod_mul_right_div_self]

theorem sample_good (l n : Nat) : good l (sample l n) = good l (2^n) := by
  rw [sample, mpow_eq]
  exact good_congr (Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (Nat.le_succ l)))

def Frequent (W L c : Nat) : Prop := ∀ A : Nat, ∃ a ≥ A, c ≤ count 1 a W L

theorem witness_frequent {w l c s W L : Nat} {steps following : List Nat}
    (ex : Witness w l c s steps following) (hw : w ≤ W) (hl : L ≤ l) :
    Frequent W L c := by
  obtain ⟨size,nd,check,_⟩ := ex
  intro A
  let d := 2*(3^l*A)
  have big : A ≤ d+s := by
    have := Nat.le_mul_of_pos_left A (Nat.pow_pos (by decide : 0 < 3) (n:=l))
    unfold d; omega
  refine ⟨d+s, big, ?_⟩
  rw [← size, ← List.length_map (f := (d+s+·))]
  apply subset_size (offsets_size nd)
  intro n hn
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hn
  have h := List.all_eq_true.mp check t ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, sample_good] at h
  apply mem_hits.mpr
  refine ⟨by omega, ?_⟩
  rw [Nat.one_mul, Nat.add_assoc d]
  apply good_drop hl
  rw [good_congr (recurring l A (s+t))]
  exact h.2

/-- Every smaller precision admits more hits, at arbitrarily late starts.
These lower bounds require no coverage or upper-bound computation. -/
theorem minimal_small {W L : Nat} (hw : 50001 ≤ W) (hl : L < 63) :
    Frequent W L 4 :=
  witness_frequent witness_small hw (by omega)

theorem minimal_short {W L : Nat} (hw : 250001 ≤ W) (hl : L < 85) :
    Frequent W L 4 :=
  witness_frequent witness_short hw (by omega)

theorem minimal_long {W L : Nat} (hw : 9565939 ≤ W) (hl : L < 63) :
    Frequent W L 5 :=
  witness_frequent witness_five hw (by omega)

theorem long_lower {W L : Nat} (hw : 9565939 ≤ W) (hl : L ≤ 101) :
    Frequent W L 4 :=
  witness_frequent witness_four hw hl

end LocalBounds
