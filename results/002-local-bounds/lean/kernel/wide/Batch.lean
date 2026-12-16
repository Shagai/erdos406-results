import Wide.Finish

/-! Recursive partition into three choices of the next trit, with the
low label, its stride and all three children accounted for at every split. -/
namespace LocalBounds.Wide
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

def branch (d : Nat) : Data → Data
  | .nil => .nil
  | .cons p q w m xs => includeRow p (q+w*d) w m (branch d xs)

theorem branch_eq (xs : Data) :
    branch 0 xs = (split xs).zero ∧ branch 1 xs = (split xs).one ∧
    branch 2 xs = (split xs).two := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p q w m xs ih =>
    simp only [branch,ih.1,ih.2.1,ih.2.2,Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.mul_two]
    exact ⟨rfl,rfl,rfl⟩

theorem skip_or_add (p q w : Nat) (m : Masks) (xs : Data) :
    includeRow p q w m xs = if q%3 = 2 then xs else .cons p (q/3) w m xs := by
  unfold includeRow
  split
  next eq => rw [show Nat.beq (Nat.mod q 3) 2 = true from Nat.beq_eq.mpr eq]
  next ne => rw [show Nat.beq (Nat.mod q 3) 2 = false from Bool.eq_false_iff.mpr
    (fun h => ne (Nat.beq_eq.mp h))]; rfl

theorem sub_branch (d : Nat) (xs : Data) :
    (branch d xs).positions.Sublist xs.positions := by
  induction xs with
  | nil => exact .slnil
  | cons p q w m xs ih =>
    rw [branch,skip_or_add,Data.positions]
    split
    · exact .cons p ih
    · exact .cons₂ p ih

theorem branch_ok (d : Nat) {xs : Data} (ok : xs.Lawful) : (branch d xs).Lawful := by
  induction xs with
  | nil => trivial
  | cons p q w m xs ih =>
    rw [branch,skip_or_add]
    split
    · exact ih ok.2
    · exact ⟨ok.1,ih ok.2⟩

theorem branch_hit {n u t : Nat} {xs : Data} (h : Usable (n+1) u t xs) :
    Usable n (u/3) t (branch (u%3) xs) := by
  induction xs with
  | nil => contradiction
  | cons p q w m xs ih =>
    rw [branch,skip_or_add]
    rcases h with ⟨rfl,h⟩|tail
    · rw [Nat.add_comm n,show q+w*u = q+w*(u%3)+3^1*(w*(u/3)) by
        conv => lhs; rw [← Nat.mod_add_div u 3]
        grind,good_affine,Bool.and_eq_true] at h
      have ne : (q+w*(u%3))%3 ≠ 2 := by
        have g := h.1
        simp [good] at g
        exact g
      rw [if_neg ne]
      exact .inl ⟨rfl,h.2⟩
    · split
      · exact ih tail
      · exact .inr (ih tail)

def Handles (n z stride : Nat) (xs : Data) : Prop :=
  xs.Lawful → xs.Sorted → ∀ u ps, Cluster ps span 4 → ¬AllSecond ps →
    (∀ t ∈ ps, Usable (26+n) u t xs) →
    Accounted (z+stride*(u%3^n)) (u/3^n) ps

theorem combine {n z stride : Nat} {xs : Data}
    (h₀ : Handles n z (3*stride) (split xs).zero)
    (h₁ : Handles n (z+stride) (3*stride) (split xs).one)
    (h₂ : Handles n (z+(stride+stride)) (3*stride) (split xs).two) :
    Handles (n+1) z stride xs := by
  intro ok ord u ps cl fst live
  have h : Handles n (z+stride*(u%3)) (3*stride) (branch (u%3) xs) := by
    obtain ⟨eq₀,eq₁,eq₂⟩ := branch_eq xs
    rcases (show u%3 = 0 ∨ u%3 = 1 ∨ u%3 = 2 by omega) with d|d|d
    · rwa [d,eq₀,Nat.mul_zero,Nat.add_zero]
    · rwa [d,eq₁,Nat.mul_one]
    · rwa [d,eq₂,Nat.mul_two]
  have acc := h (branch_ok _ ok) (List.Pairwise.sublist (sub_branch _ _) ord)
    (u/3) ps cl fst (fun t ht => branch_hit (live t ht))
  rw [Nat.pow_succ',Nat.mod_mul,← Nat.div_div_eq_div_mul,
    Nat.mul_add,← Nat.add_assoc, ← Nat.mul_assoc stride 3,Nat.mul_comm stride 3]
  exact acc

theorem batch_sound {n z stride : Nat} {xs : Data} {codes : List Nat}
    (h : batch n z stride xs codes = true) : Handles n z stride xs := by
  induction n generalizing z stride xs codes with
  | zero =>
    intro ok ord u ps cl fst live
    simp only [Nat.pow_zero,Nat.mod_one,Nat.mul_zero,Nat.add_zero,Nat.div_one]
    exact test_sound (code:=codes.headD 0) ok ord cl fst live h
  | succ n ih =>
    change (batch n z (3*stride) (split xs).zero codes &&
      batch n (z+stride) (3*stride) (split xs).one (codes.drop (3^n)) &&
      batch n (z+(stride+stride)) (3*stride) (split xs).two (codes.drop (3^n+3^n))) = true at h
    simp only [Bool.and_eq_true] at h
    exact combine (ih h.1.1) (ih h.1.2) (ih h.2)

end
end LocalBounds.Wide
