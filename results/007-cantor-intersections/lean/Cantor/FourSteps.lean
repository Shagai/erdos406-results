import Cantor.FourWeights

/-! Summing endpoint weights over one or two children. -/
noncomputable section
namespace TritCantor.Paired
open Finset

variable {X : Set Z3} {f : Form} {a b r l s i : ℕ}
  {S T L R : Finset Z3}

def terminal (a b : ℕ) (S : Finset Z3) (i : ℕ) : ℕ :=
  next (live S (i+a)) (live S (i+b)) (live S (i+(a+b)))

theorem moved (ha : 0 < a) (hb : a < b) (h : T ⊆ S) (i) :
    weight a b T (i+1) ≤ rest a b S i * terminal a b T i := by
  rw [finish ha hb]
  exact mul_le_mul_of_nonneg_right (rest_mono h a b i) (Nat.cast_nonneg _)

theorem one_step (ha : 0 < a) (hb : a < b) (h : T ⊆ S) (i) :
    weight a b T (i+1) ≤ 357/250 * weight a b S i := by
  have e : 250 * terminal a b T i ≤ 357 * old (live S i) (live S (i+a)) (live S (i+b)) :=
    single _ _ _ _ _ _ (available h) (available h)
  have e' : 250 * (terminal a b T i : ℝ) ≤
      357 * (old (live S i) (live S (i+a)) (live S (i+b)) : ℝ) := by exact_mod_cast e
  refine le_trans (moved ha hb h i) ?_
  rw [start ha hb, mul_left_comm (357/250 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [e']) (rest_pos _ _ _ _)

theorem two_step (ha : 0 < a) (hb : a < b)
    (br : Block X r) (bl : Block X (a+b)) (cs : Coupled X (a+b) s)
    (order : r=a ∧ s=b ∨ r=b ∧ s=a)
    (hs : ↑S ⊆ X) (hl : L ⊆ S) (hr : R ⊆ S) (cross : Cross L R i)
    (fork : live S i = true) :
    weight a b L (i+1) + weight a b R (i+1) ≤ 357/250 * weight a b S i := by
  have lu : ↑L ⊆ X := fun _ h => hs (hl h)
  have ru : ↑R ⊆ X := fun _ h => hs (hr h)
  have e : 250 * (terminal a b L i + terminal a b R i) ≤
      357 * old (live S i) (live S (i+a)) (live S (i+b)) := by
    rw [fork]
    refine double _ _ _ _ _ _ _ _ (available hl) (available hl) (available hr) (available hr)
      (no_both bl lu ru cross) ?_
    rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨no_both br lu ru cross,cs lu ru cross,cs ru lu cross.rev⟩
    · exact .inr ⟨no_both br lu ru cross,cs lu ru cross,cs ru lu cross.rev⟩
  have e' : 250 * ((terminal a b L i : ℝ) + terminal a b R i) ≤
      357 * (old (live S i) (live S (i+a)) (live S (i+b)) : ℝ) := by exact_mod_cast e
  refine le_trans (add_le_add (moved ha hb hl i) (moved ha hb hr i)) ?_
  rw [← mul_add,start ha hb,mul_left_comm (357/250 : ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [e']) (rest_pos _ _ _ _)

theorem distinct_growth (wf : Works f X) (ha : 0 < a) (hb : a < b)
    (br : Block X r) (bl : Block X (a+b)) (cs : Coupled X (a+b) s)
    (order : r=a ∧ s=b ∨ r=b ∧ s=a) :
    Growth X (357/250) ((1000:ℝ)^a*1000^(b-a)*1000^a*1000^b*1000^a) :=
  weight_growth wf (by norm_num) (by positivity) (weight a b) (bounds a b)
    (fun _ _ _ h => one_step ha hb h _)
    (fun _ _ _ _ => two_step ha hb br bl cs order)

end TritCantor.Paired
