import Cantor.Orientation

/-! A gap below the maximum unless the slopes satisfy an exact signed
equality. Apply the arithmetic obstruction even with arbitrary offsets. -/
noncomputable section
namespace TritCantor.Delay
open Erdos406Lab.Pressure
open scoped ENNReal

variable {f g h : Form} {k l r a b c : ℕ} {t : ℝ}

theorem triangular (fg : Gap f g k) (fh : Gap f h l) (gh : Gap g h r) :
    min l r ≤ k := by
  apply rad_decreasing.le_iff_le.mp
  have he : dist f.slope g.slope ≤ max (dist f.slope h.slope) (dist g.slope h.slope) := by
    simp only [dist_eq_norm]
    rw [← sub_sub_sub_cancel_right f.slope g.slope h.slope,sub_eq_add_neg (f.slope-h.slope)]
    exact (PadicInt.nonarchimedean _ _).trans (by rw [norm_neg])
  rw [fg,fh,gh] at he
  rcases le_total l r with e|e
  · rwa [min_eq_left e,← max_eq_left (rad_decreasing.antitone e)]
  rwa [min_eq_right e,← max_eq_right (rad_decreasing.antitone e)]

theorem system_exists (hk : 0 < k) (hl : 0 < l) (hr : 0 < r)
    (fg : Gap f g k) (fh : Gap f h l) (gh : Gap g h r)
    (he : max k (max l r) = 3*min k (min l r)) (hn : ¬ Possible f g h) :
    ∃ D : Sys, Valid D (triple f g h) := by
  have wf : Works f (triple f g h) := fun _ hx => hx.1
  have wg : Works g (triple f g h) := fun _ hx => hx.2.1
  have wh : Works h (triple f g h) := fun _ hx => hx.2.2
  have := triangular fg fh gh
  have := triangular fh fg (gap_rev gh)
  have := triangular gh (gap_rev fg) (gap_rev fh)
  have cases : (l=3*k ∧ r=k) ∨ (r=3*k ∧ l=k) ∨ (k=3*l ∧ r=l) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact choose_base wf wg wh hk (gap_rev fg) gh (gap_rev fh)
      (fun e => hn (Or.inl e))
  · exact choose_base wg wf wh hk fg fh (gap_rev gh)
      (fun e => hn (Or.inr (Or.inl e)))
  exact choose_base wf wh wg hl (gap_rev fh) (gap_rev gh) (gap_rev fg)
    (fun e => hn (Or.inr (Or.inr e)))

theorem gap_theorem (ha : Admissible f g h) (hn : ¬ Possible f g h)
    (ht : DistanceRate 2 1 t) :
    ∃ C : ℝ, Growth (triple f g h) (Saving.improved t) C := by
  obtain ⟨fg,fh,gh,hf,hg,hh⟩ := ha
  obtain ⟨k,hk,bk⟩ := gap_exists fg (hf.trans hg.symm)
  obtain ⟨l,hl,bl⟩ := gap_exists fh (hf.trans hh.symm)
  obtain ⟨r,hr,br⟩ := gap_exists gh (hg.trans hh.symm)
  by_cases e : max k (max l r) = 3*min k (min l r)
  · obtain ⟨D,v⟩ := system_exists hk hl hr bk bl br e hn
    exact ⟨_,v.growth ht⟩
  exact ⟨_,Saving.triple_strict hk hl hr bk bl br e ht⟩

theorem isolation (ha : Admissible f g h)
    (hd : ENNReal.ofReal (37618/100000) < assouadDim (triple f g h)) :
    Possible f g h := by
  by_contra hn
  obtain ⟨t,ht,_⟩ := unique_distance_rate 2 (show (0:ℝ)<1 by norm_num)
  obtain ⟨_,hg⟩ := gap_theorem ha hn ht
  exact hd.not_le ((hg.assouad (Saving.improved_gt_one ht)).trans
    (ENNReal.ofReal_le_ofReal (Saving.improved_exponent ht).le))

end TritCantor.Delay
