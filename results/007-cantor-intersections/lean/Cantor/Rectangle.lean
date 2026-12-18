import Cantor.AllStarts

/-! In a large-dimensional system all gap levels are tightly constrained.
If four slopes occur they must form a parallelogram. -/
noncomputable section
namespace TritCantor.Delay
open Erdos406Lab.Pressure Finset

def High (X : Set Z3) := ENNReal.ofReal (37618/100000) < assouadDim X

variable {f g h d : Form} {X Y : Set Z3} {i k l : ℕ}

theorem growth_sub {t C : ℝ} (hg : Growth Y t C) (hs : X ⊆ Y) : Growth X t C := by
  refine ⟨hg.1,fun m p n => le_trans ?_ (hg.2 m p n)⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro a ha
  obtain ⟨x,⟨hx,hp⟩,h⟩ := mem_boxes.mp ha
  exact mem_boxes.mpr ⟨x,⟨hs hx,hp⟩,h⟩

theorem mono_assouad (hs : X ⊆ Y) : assouadDim X ≤ assouadDim Y := by
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun h => ?_
  obtain ⟨C,hg⟩ := h
  exact (growth_sub hg hs).assouad ht

theorem High.three (hd : High X) (wf : Works f X) (wg : Works g X) (wh : Works h X)
    (ha : Admissible f g h) : Possible f g h :=
  isolation ha (lt_of_lt_of_le hd
    (mono_assouad (fun x hx => ⟨wf x hx,wg x hx,wh x hx⟩)))

theorem High.no_equal (hd : High X) (wf : Works f X) (wg : Works g X) (wh : Works h X)
    (hk : 0 < k) (fg : Gap f g k) (fh : Gap f h k) (gh : Gap g h k) : False := by
  obtain ⟨t,ht,_⟩ := unique_distance_rate 2 (show (0:ℝ)<1 by norm_num)
  have hg := Saving.triple_strict hk hk hk fg fh gh (by omega) ht
  have hs : X ⊆ triple f g h := fun x hx => ⟨wf x hx,wg x hx,wh x hx⟩
  exact (not_le.mpr hd) (((growth_sub hg hs).assouad
    (Saving.improved_gt_one ht)).trans (ENNReal.ofReal_le_ofReal (Saving.improved_exponent ht).le))

theorem gap_unique (a : Gap f g k) (b : Gap f g i) : k = i :=
  rad_decreasing.injective ((Eq.symm a).trans b)

theorem cross_gap (a : Gap f g k) (b : Gap f h l) (hl : k < l) : Gap g h k := by
  have ne : g.slope ≠ h.slope := by
    intro h
    exact hl.ne (rad_decreasing.injective ((Eq.symm a).trans ((congrArg _ h).trans b)))
  obtain ⟨r,hr⟩ := level ne
  have h₁ := triangular a b (show Gap g h r from hr)
  have h₂ := triangular (show Gap g h r from hr) (gap_rev a) (gap_rev b)
  exact hr.trans (congrArg rad (by omega))

theorem High.no_wider (hd : High X) (wf : Works f X) (wg : Works g X)
    (wh : Works h X) (wd : Works d X)
    (hk : 0 < k) (gf : Gap g f k) (b : Gap h d i) (hi : 3*k < i) : False :=
  (not_le.mpr hd) (Saving.gap_dimension wg wf wh wd hk (by omega) hi.ne' gf b)

theorem High.more (hd : High X) (wf : Works f X) (wg : Works g X)
    (wh : Works h X) (wd : Works d X)
    (hk : 0 < k) (gf : Gap g f k) (hf : Gap h f (3*k))
    (ha : Admissible f d h) : Aligned f d h := by
  rcases hd.three wf wd wh ha with ok|(⟨i,hi,fd,hd',_⟩|⟨i,hi,fh,df,_⟩)|
      (⟨i,hi,hf',df,_⟩|⟨i,hi,hj,fd,_⟩)
  · exact ok
  · have he := gap_unique (cross_gap (gap_rev fd) (gap_rev hd') (by omega)) (gap_rev hf)
    exact (hd.no_wider wf wg wh wd hk gf hd' (by omega)).elim
  · have he := gap_unique fh (gap_rev hf)
    exact (hd.no_wider wf wg wd wh hk gf df (by omega)).elim
  · have he := gap_unique hf' hf
    exact (hd.no_wider wf wg wd wf hk gf df (by omega)).elim
  · have he := gap_unique (cross_gap (gap_rev hj) (gap_rev fd) (by omega)) hf
    exact (hd.no_wider wf wg wf wd hk gf fd (by omega)).elim


theorem High.near (hd : High X) (wf : Works f X) (wg : Works g X) (wd : Works d X)
    (hk : 0 < k) (gf : Gap g f k) (df : Gap d f k) : ‖g.slope-d.slope‖ < rad k := by
  have he := sub_small ((dist_eq_norm _ _).symm.trans (show dist g.slope f.slope = _ from gf)).le
    ((dist_eq_norm _ _).symm.trans (show dist d.slope f.slope = _ from df)).le
  rw [sub_sub_sub_cancel_right] at he
  exact he.lt_of_ne (fun e =>
    hd.no_equal wf wg wd hk (gap_rev gf) (gap_rev df) ((dist_eq_norm _ _).trans e))

theorem scaled_eq {u w z : Z3} {s t : ℤ} (k : ℕ)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hz : ‖z‖ = rad (3*k)) (hu : 3^(2*k)*u = s*z)
    (hw : 3^(2*k)*w = t*z) (he : ‖u-w‖ < rad k) : u = w := by
  have hle : ‖((s-t:ℤ):Z3)*z‖ < rad (3*k) := by
    rw [Int.cast_sub,sub_mul,← hu,← hw,← mul_sub,PadicInt.norm_mul,three_norm,
       show 3*k=2*k+k by omega,rad_add]
    exact mul_lt_mul_of_pos_left he (rad_pos _)
  have hnorm : ‖(2:Z3)‖ = 1 := by
    have h := norm_nat_val 2 (by decide)
    rw [padicValNat.eq_zero_of_not_dvd (by decide : ¬3 ∣ (2:ℕ)),rad_zero] at h
    simpa using h
  have eq : s=t := by
    by_contra h
    rw [PadicInt.norm_mul,hz] at hle
    have hc : ‖((s-t:ℤ):Z3)‖ = 1 := by
      rcases (show s-t=2 ∨ s-t= -2 by omega) with e|e <;> rw [e] <;> simpa
    rw [hc,one_mul] at hle
    exact lt_irrefl _ hle
  rw [← eq] at hw
  exact mul_left_cancel₀ (show (3:Z3)^(2*k) ≠ 0 by norm_num)
    (hu.trans hw.symm)

theorem High.rectangle (hd : High X) (wf : Works f X) (wg : Works g X) (wh : Works h X)
    (wd : Works d X) (hk : 0 < k) (gf : Gap g f k) (hf : Gap h f (3*k))
    {s : ℤ} (hs : s=1 ∨ s= -1) (e : residual f g h k s = 0)
    (ha : Admissible f d h) (ne : g.slope ≠ d.slope) :
    g.slope-d.slope = f.slope-h.slope := by
  have hu : 3^(2*k)*(g.slope-f.slope) =
      (s:Z3)*(h.slope-f.slope) := sub_eq_zero.mp e
  have hz : ‖h.slope-f.slope‖ = rad (3*k) := (dist_eq_norm _ _).symm.trans hf
  rcases hd.more wf wg wh wd hk gf hf ha with ⟨l,_,df,hf',t,ht,eq⟩|⟨l,_,dh,fh,t,ht,eq⟩
  · have hkl : l=k := by have := gap_unique hf' hf;omega
    subst l
    have he := hd.near wf wg wd hk gf df
    have heq := scaled_eq k hs ht hz hu (sub_eq_zero.mp eq)
      (by rw [sub_sub_sub_cancel_right];exact he)
    exact (ne (sub_left_inj.mp heq)).elim
  have hkl : l=k := by have := gap_unique fh (gap_rev hf);omega
  subst l
  have df := cross_gap (gap_rev dh) hf (by omega)
  have he := hd.near wf wg wd hk gf df
  have hm : ‖g.slope-f.slope-(d.slope-h.slope)‖ < rad k := by
    rw [sub_sub_sub_comm]
    have hl : ‖f.slope-h.slope‖ < rad k := by
      rw [norm_sub_rev,hz]
      exact rad_decreasing (by omega)
    exact sub_lt he hl
  have hu' : (3:Z3)^(2*k)*(d.slope-h.slope) = ((-t:ℤ):Z3)*(h.slope-f.slope) := by
    rw [Int.cast_neg,neg_mul,← mul_neg,neg_sub]
    exact sub_eq_zero.mp eq
  exact sub_eq_sub_iff_sub_eq_sub.mpr (scaled_eq k hs (by omega) hz hu hu' hm)

end TritCantor.Delay
