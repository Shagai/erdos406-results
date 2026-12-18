import Cantor.Rectangle

/-! A homogeneous parallelogram has another exclusion, at twice the
short gap. The same proof allows offsets satisfying the parallelogram law. -/
noncomputable section
namespace TritCantor.Delay

variable {f g h d : Form} {X : Set Z3} {k i : ℕ} {x z : Z3}

theorem parallel (wf : Works f X) (wg : Works g X) (wh : Works h X) (wd : Works d X)
    (he : g.slope-d.slope = f.slope-h.slope)
    (ho : g.offset-d.offset = f.offset-h.offset) (hx : x ∈ X) (j : ℕ) :
    digit h f x j = digit d g x j := by
  have eq : h x+g x = f x+d x := by
    rw [sub_eq_sub_iff_add_eq_add] at he ho
    unfold Form.atPoint
    rw [add_add_add_comm,add_add_add_comm (f.slope*x),← add_mul,← add_mul,
      add_comm h.slope g.slope,he,add_comm h.offset g.offset,ho]
  have hh := congrArg (fun a => trit a j) eq
  dsimp only at hh
  rw [digit_sum (wh x hx) (wg x hx),digit_sum (wf x hx) (wd x hx)] at hh
  unfold digit
  omega

theorem mixed_fixes {u v w t : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) (ht : t ≤ 1)
    (h : (u:ℤ)-v = (w:ℤ)-t) (ne : (u:ℤ)-v ≠ 0) : v=t := by omega

theorem shifted_zero (wf : Works f X) (wg : Works g X) (wh : Works h X) (wd : Works d X)
    (hk : 0 < k) (gf : Gap g f k) (hf : Gap h f (3*k))
    (he : g.slope-d.slope = f.slope-h.slope)
    (ho : g.offset-d.offset = f.offset-h.offset)
    (hx : x ∈ X) (hz : z ∈ X) (hxz : dist x z = rad (i+2*k)) :
    digit h f x (i+3*k) = 0 := by
  have ha := below_zero wh wf hx hz hf hxz.le (show i+3*k < i+2*k+3*k by omega)
  have hb := parallel wf wg wh wd he ho hx (i+3*k)
  have hc := parallel wf wg wh wd he ho hz (i+3*k)
  have hd := digit_ne wg wf hx hz gf hxz
  rw [show i+2*k+k=i+3*k by omega] at hd
  by_contra ne
  have hz' := mixed_fixes (wh _ hx _) (wf _ hx _) (wh _ hz _) (wf _ hz _) ha ne
  have hw : digit d g x (i+3*k) = digit d g z (i+3*k) := hb.symm.trans (ha.trans hc)
  have hu := mixed_fixes (wd _ hx _) (wg _ hx _) (wd _ hz _) (wg _ hz _) hw (hb.symm.trans_ne ne)
  exact hd (by unfold digit;rw [hz',hu])

theorem extra_level (wf : Works f X) (wg : Works g X) (wh : Works h X) (wd : Works d X)
    (hk : 0 < k) (gf : Gap g f k) (hf : Gap h f (3*k))
    (he : g.slope-d.slope = f.slope-h.slope)
    (ho : g.offset-d.offset = f.offset-h.offset) : Block X (2*k) := by
  intro x y z w hx hy hz hw i hxy hxz hyw
  have a := shifted_zero wf wg wh wd hk gf hf he ho hx hz hxz
  have b := shifted_zero wf wg wh wd hk gf hf he ho hy hw hyw
  exact digit_ne wh wf hx hy hf hxy (a.trans b.symm)

theorem High.exclude (hd : High X) (wf : Works f X) (wg : Works g X)
    (wh : Works h X) (wd : Works d X) (hf : Anchored f g h)
    (ha : Admissible f d h) (hne : g.slope ≠ d.slope)
    (ho : g.offset-d.offset = f.offset-h.offset) : False := by
  obtain ⟨k,hk,gf,hf,s,hs,e⟩ := hf
  have he := hd.rectangle wf wg wh wd hk gf hf hs e ha hne
  have hb := extra_level wf wg wh wd hk gf hf he ho
  obtain ⟨t,ht,_⟩ := Erdos406Lab.Pressure.unique_distance_rate 2 (show (0:ℝ)<1 by norm_num)
  have hg := Saving.two_levels wg hk (by omega : k < 2*k) (by omega)
    (block_pair wg wf hk gf) hb ht
  exact (not_le.mpr hd) ((hg.assouad (Saving.improved_gt_one ht)).trans
    (ENNReal.ofReal_le_ofReal (Saving.improved_exponent ht).le))

end TritCantor.Delay
