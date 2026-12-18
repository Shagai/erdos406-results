import Cantor.Ratio

/-! The complement of a clean output is clean. This identifies opposite
slopes for affine upper bounds, while distinguishing them for the sharp
maximum when only ordinary distinctness is required. -/
noncomputable section
namespace TritCantor
open Finset Erdos406Lab.Pressure
open scoped Classical ENNReal

theorem all_ones_exists : ∃ z : Z3, 2*z+1 = 0 := by
  have h : ‖(2:Z3)‖ = 1 := by
    have a := norm_nat_val 2 (by decide)
    rw [padicValNat.eq_zero_of_not_dvd (by decide : ¬3 ∣ 2),rad_zero] at a
    simpa only [Nat.cast_ofNat] using a
  obtain ⟨b,hb⟩ := isUnit_iff_dvd_one.mp (PadicInt.isUnit_iff.mpr h)
  exact ⟨-b, by rw [mul_neg,← hb,neg_add_cancel]⟩

def ones : Z3 := Classical.choose all_ones_exists
theorem ones_eq : 2*ones+1 = 0 := Classical.choose_spec all_ones_exists

theorem ones_pre (n : ℕ) : 2 * pre ones n + 1 = 3^n := by
  apply Nat.eq_of_dvd_of_lt_two_mul (by omega)
  · apply Nat.dvd_of_mod_eq_zero
    have h : ((↑(2 * pre ones n + 1) : ZMod (3^n))) = 0 := by
      unfold pre
      rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_one,Nat.cast_ofNat]
      simpa only [map_add,map_mul,map_ofNat,map_one,map_zero] using
        congrArg (PadicInt.toZModPow (p:=3) n) ones_eq
    rw [← ZMod.val_natCast,h,ZMod.val_zero]
  · have := pre_lt ones n
    omega

theorem clean_reflect {x : Z3} (hx : Clean x) : Clean (ones - x) := by
  have sub (n : ℕ) : pre (ones-x) n + pre x n = pre ones n := by
    have h : pre x n ≤ pre ones n := by
      have := ones_pre n
      have := short hx n
      omega
    unfold pre at *
    rw [map_sub,ZMod.val_sub h,Nat.sub_add_cancel h]
  intro i
  have ha := sub (i+1)
  have hb := sub i
  have hc := ones_pre (i+1)
  have hd := ones_pre i
  rw [pre_succ,pre_succ] at ha
  rw [pow_succ] at hc
  by_contra h
  have he := Nat.mul_le_mul_left (3^i) (show 2 ≤ trit (ones-x) i by omega)
  have : 0 < 3^i := by positivity
  omega

theorem reflect_iff (x : Z3) : Clean (ones-x) ↔ Clean x := by
  refine ⟨fun h => ?_,clean_reflect⟩
  simpa only [sub_sub_cancel] using clean_reflect h

theorem unit_residue {x : Z3} (h : ‖x‖ = 1) :
    pre x 1 = 1 ∨ pre x 1 = 2 := by
  have hu : pre x 1 ≠ 0 := by
    intro e
    have he : pre x 1 = pre 0 1 := by simpa [pre] using e
    have hn := pre_eq.mp he
    rw [dist_zero_right,h] at hn
    exact (by norm_num [rad] : ¬ (1:ℝ) ≤ rad 1) hn
  have hb := pre_lt x 1
  norm_num at hb
  omega

theorem neg_residue {x : Z3} (h : pre x 1 = 2) : pre (-x) 1 = 1 := by
  have hn : NeZero (PadicInt.toZModPow 1 x) := by
    refine ⟨fun he => ?_⟩
    unfold pre at h
    rw [he,ZMod.val_zero] at h
    contradiction
  unfold pre at *
  rw [map_neg,ZMod.val_neg_of_ne_zero,h]
  decide


def Form.orient (f : Form) : Form :=
  if pre f.slope 1 = 1 then f else ⟨-f.slope,ones-f.offset,by rw [norm_neg,f.unit]⟩

theorem Form.orient_clean (f : Form) (x : Z3) : Clean (f.orient x) ↔ Clean (f x) := by
  unfold orient
  split
  · rfl
  · simp only [atPoint]
    rw [show -f.slope * x + (ones - f.offset) = ones - (f.slope*x + f.offset) by ring]
    exact reflect_iff _

theorem Form.orient_pre (f : Form) : pre f.orient.slope 1 = 1 := by
  unfold orient
  split
  · assumption
  · rename_i h
    exact neg_residue ((unit_residue f.unit).resolve_left h)

theorem Form.orient_sign (f : Form) :
    f.slope = f.orient.slope ∨ f.slope = -f.orient.slope := by
  unfold orient
  split <;> simp

theorem Form.orient_ne {f g : Form} (h : f.slope ≠ g.slope)
    (hn : f.slope ≠ -g.slope) : f.orient.slope ≠ g.orient.slope := by
  intro he
  have hf := f.orient_sign
  rw [he] at hf
  rcases hf with a|a <;> rcases g.orient_sign with b|b
  · exact h (a.trans b.symm)
  · exact hn (by rw [b,neg_neg,a])
  · exact hn (by rw [b,a])
  · exact h (a.trans b.symm)

theorem orient_triple (f g h : Form) : triple f.orient g.orient h.orient = triple f g h := by
  ext x
  simp only [mem_triple,Form.orient_clean]

def Distinct (f g h : Form) : Prop :=
  f.slope ≠ g.slope ∧ f.slope ≠ h.slope ∧ g.slope ≠ h.slope

theorem signed_bound {f g h : Form} (he : Distinct f g h)
    (a : f.slope ≠ -g.slope) (b : f.slope ≠ -h.slope) (c : g.slope ≠ -h.slope)
    {t : ℝ} (ht : DistanceRate 2 1 t) :
    assouadDim (triple f g h) ≤ exponent t := by
  rw [← orient_triple]
  exact three_assouad ⟨Form.orient_ne he.1 a,Form.orient_ne he.2.1 b,Form.orient_ne he.2.2 c,
    f.orient_pre,g.orient_pre,h.orient_pre⟩ ht

theorem pair_growth {X : Set Z3} {f g : Form} (hf : Works f X) (hg : Works g X)
    (hne : f.slope ≠ g.slope) (h : pre f.slope 1 = pre g.slope 1)
    {t : ℝ} (ht : DistanceRate 1 1 t) : ∃ M : ℕ, Growth X t (2^M) := by
  obtain ⟨k,hk,gap⟩ := gap_exists hne h
  refine ⟨k,many_upper hf (D:={(k:ℤ)}) (singleton_nonempty _) ?_ (by simpa using ht)⟩
  intro l hl
  obtain rfl := mem_singleton.mp hl
  exact ⟨by omega,by omega,by simpa only [Int.toNat_natCast] using block_pair hf hg hk gap⟩

theorem unrestricted_bound {f g h : Form} (he : Distinct f g h) {t : ℝ}
    (ht : DistanceRate 1 1 t) : assouadDim (triple f g h) ≤ exponent t := by
  have hf : Works f (triple f g h) := fun _ hx => hx.1
  have hg : Works g (triple f g h) := fun _ hx => hx.2.1
  have hh : Works h (triple f g h) := fun _ hx => hx.2.2
  have hpair : ∃ M : ℕ, Growth (triple f g h) t (2^M) := by
    by_cases eq : pre f.slope 1 = pre g.slope 1
    · exact pair_growth hf hg he.1 eq ht
    by_cases eq' : pre f.slope 1 = pre h.slope 1
    · exact pair_growth hf hh he.2.1 eq' ht
    have := unit_residue f.unit
    have := unit_residue g.unit
    have := unit_residue h.unit
    exact pair_growth hg hh he.2.2 (by omega) ht
  obtain ⟨_,hg⟩ := hpair
  exact hg.assouad (rate_one ht)


theorem opposite_zero {x : Z3} {f g : Form} (hf : Clean (f x)) (hg : Clean (g x))
    (a : f.offset = 0) (b : g.offset = 0) (e : f.slope = -g.slope) : x = 0 := by
  have he : f x + g x = 0 := by rw [Form.atPoint,Form.atPoint,a,b,e]; ring
  by_contra h
  obtain ⟨i,hi⟩ := level h
  have eq : pre (f x) (i+1) = pre (f 0) (i+1) := by
    have H := pre_sum hf hg (i+1)
    rw [he,show pre 0 (i+1) = 0 by simp [pre]] at H
    have u : f 0 = 0 := by rw [Form.atPoint,a,mul_zero,zero_add]
    rw [u,show pre 0 (i+1) = 0 by simp [pre]]
    omega
  have hh := pre_eq.mp eq
  rw [f.iso, hi] at hh
  exact (rad_decreasing (Nat.lt_succ_self i)).not_le hh

theorem unrestricted_hom {f g h : Form} (he : Distinct f g h) (hz : homogeneous f g h)
    {t : ℝ} (ht : DistanceRate 2 1 t) : dimH (triple f g h) ≤ exponent t := by
  by_cases e : ∀ x ∈ triple f g h, x = 0
  · have hs : (triple f g h).Subsingleton :=
      fun x hx y hy => (e x hx).trans (e y hy).symm
    rw [hs.dimH_zero]
    exact zero_le _
  push_neg at e
  obtain ⟨x,hx,hne⟩ := e
  refine (haus_pack _).trans ((pack_box _).trans ((box_assouad _).trans
    (signed_bound he ?_ ?_ ?_ ht)))
  · exact fun E => hne (opposite_zero hx.1 hx.2.1 hz.1 hz.2.1 E)
  · exact fun E => hne (opposite_zero hx.1 hx.2.2 hz.1 hz.2.2 E)
  · exact fun E => hne (opposite_zero hx.2.1 hx.2.2 hz.2.1 hz.2.2 E)

def complementForm : Form := ⟨-1,ones,by rw [norm_neg,norm_one]⟩

theorem complement_witness :
    Distinct identityForm (plusForm 1 (by decide)) complementForm ∧
    triple identityForm (plusForm 1 (by decide)) complementForm = shape (odds 1 1) := by
  have h := example_admissible (q:=1) (by decide)
  have hi : pre complementForm.slope 1 = 2 := by
    change pre (-1) 1 = 2
    unfold pre
    rw [map_neg,map_one]
    decide
  constructor
  · exact ⟨h.1,fun e => by have := h.2.2.2.1; rw [e,hi] at this; contradiction,
      fun e => by have := h.2.2.2.2.1; rw [e,hi] at this; contradiction⟩
  ext x
  have h1 : odds 1 1 = {1} := by simp [odds]
  rw [h1,mem_triple]
  have hx : Clean (complementForm x) ↔ Clean x := by
    rw [Form.atPoint,complementForm]
    simp only [neg_mul, one_mul,add_comm (-x),← sub_eq_add_neg,reflect_iff]
  rw [hx]
  simp [identityForm,plusForm,Form.atPoint,shape,and_comm,and_assoc,and_left_comm]

def fullSpectrum (P : Form → Form → Form → Prop) : Set ℝ≥0∞ :=
  {r | ∃ f g h, Distinct f g h ∧ P f g h ∧ dimH (triple f g h) = r}

theorem all_unit_maxima {s t : ℝ} (hs : DistanceRate 1 1 s) (ht : DistanceRate 2 1 t) :
    IsGreatest (fullSpectrum (fun _ _ _ => True)) (exponent s) ∧
      IsGreatest (fullSpectrum homogeneous) (exponent t) := by
  constructor
  · refine ⟨⟨_,_,_,complement_witness.1,trivial,?_⟩,?_⟩
    · rw [complement_witness.2,odd_dimension (by decide : 0 < 1) (by decide : 0 < 1) hs]
    · rintro _ ⟨f,g,h,he,_,rfl⟩
      exact (haus_pack _).trans ((pack_box _).trans ((box_assouad _).trans (unrestricted_bound he hs)))
  · obtain ⟨f,g,h,ha,hz,hb⟩ := (maximum_three ht).2.1
    refine ⟨⟨f,g,h,⟨ha.1,ha.2.1,ha.2.2.1⟩,hz,hb⟩,?_⟩
    rintro _ ⟨_,_,_,he,h0,rfl⟩
    exact unrestricted_hom he h0 ht

end TritCantor
