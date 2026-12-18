import Cantor.Combined

/-! The obstruction to a strict improvement is an exact relation between
the three slopes. Choosing the order of the closest pair resolves the tie. -/
noncomputable section
namespace TritCantor.Delay
open Erdos406Lab.Pressure

variable {x y : Z3} {i k : ℕ} {X : Set Z3} {f g h : Form}

theorem unit_digit (hx : ‖x‖ = rad i) :
    ∃ a : ℤ, (a=1 ∨ a=2) ∧ Lead x i a := by
  have h : pre x i = 0 := by
    have h := pre_eq.mpr (show dist x 0 ≤ rad i by rw [dist_zero_right,hx])
    simpa [pre] using h
  have he := pre_succ x i
  rw [h,add_zero] at he
  have ht : trit x i < 3 := by
    have hh := pre_lt x (i+1)
    rw [he,pow_succ] at hh
    exact lt_of_mul_lt_mul_left hh (by positivity)
  have hl : Lead x i (trit x i : ℤ) := by
    have ha := approx x (i+1)
    rw [he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ha
    rw [Lead,Int.cast_natCast]
    exact ha.trans_lt (rad_decreasing (by omega))
  have hn := hl.zero_iff
  rw [hx] at hn
  exact ⟨_,by have := mt hn.mpr (lt_irrefl _);omega,hl⟩

theorem cancel_sign (hx : ‖x‖ = rad i) (hy : ‖y‖ = rad i) :
    ‖x-y‖ < rad i ∨ ‖x+y‖ < rad i := by
  obtain ⟨a,ha,h₁⟩ := unit_digit hx
  obtain ⟨b,hb,h₂⟩ := unit_digit hy
  rw [(h₁.sub h₂).zero_iff,(h₁.add h₂).zero_iff]
  omega

def Anchored (f g h : Form) := ∃ k : ℕ, 0 < k ∧ Gap g f k ∧ Gap h f (3*k) ∧
  ∃ s : ℤ, (s=1 ∨ s= -1) ∧ residual f g h k s = 0

def Aligned (f g h : Form) := Anchored f g h ∨ Anchored h g f
def Possible (f g h : Form) := Aligned f g h ∨ Aligned g f h ∨ Aligned f h g

theorem gap_rev (h : Gap f g k) : Gap g f k := (dist_comm _ _).trans h

theorem from_order (wf : Works f X) (wg : Works g X) (wh : Works h X)
    (hk : 0 < k) (gf : Gap g f k) (hf : Gap h f (3*k)) {s : ℤ}
    (hs : s=1 ∨ s= -1) (hne : residual f g h k s ≠ 0)
    (hu : ‖residual f g h k s‖ < rad (3*k))
    (ht : ‖residual f g h k s‖ = rad (5*k) →
      ‖residual f g h k s + 3^(2*k)*(h.slope-f.slope)‖ < rad (5*k)) :
    ∃ D : Sys, Valid D X := by
  let j := (residual f g h k s).valuation.toNat
  have he : ‖residual f g h k s‖ = rad j := norm_scale hne
  have hj : 3*k < j := rad_decreasing.lt_iff_lt.mp (he.symm.trans_lt hu)
  let m := j-3*k
  have hm : 0 < m := Nat.sub_pos_of_lt hj
  have hm' : m+3*k = j := Nat.sub_add_cancel hj.le
  refine ⟨⟨f,g,h,k,s,m⟩,wf,wg,wh,hk,gf,hf,hs,hm,?_,?_⟩
  · exact he.trans (congrArg rad hm'.symm)
  change m = 2*k → ‖residual f g h k s+3^(2*k)*(h.slope-f.slope)‖ < rad (m+3*k)
  intro h
  rw [show m+3*k=5*k by omega]
  exact ht (he.trans (congrArg rad (by omega)))

theorem choose_base (wf : Works f X) (wg : Works g X) (wh : Works h X)
    (hk : 0 < k) (gf : Gap g f k) (gh : Gap g h k) (hf : Gap h f (3*k))
    (hn : ¬ Aligned f g h) : ∃ D : Sys, Valid D X := by
  have hx : ‖(3:Z3)^(2*k)*(g.slope-f.slope)‖ = rad (3*k) := by
    rw [PadicInt.norm_mul,three_norm,← dist_eq_norm,gf,← rad_add,show 2*k+k=3*k by omega]
  have hy : ‖h.slope-f.slope‖ = rad (3*k) := (dist_eq_norm _ _).symm.trans hf
  have hh : ‖(3:Z3)^(2*k)*(h.slope-f.slope)‖ = rad (5*k) := by
    rw [PadicInt.norm_mul,three_norm,hy,← rad_add,show 2*k+3*k=5*k by omega]
  have hs : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ ‖residual f g h k s‖ < rad (3*k) := by
    rcases cancel_sign hx hy with t|t
    · exact ⟨1,Or.inl rfl,by simpa [residual] using t⟩
    exact ⟨-1,Or.inr rfl,by simpa only [residual,Int.cast_neg,Int.cast_one,neg_mul,one_mul,sub_neg_eq_add] using t⟩
  obtain ⟨s,hs,hu⟩ := hs
  have he : residual f g h k s ≠ 0 :=
    fun e => hn (Or.inl ⟨k,hk,gf,hf,s,hs,e⟩)
  by_cases ht : ‖residual f g h k s - 3^(2*k)*(h.slope-f.slope)‖ < rad (5*k)
  · have hswap : residual h g f k (-s) =
        residual f g h k s - 3^(2*k)*(h.slope-f.slope) := by
      simp only [residual,Int.cast_neg];ring
    have hs' : -s=1 ∨ -s= -1 := by omega
    have he' : residual h g f k (-s) ≠ 0 :=
      fun e => hn (Or.inr ⟨k,hk,gh,gap_rev hf,-s,hs',e⟩)
    rw [← hswap] at ht
    exact from_order wh wg wf hk gh (gap_rev hf) hs' he'
      (ht.trans (rad_decreasing (by omega))) (fun e => False.elim (ht.ne e))
  exact from_order wf wg wh hk gf hf hs he hu (fun e => (cancel_sign e hh).resolve_left ht)

end TritCantor.Delay
