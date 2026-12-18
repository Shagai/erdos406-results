import Cantor.Component

/-! An effective orbit bound for the known exponent pattern (0,2,8). -/
noncomputable section
namespace TritCantor.Blocks
open Finset Orbit Real
open scoped Classical

variable {x : Z3} {e f B N n : ℕ} {t : ℝ}

theorem visit (x : Z3) (e : ℕ) :
    atTime x e ∈ X ↔ Clean (atTime x e) ∧ Clean (atTime x (e+2)) ∧ Clean (atTime x (e+8)) := by
  rw [show atTime x (e+2) = 4*atTime x e by simpa using step4 x e 1,
    show atTime x (e+8) = 256*atTime x e by
      have h := step4 x e 4
      norm_num at h
      exact h]
  rfl

theorem residue (hx : x ≠ 0) (h : atTime x e ∈ X) :
    pre (atTime x e) (x.valuation.toNat+6) = 3^x.valuation.toNat := by
  let r := x.valuation.toNat
  have hp : pre (atTime x e) (r+1) = 3^r := start_prefix hx h.1
  have hz : pre (atTime x e) r = 0 := by
    have he : dist (atTime x e) 0 = rad r := by rw [dist_zero_right,size,norm_scale hx]
    exact (pre_eq.mpr he.le).trans (by simp [pre])
  obtain ⟨y,hy,he⟩ := tail r h
  rw [hz,Nat.cast_zero,zero_add] at he
  have h₀ (n) : pre (atTime x e) (r+n) = 3^r*pre y n := by
    rw [he]
    simpa using join_pre (a:=0) (d:=r) (by positivity) y n
  have hy' : pre y 1 = 1 := by
    rw [h₀ 1] at hp
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^r) (hp.trans (Nat.mul_one _).symm)
  rw [h₀ 6,forced hy hy',Nat.mul_one]

theorem spacing (hx : x ≠ 0) (he : atTime x e ∈ X) (hf : atTime x f ∈ X) :
    486 ∣ f-e := by
  by_cases hlt : e < f
  · let d := (f-e)/2
    have h : f-e = 2*d := Orbit.even (u:=f-e) hx he.1 (by
      rw [Nat.add_sub_of_le hlt.le]
      exact hf.1)
    have hd : 0 < d := by omega
    have hu := pre_eq.mp ((residue hx he).trans (residue hx hf).symm)
    rw [show f=e+2*d by omega,step4,dist_eq_norm,
      show atTime x e - 4^d*atTime x e = (1-4^d)*atTime x e by ring,
      PadicInt.norm_mul,size,norm_scale hx,mul_comm,← dist_eq_norm,rad_add] at hu
    have hw := le_of_mul_le_mul_left hu (rad_pos _)
    have hdist := four_dist hd
    rw [pow_zero,Nat.sub_zero] at hdist
    rw [hdist,rad_decreasing.le_iff_le] at hw
    have hdiv : 3^5 ∣ d := (padicValNat_dvd_iff 5 d).mpr (.inr (by omega))
    rw [h]
    exact Nat.mul_dvd_mul_left 2 hdiv
  simp [Nat.sub_eq_zero_of_le (le_of_not_gt hlt)]

theorem exact_count (hx : x ≠ 0) (hlen : N ≤ 2*3^n) :
    (indices x B N 2 8).card ≤ F (n-5) := by
  let r := x.valuation.toNat
  let k := 5+(n-5)
  have hl : N ≤ 2*3^k := hlen.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)))
  have inj' := Orbit.inj (u:=2) (v:=8) (B:=B) hx hl
  rw [show x.valuation.toNat+1+k = r+6+(n-5) by dsimp [k,r]; omega] at inj'
  refine le_trans ?_ (below (3^r) (r+6) (n-5))
  apply card_le_card_of_injOn _ _ inj'
  intro e he
  have h := (visit x e).mpr (mem_filter.mp he).2
  exact mem_boxes.mpr ⟨_,⟨h,residue hx h⟩,rfl⟩

theorem scales (ht : Rate t) (hx : x ≠ 0) (hlen : N ≤ 2*3^n) :
    ((indices x B N 2 8).card : ℝ) ≤ t^n := by
  refine le_trans (Nat.cast_le.mpr (exact_count hx hlen)) ?_
  by_cases hn : 5 ≤ n
  · simpa [Nat.sub_add_cancel hn] using (bounds ht (n-5)).2
  rw [show n-5=0 by omega,base,Nat.cast_one]
  simpa using pow_le_pow_right ht.1.le (Nat.zero_le n)

/-- One extra scale absorbs all rounding loss. -/
theorem absorb (ht : Rate t) (n : ℕ) : (F (n-4):ℝ) ≤ t^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 5
    · rw [show n-4=0 by omega,base,Nat.cast_one]
      simpa using pow_le_pow_right ht.1.le (Nat.zero_le n)
    by_cases he : n = 5
    · subst n
      have h := pow_le_pow_left (by norm_num : (0:ℝ) ≤ 1285199033245349/10^15) (root ht).1.le 5
      rw [show 5-4=0+1 by rfl,recurrence,show 0-5=0 by rfl,base]
      norm_num at h ⊢
      linarith
    have h₁ := ih (n-1) (by omega)
    have h₂ := ih (n-6) (by omega)
    have hr : t^(n-1)+t^(n-6)=t^n := by
      have h₀ := congrArg (fun a : ℝ => t^(n-6)*a) ht.2
      dsimp at h₀
      rw [show n-1=n-6+5 by omega,pow_add,
        show t^n=t^(n-6)*t^5*t by rw [← pow_add,← pow_succ,
          show n-6+5+1=n by omega]]
      linarith only [h₀]
    rw [show n-4=n-1-4+1 by omega,recurrence,Nat.cast_add,show n-1-4-5=n-6-4 by omega,← hr]
    exact add_le_add h₁ h₂

theorem rounded (hx : x ≠ 0) (B N : ℕ) (hn : 0 < N) :
    ((indices x B N 2 8).card : ℝ) ≤
      (((N+1)/2 : ℕ) : ℝ) ^ ((228391397608:ℝ)/10^12) := by
  obtain ⟨t,h,_⟩ := rate
  let m := (N+1)/2
  let k := Nat.log 3 m
  have hp : 1 ≤ m := by dsimp [m]; omega
  have h₁ : (3:ℝ)^k ≤ m := by exact_mod_cast Nat.pow_log_le_self 3 (show m ≠ 0 by omega)
  have h₂ : m < 3^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) m
  have hl : N ≤ 2*3^(k+1) := by dsimp [m] at h₂; omega
  have eq : ((3:ℝ)^k)^(logb 3 t) = t^k := by
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3),mul_comm,rpow_mul_natCast (by norm_num),
      rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans h.1)]
  have he : t^k ≤ (m:ℝ)^((228391397608:ℝ)/10^12) := by
    rw [← eq]
    exact (rpow_le_rpow (by positivity) h₁ (logb_pos (by norm_num) h.1).le).trans
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (exponent_bracket h).2.le)
  refine le_trans (Nat.cast_le.mpr (exact_count hx hl)) ?_
  rw [show k+1-5=k-4 by omega]
  exact (absorb h k).trans he

theorem ordinary (e : ℕ) : Clean (atTime 1 e) ↔ hit e := by
  rw [hit,← digit_bridge,Nat.cast_pow,Nat.cast_ofNat,atTime,mul_one]

theorem multiple (he : hit e) (hf : hit (e+2)) (hg : hit (e+8)) : 486 ∣ e := by
  have h₀ : atTime 1 0 ∈ X := by simpa [atTime] using (one _).mpr contains_zero
  have h : atTime 1 e ∈ X :=
    (visit _ _).mpr ⟨(ordinary _).mpr he,(ordinary _).mpr hf,(ordinary _).mpr hg⟩
  simpa using spacing one_ne_zero h₀ h

theorem explicit (B N : ℕ) (hn : 0 < N) :
    ((starts B N 2 8).card : ℝ) ≤
      (((N+1)/2 : ℕ) : ℝ) ^ ((228391397608:ℝ)/10^12) := by
  have h := rounded (x:=1) one_ne_zero B N hn
  simpa only [indices,ordinary,starts] using h

end TritCantor.Blocks
