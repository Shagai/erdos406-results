import Cantor.Correlations

/-! The mass of every admissible padded word equals one. -/
noncomputable section
namespace TritCantor.Extra
open Finset Erdos406Lab.Pressure

variable {A D : Finset ℤ} {n M : ℕ}

theorem allowed (h : Plan) (hr : h.r ∈ D) (hs : h.s ∈ D) (hk : h.k ∈ D)
    (ha : avoids D A A) (i : ℤ) :
    W h A i = raw h.m (hit A i h.r) (hit A i h.s) (hit A i h.k) (hit A i h.u)
      (hit A i h.v) (hit A i 0) := by
  have sep (d e : ℤ) (hd : e-d ∈ D) (x : i-d ∈ A) (y : i-e ∈ A) : False :=
    ha _ x _ y (by rw [show i-d-(i-e)=e-d by omega]; exact hd)
  unfold W cost
  apply if_neg
  have r := h.hs
  simp only [bad,Bool.or_eq_true,Bool.and_eq_true,hit,decide_eq_true_eq,Bool.not_eq_true]
  rintro ((⟨x,y⟩|⟨⟨m,x⟩,y⟩)|⟨x,y⟩)
  · exact sep _ _ (by rw [show h.s-h.r=h.r by omega]; exact hr) x y
  · exact sep h.u h.v (by rw [h.outer (by simpa using m)];exact hr) x y
  · rcases y with (y|y)|y
    · exact sep 0 h.r (by simpa) x y
    · exact sep 0 h.s (by simpa) x y
    · exact sep 0 h.k (by simpa) x y

theorem padded (h : Plan) (hr : h.r ∈ D) (hs : h.s ∈ D) (hk : h.k ∈ D)
    (boundS : h.s ≤ M) (boundK : h.k ≤ M) (ha : A ⊆ sites n) (ho : avoids D A A) :
    (∏ i ∈ sites (n+M), W h A i) = 1 := by
  have := h.hr
  have := h.hs
  have := h.hk
  have first : |h.k-h.r| ≤ (M:ℤ) := abs_le.mpr (by omega)
  have second : |h.k-h.s| ≤ (M:ℤ) := abs_le.mpr (by omega)
  have bu : h.u ≤ M ∧ h.v ≤ M := by rcases h.pairs with e|e <;> omega
  have zero := single_prod (M:=M) (d:=0) ha le_rfl (by omega)
  have left := single_prod (M:=M) ha h.hr.le (by omega)
  have right := single_prod (M:=M) (d:=h.s) ha (by omega) boundS
  have top := single_prod (M:=M) ha h.hk.le boundK
  have low := single_prod (M:=M) ha h.hu.le bu.1
  have high := single_prod (M:=M) ha h.hv.le bu.2
  have near (e : ℤ) (he : 0 < e) (hm : e ≤ M) (z : ℝ) :
      (∏ i ∈ sites (n+M), bit z (hit A i 0 && hit A i e)) = corr z A e := by
    rw [pair_prod ha le_rfl (by omega) he.le hm,zero_sub,abs_neg,abs_of_pos he]
  have ac := pair_prod ha h.hk.le boundK h.hr.le (by omega)
  have bc := pair_prod (e:=h.s) ha h.hk.le boundK (by omega) boundS
  have aq := pair_prod ha h.hr.le (by omega) h.hv.le bu.2
  have ap := pair_prod ha h.hr.le (by omega) h.hu.le bu.1
  have diff : corr L A |h.k-h.r| * corr L A |h.k-h.s| =
      corr L A h.u * corr L A h.v := by
    rcases h.pairs with ⟨e,f⟩|⟨e,f⟩
    · rw [e,f]
    · rw [e,f,mul_comm]
  have inner : corr (U h.m) A |h.r-h.u| = corr (U h.m) A h.v := by
    cases hm : h.m with
    | false => simp [U,corr_one]
    | true => rw [abs_sub_comm,h.middle hm]
  simp only [allowed h hr hs hk ho,raw,prod_mul_distrib,prod_div_distrib,prod_pow,
    zero,left,right,top,low,high,near _ h.hu bu.1,near _ h.hv bu.2,ac,bc,aq,ap,diff,
    show |h.r-h.v|=h.u by rw [abs_sub_comm,h.near],inner]
  rw [show L^A.card * L^A.card * L^A.card = (L^A.card)^3 by ring,
    div_self (pow_ne_zero _ (pow_ne_zero _ lpos.ne')),
    div_self (mul_ne_zero (corr_ne lpos _ _) (corr_ne lpos _ _)),
    div_self (pow_ne_zero _ (ppos _).ne'),div_self (pow_ne_zero _ (qpos _).ne'),
    div_self (corr_ne (qpos _) _ _),div_self (corr_ne (upos _) _ _)]
  norm_num

end TritCantor.Extra
