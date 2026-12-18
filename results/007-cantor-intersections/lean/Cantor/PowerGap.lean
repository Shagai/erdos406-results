import Cantor.Isolation

/-! No alignment occurs among powers of four. The offsets are arbitrary. -/
noncomputable section
namespace TritCantor.Delay
open Erdos406Lab.Pressure

variable {f g h : Form} {a b c : ℕ} {t : ℝ}

theorem sep_abs (m n : ℕ) : Int.natAbs ((m:ℤ)-n) = sep m n := by
  unfold sep
  omega

theorem no_anchor (fa : f.slope = 4^a) (gb : g.slope = 4^b) (hc : h.slope = 4^c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : ¬ Anchored f g h := by
  rintro ⟨k,hk,_,_,s,hs,eq⟩
  rw [residual,fa,gb,hc,sub_eq_zero] at eq
  have he : (3:ℤ)^(2*k)*(↑((4:ℕ)^b)-↑((4:ℕ)^a)) =
      s*(↑((4:ℕ)^c)-↑((4:ℕ)^a)) := by
    apply Int.cast_injective (α:=Z3)
    push_cast
    exact eq
  have ha := congrArg Int.natAbs he
  have hu : s.natAbs = 1 := by omega
  rw [Int.natAbs_mul,Int.natAbs_pow,show (3:ℤ).natAbs = 3 by rfl,sep_abs,Int.natAbs_mul,
    hu,one_mul,sep_abs] at ha
  exact power_ratio ab.symm ac.symm bc (by omega : 0 < 2*k) ha.symm

theorem no_align (fa : f.slope = 4^a) (gb : g.slope = 4^b) (hc : h.slope = 4^c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : ¬ Aligned f g h :=
  fun e => e.elim (no_anchor fa gb hc ab ac bc)
    (no_anchor hc gb fa bc.symm ac.symm ab.symm)

theorem power_ne (ab : a ≠ b) : (4:Z3)^a ≠ 4^b := by
  intro h
  have he : (4:ℕ)^a = (4:ℕ)^b := by
    apply Nat.cast_injective (R:=Z3)
    push_cast
    exact h
  exact ab ((Nat.pow_right_injective (by decide : (2:ℕ) ≤ 4)) he)

theorem all_powers (fa : f.slope = 4^a) (gb : g.slope = 4^b) (hc : h.slope = 4^c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ht : DistanceRate 2 1 t) :
    ∃ C : ℝ, Growth (triple f g h) (Saving.improved t) C := by
  have had : Admissible f g h := by
    rw [Admissible,fa,gb,hc]
    exact ⟨power_ne ab,power_ne ac,power_ne bc,four_pre _,four_pre _,four_pre _⟩
  apply gap_theorem had _ ht
  rintro (e|e|e)
  · exact no_align fa gb hc ab ac bc e
  · exact no_align gb fa hc ab.symm bc ac e
  exact no_align fa hc gb ac ab bc.symm e

theorem power_dimension (fa : f.slope = 4^a) (gb : g.slope = 4^b) (hc : h.slope = 4^c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    assouadDim (triple f g h) ≤ ENNReal.ofReal (37618/100000) := by
  obtain ⟨t,ht,_⟩ := unique_distance_rate 2 (show (0:ℝ)<1 by norm_num)
  obtain ⟨_,hg⟩ := all_powers fa gb hc ab ac bc ht
  exact (hg.assouad (Saving.improved_gt_one ht)).trans
    (ENNReal.ofReal_le_ofReal (Saving.improved_exponent ht).le)

end TritCantor.Delay
