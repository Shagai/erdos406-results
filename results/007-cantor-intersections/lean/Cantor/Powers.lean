import Cantor.Upper
import Mathlib.Data.Nat.Digits
import Mathlib.NumberTheory.Multiplicity

/-! Exact bridge to ordinary ternary digits and the period of powers of four. -/
noncomputable section
namespace TritCantor
open Finset Erdos406Lab.Pressure
open scoped Classical

theorem nat_pre (x i : ℕ) : pre x i = x % 3^i := by
  rw [pre, map_natCast, ZMod.val_natCast]

theorem nat_trit (x i : ℕ) : trit x i = x / 3^i % 3 := by
  rw [trit, nat_pre, pow_succ, Nat.mod_mul_right_div_self]

theorem digit_bridge (x : ℕ) : Clean x ↔ Nat.digits 3 x ⊆ [0,1] := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x = 0
    · subst x; simp only [Clean, nat_trit]; simp
    have h0 : 0 < x := Nat.pos_of_ne_zero h
    have e : Clean x ↔ x % 3 ≤ 1 ∧ Clean (↑(x / 3 : ℕ)) := by
      simp only [Clean,nat_trit]
      constructor
      · intro hx
        refine ⟨by simpa using hx 0,fun i => ?_⟩
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact hx _
      · rintro ⟨ha,hb⟩ (_|i)
        · simpa using ha
        rw [pow_succ',← Nat.div_div_eq_div_mul]
        exact hb i
    rw [e, ih _ (Nat.div_lt_self h0 (by decide)),
      Nat.digits_eq_cons_digits_div (by decide : 1 < 3) h]
    constructor
    · rintro ⟨h1,h2⟩ j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · simp; omega
      exact h2 hj
    · intro hx
      have := hx (List.mem_cons_self _ _)
      simp at this
      exact ⟨by omega,fun _ h => hx (List.mem_cons_of_mem _ h)⟩

theorem norm_nat_le (x i : ℕ) : ‖(x : Z3)‖ ≤ rad i ↔ 3^i ∣ x := by
  have h := PadicInt.norm_int_le_pow_iff_dvd (p := 3) (k := (x:ℤ)) (n := i)
  rw [Int.cast_natCast, zpow_neg, zpow_natCast, ← Int.natCast_pow, Int.natCast_dvd_natCast] at h
  simpa only [rad, inv_pow, Nat.cast_ofNat] using h

theorem norm_nat_val (x : ℕ) (hx : x ≠ 0) : ‖(x : Z3)‖ = rad (padicValNat 3 x) := by
  apply le_antisymm ((norm_nat_le _ _).mpr ((padicValNat_dvd_iff _ _).mpr (Or.inr le_rfl)))
  apply le_of_not_gt
  intro h
  have h' : dist (x : Z3) 0 < rad (padicValNat 3 x) := by simpa using h
  have he := next_lt.mp h'
  rw [dist_zero_right, norm_nat_le] at he
  exact pow_succ_padicValNat_not_dvd hx he

theorem four_unit (j : ℕ) : ‖(4 : Z3)^j‖ = 1 := by
  have h : ‖(4 : Z3)‖ = 1 := by
    have := norm_nat_val 4 (by decide)
    have e : padicValNat 3 4 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    rw [e,rad_zero] at this
    norm_num at this
    exact this
  rw [PadicInt.norm_pow, h, one_pow]

theorem four_lte {d : ℕ} (hd : d ≠ 0) :
    ‖(4:Z3)^d - 1‖ = rad (1 + padicValNat 3 d) := by
  have hp : 1 < (4 : ℕ)^d := Nat.one_lt_pow hd (by decide)
  have h := norm_nat_val (4^d-1) (by omega)
  have he := padicValNat.pow_sub_pow (x:=4) (y:=1) (p:=3)
    (by exact ⟨1,rfl⟩) (by decide) (by decide) (by decide) hd
  rw [one_pow,show (4:ℕ)-1 = 3 by rfl, padicValNat.self (by decide)] at he
  rw [he,Nat.cast_sub hp.le, Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at h
  exact h

theorem four_dist {a b : ℕ} (hab : a < b) :
    dist ((4:Z3)^a) (4^b) = rad (1+padicValNat 3 (b-a)) := by
  have e : (4:Z3)^b - 4^a = (4^a)*(4^(b-a)-1) := by
    rw [mul_sub, ← pow_add,Nat.add_sub_of_le hab.le,mul_one]
  rw [dist_comm, dist_eq_norm, e, PadicInt.norm_mul, four_unit, one_mul, four_lte (by omega)]

def powerForm (a : ℕ) : Form := ⟨4^a,0,four_unit a⟩

theorem four_pre (a : ℕ) : pre ((4:Z3)^a) 1 = 1 := by
  have e : pre ((4:Z3)^0) 1 = 1 := by
    rw [pow_zero, ← Nat.cast_one, nat_pre]; decide
  by_cases ha : a = 0
  · exact ha.symm ▸ e
  refine Eq.trans ?_ e
  rw [pre_eq, dist_comm, four_dist (Nat.pos_of_ne_zero ha)]
  exact rad_decreasing.antitone (by omega)

theorem four_injective {a b n : ℕ} (hab : a < b) (hlen : b-a < 3^n) :
    pre ((4:Z3)^a) (1+n) ≠ pre ((4:Z3)^b) (1+n) := by
  intro he
  rw [pre_eq,four_dist hab,rad_decreasing.le_iff_le] at he
  have hd : 3^n ∣ b-a := (padicValNat_dvd_iff n _).mpr (Or.inr (by omega))
  exact not_lt_of_ge (Nat.le_of_dvd (by omega) hd) hlen

end TritCantor
