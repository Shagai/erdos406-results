import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cylinders, digit sums and the scale of the first split in ℤ₃. -/
noncomputable section
namespace TritCantor

abbrev Z3 := ℤ_[3]
def rad (n : ℕ) : ℝ := ((3 : ℝ)⁻¹) ^ n
def pre (x : Z3) (n : ℕ) : ℕ := (PadicInt.toZModPow n x).val
def trit (x : Z3) (i : ℕ) : ℕ := pre x (i+1) / 3^i
def Clean (x : Z3) : Prop := ∀ i, trit x i ≤ 1
def cantorSet : Set Z3 := {x | Clean x}

variable {x y a b c d : Z3} {i j k : ℕ}

@[simp] theorem rad_zero : rad 0 = 1 := by simp [rad]
theorem rad_pos (i : ℕ) : 0 < rad i := by unfold rad; positivity
theorem rad_add (i j : ℕ) : rad (i+j) = rad i * rad j := pow_add _ _ _
theorem rad_decreasing : StrictAnti rad := fun _ _ h =>
  pow_lt_pow_right_of_lt_one (by norm_num : 0 < (3:ℝ)⁻¹) (by norm_num) h

theorem norm_scale {x : Z3} (h : x ≠ 0) : ‖x‖ = rad x.valuation.toNat := by
  rw [PadicInt.norm_eq_pow_val h, zpow_neg, rad, inv_pow, ← zpow_natCast, Int.toNat_of_nonneg x.valuation_nonneg]
  norm_num

theorem level {x y : Z3} (h : x ≠ y) : ∃ i, dist x y = rad i :=
  ⟨_, (dist_eq_norm _ _).trans (norm_scale (sub_ne_zero.mpr h))⟩

theorem pre_lt (x : Z3) (i : ℕ) : pre x i < 3^i := ZMod.val_lt _

@[simp] theorem pre_zero (x : Z3) : pre x 0 = 0 := by
  have := pre_lt x 0
  simpa using this

theorem pre_eq : pre x i = pre y i ↔ dist x y ≤ rad i := by
  have e : rad i = ((↑(3:ℕ)) : ℝ) ^ (-(i:ℤ)) := by
    rw [zpow_neg, zpow_natCast, rad, inv_pow]; norm_num
  rw [dist_eq_norm, e, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact (ZMod.val_injective _).eq_iff

theorem next_lt {x y : Z3} : dist x y < rad i ↔ dist x y ≤ rad (i+1) := by
  refine ⟨fun h => ?_, fun h => h.trans_lt (rad_decreasing (Nat.lt_succ_self i))⟩
  by_cases he : x = y
  · rw [he, dist_self]; exact (rad_pos _).le
  obtain ⟨l,hl⟩ := level he
  rw [hl] at h ⊢
  exact rad_decreasing.antitone (Nat.succ_le_of_lt (rad_decreasing.lt_iff_lt.mp h))

theorem pre_succ (x : Z3) (i : ℕ) :
    pre x (i+1) = 3 ^ i * trit x i + pre x i := by
  have hc := PadicInt.cast_toZModPow i (i+1) (Nat.le_succ i) x
  rw [ZMod.cast_eq_val] at hc
  have h : pre x (i+1) % 3^i = pre x i :=
    (ZMod.val_natCast _).symm.trans (congrArg ZMod.val hc)
  exact (Nat.div_add_mod _ _).symm.trans (congrArg (_ + ·) h)

theorem trit_eq (h : dist x y < rad i) : trit x i = trit y i := by
  rw [trit, trit, pre_eq.mpr (next_lt.mp h)]

theorem split_iff (h : dist x y ≤ rad i) : dist x y = rad i ↔ trit x i ≠ trit y i := by
  refine ⟨fun he ht => ?_, fun ht => le_antisymm h (le_of_not_gt fun l => ht (trit_eq l))⟩
  have he' : pre x (i+1) = pre y (i+1) := by
    rw [pre_succ, pre_succ, ht, pre_eq.mpr h]
  exact (ne_of_lt (next_lt.mpr (pre_eq.mp he'))) he

theorem short (hx : Clean x) (i : ℕ) : 2 * pre x i < 3^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pre_succ, pow_succ]
    have hb := Nat.mul_le_mul_left (3^i) (hx i)
    omega

theorem pre_sum (hx : Clean x) (hy : Clean y) (i : ℕ) :
    pre (x + y) i = pre x i + pre y i := by
  have ht : pre x i + pre y i < 3^i := by
    have := short hx i
    have := short hy i
    omega
  unfold pre
  rw [map_add]
  exact ZMod.val_add_of_lt ht

theorem digit_sum (hx : Clean x) (hy : Clean y) (i : ℕ) :
    trit (x+y) i = trit x i + trit y i := by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^i)
  have ht := pre_sum hx hy (i+1)
  rw [pre_succ, pre_sum hx hy, pre_succ, pre_succ] at ht
  rw [Nat.mul_add]
  omega

/-- The split of two crossed sums detects a change of a balanced digit. -/
theorem crossed (ha : Clean a) (hb : Clean b) (hc : Clean c) (hd : Clean d)
    (h : dist (a+d) (b+c) ≤ rad i) :
    dist (a+d) (b+c) = rad i ↔ trit a i + trit d i ≠ trit b i + trit c i := by
  rw [split_iff h, digit_sum ha hd, digit_sum hb hc]

end TritCantor
