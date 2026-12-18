import Ternary.Growth
import Mathlib.Algebra.Order.Floor.Ring

/-! Conversion between real scales and integer digit positions. -/
namespace Ternary.Scale
open Finset Word Weighted
variable {v a h j m : ℕ} {s u : ℝ}

theorem low_ratio (hu : 256 ≤ u) (hv : 8/5*u ≤ (v:ℝ)) : 3^(⌊u⌋₊+1) ≤ 2^v := by
  have ht : (⌊u⌋₊+1)*27 ≤ 17*v := by
    have hh := Nat.floor_le (show 0 ≤ u by linarith)
    have : ((⌊u⌋₊:ℝ)+1)*27 ≤ 17*(v:ℝ) := by linarith
    exact_mod_cast this
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (27:ℕ) ≠ 0 by decide)).mp
  rw [← pow_mul,← pow_mul, mul_comm v]
  calc
    _ ≤ (3:ℕ)^(17*v) := Nat.pow_le_pow_right (by decide) ht
    _ ≤ _ := by rw [pow_mul,pow_mul]; exact Nat.pow_le_pow_left (by decide) _

theorem high_ratio (hs : 256 ≤ s) (hv : (v:ℝ) < width s (j+1)) : 2^v * 3 ≤ 3^⌊height 1 s j⌋₊ := by
  have hw : width s (j+1) = 5/2*width s j := by unfold width; rw [pow_succ]; ring
  have hd : 256 ≤ width s j := by
    unfold width
    have ht : 1 ≤ (5/2:ℝ)^j := one_le_pow₀ (by norm_num)
    nlinarith
  have ht : 7*v+11 ≤ ⌊height 1 s j⌋₊*11 := by
    have hh := Nat.lt_floor_add_one (height 1 s j)
    have : 7*(v:ℝ)+11 ≤ (⌊height 1 s j⌋₊:ℝ)*11 := by
      unfold height at *
      linarith
    exact_mod_cast this
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (11:ℕ) ≠ 0 by decide)).mp
  rw [mul_pow, ← pow_mul, mul_comm v, pow_mul, ← pow_mul 3]
  calc
    _ ≤ ((3:ℕ)^7)^v*3^11 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = 3^(7*v+11) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ht

theorem fit_radius {b : ℝ} (hb : 0 ≤ b) (hs : 256 ≤ s) (hu : s ≤ u) (hm : 2 ≤ m) :
    m*(⌊u⌋₊+⌊height b s j⌋₊)+(m-1)*(⌊u⌋₊+⌊height b s j⌋₊)+⌊u⌋₊ ≤
      ⌊radius b s u j m⌋₊ := by
  apply Nat.le_floor
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 ≤ s := by linarith
  have ha := Nat.floor_le (show 0 ≤ u by linarith)
  have hh := Nat.floor_le (show 0 ≤ height b s j by unfold height width; positivity)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  unfold radius
  linarith [mul_le_mul_of_nonneg_left (add_le_add ha hh)
    (show 0 ≤ 2*(m:ℝ)-1 by linarith)]

/-- The long comparison is needed only when the tier is positive. -/
def Long : Prop := ∀ (s : ℝ), 256 ≤ s → ∀ (j : ℕ), 0 < tier j →
  ∀ (u : ℝ), s ≤ u → u ≤ 85*s → ∀ v : ℕ,
    width s j ≤ (v:ℝ) → (v:ℝ) < width s (j+1) → Block v ⌊u⌋₊ (tier j)

noncomputable def profile (S : Finset ℕ) (a : ℝ) := packing S ⌊a⌋₊

theorem choose_ready {P Q : Finset ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hs : 256 ≤ s) (hu : s ≤ u) (hr : Ready P Q ⌊u⌋₊ ⌊height b s j⌋₊ (tier j)) :
    Success b s u j (profile P) ∨ Success b s u j (profile Q) := by
  have claim (T : Finset ℕ) (ht : T ⊆ P ∪ Q)
      (hd : max (profile P u) (profile Q u) = profile T u) : Success b s u j (profile T) := by
    intro m hm hm'
    have pos : 0 ≤ factor (tier j) m := by
      have hm'' : (2:ℝ) ≤ m := by exact_mod_cast hm
      unfold factor
      split_ifs
      · have hp : (0:ℝ) < m := by linarith
        exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
      · positivity
    rw [← hd]
    apply le_trans _ (compare hr hm hm' (fit_radius hb hs hu hm))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (packing_mono ht _)) pos
  rcases le_total (profile P u) (profile Q u) with h|h
  · exact Or.inr (claim Q subset_union_right (max_eq_right h))
  · exact Or.inl (claim P subset_union_left (max_eq_left h))

theorem choose_endpoint {P Q : Finset ℕ} {f g : ℕ → ℕ}
    (hL : Long) (hf : Good P f) (hg : Good Q g) (he : val Q g = 2^v * val P f)
    (hs : 256 ≤ s) (hu : s ≤ u) (hu' : u ≤ (5/2:ℝ)^j * s) (hu'' : u ≤ 85*s)
    (hv : width s j ≤ (v:ℝ)) (hv' : (v:ℝ) < width s (j+1)) :
    Success 1 s u j (profile P) ∨ Success 1 s u j (profile Q) := by
  have ha := low_ratio (hs.trans hu) (v := v) (by unfold width at hv; linarith)
  have hh := high_ratio hs hv'
  have hb : Block v ⌊u⌋₊ (tier j) := by
    by_cases ht : tier j = 0
    · rw [ht]; exact block_zero ha
    exact hL s hs j (by omega) u hu hu'' v hv hv'
  exact choose_ready (by norm_num) hs hu (ready hf hg he ha hh hb)

end Ternary.Scale
