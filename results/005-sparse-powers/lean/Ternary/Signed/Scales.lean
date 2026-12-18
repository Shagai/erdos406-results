import Ternary.Signed.Long

namespace Ternary.Signed
open Finset Weighted Scale
variable {v j : ℕ} {s u : ℝ}

theorem low_ratio {W : ℕ} (hw : 0 < W) (hu : 256*(W:ℝ) ≤ u) (hv : 8/5*u ≤ (v:ℝ)) : 3^(⌊u⌋₊+W+1) ≤ 2^v := by
  have hw1 : (1:ℝ) ≤ W := by exact_mod_cast hw
  have ht : (⌊u⌋₊+W+1)*46 ≤ 29*v := by
    have hh := Nat.floor_le (show 0 ≤ u by linarith)
    have : ((⌊u⌋₊:ℝ)+(W:ℝ)+1)*46 ≤ 29*(v:ℝ) := by linarith
    exact_mod_cast this
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (46:ℕ) ≠ 0 by decide)).mp
  rw [← pow_mul,← pow_mul, mul_comm v]
  calc
    _ ≤ (3:ℕ)^(29*v) := Nat.pow_le_pow_right (by decide) ht
    _ ≤ _ := by rw [pow_mul,pow_mul]; exact Nat.pow_le_pow_left (by decide) _

theorem high_ratio {W : ℕ} (hs : 256 ≤ s) (hv : (v:ℝ) < width s (j+1)) : 2^v * 3^(W+1) ≤ 3^⌊height W s j⌋₊ := by
  have hw : width s (j+1) = 5/2*width s j := by unfold width; rw [pow_succ]; ring
  have hd : 256 ≤ width s j := by
    unfold width
    have ht : 1 ≤ (5/2:ℝ)^j := one_le_pow₀ (by norm_num)
    nlinarith
  have ht : 7*v+(W+1)*11 ≤ ⌊height W s j⌋₊*11 := by
    have hh := Nat.lt_floor_add_one (height W s j)
    have : 7*(v:ℝ)+((W:ℝ)+1)*11 ≤ (⌊height W s j⌋₊:ℝ)*11 := by
      unfold height at *
      linarith
    exact_mod_cast this
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (11:ℕ) ≠ 0 by decide)).mp
  rw [mul_pow, ← pow_mul, mul_comm v, pow_mul, ← pow_mul 3, ← pow_mul 3]
  calc
    _ ≤ ((3:ℕ)^7)^v*3^((W+1)*11) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = 3^(7*v+(W+1)*11) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ht

theorem choose_endpoint {P Q : Finset ℕ} {f g : ℕ → ℤ} {W : ℕ} (hw : 0 < W)
    (hf : Admissible W P f) (hg : Admissible W Q g) (he : total Q g = 2^v * total P f)
    (hs : 256*(W:ℝ) ≤ s) (hu : s ≤ u) (hu' : u ≤ (5/2:ℝ)^j * s) (hu'' : u ≤ 85*s)
    (hv : width s j ≤ (v:ℝ)) (hv' : (v:ℝ) < width s (j+1)) :
    Success W s u j (profile P) ∨ Success W s u j (profile Q) := by
  have hw' : (1:ℝ) ≤ W := by exact_mod_cast hw
  have hs' : 256 ≤ s := by linarith
  have ha := low_ratio hw (hs.trans hu) (v := v) (by unfold width at hv; linarith)
  have hh := high_ratio (W := W) hs' hv'
  have hb : Whole W v ⌊u⌋₊ (tier j) := by
    by_cases ht : tier j = 0
    · rw [ht]; exact block_zero ha
    exact long hw hs (by omega) hu hu'' hv hv'
  exact choose_ready (Nat.cast_nonneg _) hs' hu (ready hf hg he ha hh hb)

end Ternary.Signed
