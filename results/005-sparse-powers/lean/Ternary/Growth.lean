import Ternary.Local
import Ternary.Weighted.Step
import Mathlib.Tactic.FieldSimp

/-! Sum the local alternatives. Choosing the denser fine packing selects
one endpoint simultaneously for all permitted comparisons. -/

namespace Ternary.Scale
open Finset Word Weighted
variable {P Q : Finset ℕ} {a t h m c : ℕ}

theorem compare (hready : Ready P Q a h t)
    (hm : 2 ≤ m) (ht : m ≤ limit t)
    (hc : m*(a+h)+(m-1)*(a+h)+a ≤ c) :
    factor t m * (packing (P ∪ Q) c : ℝ) ≤ (max (packing P a) (packing Q a) : ℕ) := by
  obtain ⟨C,hs,hd,ec⟩ := packing_attained (P ∪ Q) c
  let l := m*(a+h)
  let r := (m-1)*(a+h)
  let p := fun z => packing (near P z l r) a
  let q := fun z => packing (near Q z l r) a
  let M := max (packing P a) (packing Q a)
  have hd' : Separated (l+r+a) C := by
    intro x hx y hy hxy
    exact lt_of_le_of_lt (Nat.add_le_add_left hc _) (hd x hx y hy hxy)
  have hp : (∑ z ∈ C, p z) ≤ M := le_trans (sum_near_le hd' P) (le_max_left _ _)
  have hq : (∑ z ∈ C, q z) ≤ M := le_trans (sum_near_le hd' Q) (le_max_right _ _)
  rw [ec,factor]
  change _ ≤ (M:ℝ)
  split_ifs with hzero
  · have lo : C.card * (2*m-1) ≤ m*M := by
      calc
        _ = ∑ _z ∈ C, (2*m-1) := by simp
        _ ≤ ∑ z ∈ C, (p z+(m-1)*q z) := by
          apply sum_le_sum
          intro z hz
          obtain ⟨hz0,hz1⟩ := alternatives hready (hs hz) hm rfl rfl
          exact short_inequality hm hz0 hz1
        _ = (∑ z ∈ C, p z) + (m-1)*(∑ z ∈ C, q z) := by rw [sum_add_distrib,mul_sum]
        _ ≤ M+(m-1)*M := Nat.add_le_add hp (Nat.mul_le_mul_left _ hq)
        _ = _ := by rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have cast : (C.card:ℝ) * (2*(m:ℝ)-1) ≤ m*(M:ℝ) := by
      have hx := (Nat.cast_le (α := ℝ)).mpr lo
      rw [Nat.cast_mul,Nat.cast_sub (by omega)] at hx
      push_cast at hx
      exact hx
    have hpos : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    field_simp
    linarith
  · rw [limit,ite_eq_right hzero] at ht
    have lo : C.card * (m+1) ≤ 2*M := by
      calc
        _ = ∑ _z ∈ C, (m+1) := by simp
        _ ≤ ∑ z ∈ C, (p z+q z) := by
          apply sum_le_sum
          intro z hz
          obtain ⟨_,hz1⟩ := alternatives hready (hs hz) hm rfl rfl
          rcases hz1 with he|⟨_,_,he⟩
          · exact he
          · exact le_trans (by omega) he
        _ = (∑ z ∈ C, p z) + (∑ z ∈ C, q z) := sum_add_distrib
        _ ≤ M+M := Nat.add_le_add hp hq
        _ = _ := (two_mul M).symm
    have cast : (C.card:ℝ) * ((m:ℝ)+1) ≤ 2*(M:ℝ) := by exact_mod_cast lo
    linarith

end Ternary.Scale
