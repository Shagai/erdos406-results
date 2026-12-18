import Ternary.Word

/-! A sufficiently long blank interval cuts the multiplication into two exact equations. -/

namespace Ternary.Word
open Finset
variable {P Q : Finset ℕ} {f g : ℕ → ℕ} {v h k z : ℕ}

def below (P : Finset ℕ) (k : ℕ) := P.filter (· < k)
def above (P : Finset ℕ) (k : ℕ) := P.filter (k ≤ ·)

@[simp] theorem mem_below {i : ℕ} : i ∈ below P k ↔ i ∈ P ∧ i < k := mem_filter
@[simp] theorem mem_above {i : ℕ} : i ∈ above P k ↔ i ∈ P ∧ k ≤ i := mem_filter

theorem below_sub (P : Finset ℕ) (k : ℕ) : below P k ⊆ P := filter_subset _ _
theorem above_sub (P : Finset ℕ) (k : ℕ) : above P k ⊆ P := filter_subset _ _

theorem split (P : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) :
    val P f = val (below P k) f + val (above P k) f := by
  simpa only [val,below,above,not_lt] using
    (sum_filter_add_sum_filter_not P (· < k) (fun i => f i * 3^i)).symm

theorem low_mod (P : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) :
    val P f % 3^k = val (below P k) f % 3^k := by
  rw [split P f k, Nat.add_mod, Nat.mod_eq_zero_of_dvd
    (dvd f (fun _ hi => (mem_above.mp hi).2)), Nat.add_zero, Nat.mod_mod]

theorem low_lt (hf : Good P f) (k : ℕ) : val (below P k) f < 3^k :=
  ceiling (hf.mono (below_sub P k)) (fun _ hi => (mem_below.mp hi).2)

theorem dvd_iff (hf : Good P f) : 3^k ∣ val P f ↔ ∀ i ∈ P, k ≤ i := by
  refine ⟨?_, dvd _⟩
  intro hd i hi
  have he := Nat.mod_eq_zero_of_dvd hd
  rw [low_mod, Nat.mod_eq_of_lt (low_lt hf _)] at he
  by_contra! hi'
  have ht := lower (hf.mono (below_sub P k)) (mem_below.mpr ⟨hi,hi'⟩)
  have : 0 < 3^i := by positivity
  omega

theorem common_low (hf : Good P f) (hg : Good Q g) (he : val Q g = 2^v * val P f)
    (hz : z ∈ P ∪ Q) : ∃ r, r ∈ P ∧ r ∈ Q ∧ r ≤ z ∧ ∀ i ∈ P ∪ Q, r ≤ i := by
  have hh (k : ℕ) : (∀ i ∈ Q, k ≤ i) ↔ ∀ i ∈ P, k ≤ i := by
    rw [← dvd_iff hg, ← dvd_iff hf, he]
    exact (show (3^k).Coprime (2^v) from
      ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _).dvd_mul_left
  let r := (P ∪ Q).min' ⟨z,hz⟩
  have hr : r ∈ P ∪ Q := min'_mem _ _
  have hmin : ∀ i ∈ P ∪ Q, r ≤ i := fun _ hi => min'_le _ _ hi
  refine ⟨r,?_,?_,hmin z hz,hmin⟩
  · by_contra hn
    have ht := (hh (r+1)).mpr fun i hi =>
      lt_of_le_of_ne (hmin i (mem_union_left _ hi)) (fun e => hn (e ▸ hi))
    have := ht r ((mem_union.mp hr).resolve_left hn)
    omega
  · by_contra hn
    have ht := (hh (r+1)).mp fun i hi =>
      lt_of_le_of_ne (hmin i (mem_union_right _ hi)) (fun e => hn (e ▸ hi))
    have := ht r ((mem_union.mp hr).resolve_right hn)
    omega

def Cut (S : Finset ℕ) (k h : ℕ) : Prop := ∀ i ∈ S, i < k → i+h ≤ k

theorem cut_low (hf : Good P f) (hg : Good Q g) (he : val Q g = 2^v * val P f)
    (hh : 2^v * 3 ≤ 3^h) (hc : Cut (P ∪ Q) k h) :
    val (below Q k) g = 2^v * val (below P k) f := by
  have ht : 2^v * val (below P k) f < 3^k := by
    by_cases hk : h ≤ k
    · have hlo : val (below P k) f < 3^(k-h+1) := by
        apply ceiling (hf.mono (below_sub _ _))
        intro i hi
        obtain ⟨hi,hi'⟩ := mem_below.mp hi
        have := hc i (mem_union_left _ hi) hi'
        omega
      refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlo (by positivity : 0 < 2^v)) ?_
      rw [pow_succ', ← mul_assoc, show (3:ℕ)^k = 3^h * 3^(k-h) by rw [← pow_add, Nat.add_sub_of_le hk]]
      exact Nat.mul_le_mul_right _ hh
    · have hz : below P k = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨hi,hi'⟩ := mem_below.mp hi
        have := hc i (mem_union_left _ hi) hi'
        omega
      simp only [hz,val,sum_empty,mul_zero]; positivity
  calc
    _ = val Q g % 3^k := by rw [low_mod, Nat.mod_eq_of_lt (low_lt hg k)]
    _ = 2^v * val (below P k) f % 3^k := by
      rw [he, Nat.mul_mod, low_mod, ← Nat.mul_mod]
    _ = _ := Nat.mod_eq_of_lt ht

theorem cut_high (hf : Good P f) (hg : Good Q g) (he : val Q g = 2^v * val P f)
    (hh : 2^v * 3 ≤ 3^h) (hc : Cut (P ∪ Q) k h) :
    val (above Q k) g = 2^v * val (above P k) f := by
  have hlow := cut_low hf hg he hh hc
  rw [split Q g k, split P f k, mul_add, hlow] at he
  exact Nat.add_left_cancel he

end Ternary.Word
