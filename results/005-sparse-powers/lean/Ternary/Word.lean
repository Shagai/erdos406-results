import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

/-! Ordinary nonzero ternary positions. No signed representation is used here. -/

namespace Ternary
open Finset

def weight (n : ℕ) := ((Nat.digits 3 (2^n)).filter (· != 0)).length

namespace Word
def Good (P : Finset ℕ) (f : ℕ → ℕ) := ∀ i ∈ P, 0 < f i ∧ f i ≤ 2
def val (P : Finset ℕ) (f : ℕ → ℕ) := ∑ i ∈ P, f i * 3^i

theorem Good.mono {P Q : Finset ℕ} {f : ℕ → ℕ} (h : Good Q f) (sub : P ⊆ Q) :
    Good P f := fun i hi => h i (sub hi)

theorem repr_list (ds : List ℕ) (h : ∀ d ∈ ds, d < 3) :
    ∃ P f, Good P f ∧ val P f = Nat.ofDigits 3 ds ∧
      P.card = (ds.filter (· != 0)).length := by
  induction ds with
  | nil => exact ⟨∅,fun _ => 0,by simp [Good],by simp [val],by simp⟩
  | cons d ds ih =>
    obtain ⟨P,f,hf,hval,hcard⟩ := ih (fun x hx => h x (List.mem_cons_of_mem d hx))
    have hd := h d (by simp)
    let Q := P.image Nat.succ
    let g := fun i : ℕ => if i = 0 then d else f (i-1)
    have hz : 0 ∉ Q := by simp [Q]
    have hg : Good Q g := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      simpa [g] using hf x hx
    have he : val Q g = 3 * val P f := by
      unfold val Q
      rw [sum_image (by exact Nat.succ_injective.injOn), mul_sum]
      apply sum_congr rfl
      intro i _
      simp [g, pow_succ, mul_comm, mul_left_comm]
    have hc : Q.card = P.card := card_image_of_injective _ Nat.succ_injective
    rw [Nat.ofDigits_cons, ← hval]
    by_cases e : d = 0
    · refine ⟨Q,g,hg,by simpa [e] using he,?_⟩
      simp [e,hc,hcard]
    · refine ⟨insert 0 Q,g,?_,?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simp [g]; omega
        exact hg i hi
      · unfold val
        rw [sum_insert hz]
        simpa only [val, g, ite_true, pow_zero, mul_one] using congrArg (d + ·) he
      · simp [e, card_insert_of_notMem hz, hc, hcard]

theorem repr (n : ℕ) :
    ∃ P f, Good P f ∧ val P f = 2^n ∧ P.card = weight n := by
  obtain ⟨P,f,h,e,c⟩ := repr_list (Nat.digits 3 (2^n))
    (fun _ hd => Nat.digits_lt_base (by decide : 1 < 3) hd)
  exact ⟨P,f,h,e.trans (Nat.ofDigits_digits 3 _),c⟩

theorem lower {P : Finset ℕ} {f : ℕ → ℕ} (hf : Good P f)
    {i : ℕ} (hi : i ∈ P) : 3^i ≤ val P f :=
  (Nat.le_mul_of_pos_left _ (hf i hi).1).trans (single_le_sum (f := fun j => f j * 3^j)
    (fun _ _ => Nat.zero_le _) hi)

theorem ceiling {P : Finset ℕ} {f : ℕ → ℕ} (hf : Good P f)
    {k : ℕ} (hk : ∀ i ∈ P, i < k) : val P f < 3^k := by
  have hsub : P ⊆ range k := fun i hi => mem_range.mpr (hk i hi)
  have hgeo : (∑ i ∈ range k, 2 * 3^i) + 1 = 3^k := by
    clear hsub hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, pow_succ]
      omega
  have hu : val P f ≤ ∑ i ∈ range k, 2 * 3^i :=
    (sum_le_sum (s := P) (g := fun i => 2 * 3^i)
      (fun i hi => Nat.mul_le_mul_right _ (hf i hi).2)).trans (sum_le_sum_of_subset hsub)
  omega

theorem dvd {P : Finset ℕ} {k : ℕ} (f : ℕ → ℕ) (h : ∀ i ∈ P, k ≤ i) :
    3^k ∣ val P f := dvd_sum fun i hi => dvd_mul_of_dvd_right (pow_dvd_pow _ (h i hi)) _

end Word
end Ternary
