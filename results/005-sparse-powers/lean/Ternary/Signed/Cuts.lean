import Ternary.Signed.Word
import Mathlib.Tactic.LinearCombination

namespace Ternary.Signed
open Finset Word
variable {W : ℕ} {P Q : Finset ℕ} {f g : ℕ → ℤ} {v h k z : ℕ}

theorem common (hf : Admissible W P f) (hg : Admissible W Q g)
    (he : total Q g = 2^v * total P f) (hz : z ∈ P ∪ Q) :
    ∃ r, r ∈ P ∧ r ∈ Q ∧ r ≤ z ∧ ∀ i ∈ P ∪ Q, r ≤ i := by
  let r := (P ∪ Q).min' ⟨z,hz⟩
  have hr : r ∈ P ∪ Q := min'_mem _ _
  have hm : ∀ i ∈ P ∪ Q, r ≤ i := fun _ hi => min'_le _ _ hi
  have hp : ∀ i ∈ P, r ≤ i := fun i hi => hm i (mem_union_left _ hi)
  have hq : ∀ i ∈ Q, r ≤ i := fun i hi => hm i (mem_union_right _ hi)
  refine ⟨r,?_,?_,hm z hz,hm⟩
  · by_contra hn
    apply bottom_ndiv hg ((mem_union.mp hr).resolve_left hn) hq
    rw [he]
    exact dvd_mul_of_dvd_right (divides f (fun i hi =>
      lt_of_le_of_ne (hp _ hi) (fun e => hn (e ▸ hi)))) _
  · by_contra hn
    apply bottom_ndiv hf ((mem_union.mp hr).resolve_right hn) hp
    have hd : (3:ℤ)^(r+1) ∣ total Q g := divides g
      (fun i hi => lt_of_le_of_ne (hq _ hi) (fun e => hn (e ▸ hi)))
    rw [he,← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at hd
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
    exact (((by decide : Nat.Coprime 3 2).pow_left (r+1)).pow_right v).dvd_mul_left.mp hd

theorem cut_low (hf : Admissible W P f) (hg : Admissible W Q g)
    (he : total Q g = 2^v * total P f) (hh : 2^v * 3^(W+1) ≤ 3^h)
    (hc : Cut (P ∪ Q) k h) :
    total (below Q k) g = 2^v * total (below P k) f := by
  have hi : (3:ℤ)^k ∣ total (below Q k) g - 2^v * total (below P k) f := by
    rw [parts Q g k,parts P f k,mul_add] at he
    rw [show total (below Q k) g - 2^v * total (below P k) f =
      2^v * total (above P k) f - total (above Q k) g by linear_combination he]
    exact dvd_sub (dvd_mul_of_dvd_right (divides f (fun _ hi => (mem_above.mp hi).2)) _)
      (divides g (fun _ hi => (mem_above.mp hi).2))
  by_cases hk : h ≤ k
  · have hup {S : Finset ℕ} {a : ℕ → ℤ} (hs : S ⊆ P ∪ Q) (ha : Admissible W S a) :
        2^v * (2*size (below S k) a) < 3^k := by
      have hl := (ha.mono (below_sub _ k)).upper (k := k-h+1) (by
        intro i hi
        obtain ⟨hi,hi'⟩ := mem_below.mp hi
        have := hc i (hs hi) hi'
        omega)
      apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hl (by positivity : 0 < 2^v))
      rw [show W+(k-h+1) = W+1+(k-h) by omega,pow_add 3 (W+1),← mul_assoc,
        show (3:ℕ)^k = 3^h*3^(k-h) by rw [← pow_add,Nat.add_sub_of_le hk]]
      exact Nat.mul_le_mul_right _ hh
    have h1 := hup subset_union_left hf
    have h2 := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^v)).trans_lt
      (hup subset_union_right hg)
    rw [mul_left_comm] at h1
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hi
    apply lt_of_le_of_lt (Int.natAbs_sub_le _ _)
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
    change size (below Q k) g + 2^v*size (below P k) f < 3^k
    omega
  have empty (S : Finset ℕ) (hs : S ⊆ P ∪ Q) : below S k = ∅ := by
    refine eq_empty_of_forall_notMem fun i hi => ?_
    obtain ⟨hi,hi'⟩ := mem_below.mp hi
    have := hc i (hs hi) hi'
    omega
  simp [empty Q subset_union_right,empty P subset_union_left,total]

theorem cut_high (hf : Admissible W P f) (hg : Admissible W Q g)
    (he : total Q g = 2^v * total P f) (hh : 2^v * 3^(W+1) ≤ 3^h)
    (hc : Cut (P ∪ Q) k h) :
    total (above Q k) g = 2^v * total (above P k) f := by
  have ht := cut_low hf hg he hh hc
  rw [parts Q g k,parts P f k,mul_add,ht] at he
  exact add_left_cancel he

end Ternary.Signed
