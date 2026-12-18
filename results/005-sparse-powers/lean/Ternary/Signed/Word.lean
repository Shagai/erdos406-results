import Ternary.Prefix

/-! Balanced words multiplied by a common integer prime to three.
The signs can vary. Every nonempty subword is nonzero. -/
namespace Ternary.Signed
open Finset Word

def total (P : Finset ℕ) (f : ℕ → ℤ) := ∑ i ∈ P, f i * 3^i
def size (P : Finset ℕ) (f : ℕ → ℤ) := (total P f).natAbs
def Uniform (P : Finset ℕ) (f : ℕ → ℤ) (c : ℕ) :=
  ∀ i ∈ P, (f i).natAbs = c
def Admissible (W : ℕ) (P : Finset ℕ) (f : ℕ → ℤ) :=
  ∃ c, 0 < c ∧ c ≤ 3^W ∧ ¬3 ∣ c ∧ Uniform P f c

variable {P Q : Finset ℕ} {f g : ℕ → ℤ} {c W k v u : ℕ}

theorem Uniform.mono (hf : Uniform P f c) (hs : Q ⊆ P) : Uniform Q f c :=
  fun _ hi => hf _ (hs hi)

theorem Admissible.mono (hf : Admissible W P f) (hs : Q ⊆ P) : Admissible W Q f := by
  obtain ⟨c,hl,hu,hd,hf⟩ := hf
  exact ⟨c,hl,hu,hd,hf.mono hs⟩

theorem Uniform.upper (hf : Uniform P f c) (hc : 0 < c) (hk : ∀ i ∈ P, i < k) :
    2 * size P f < c * 3^k := by
  have ht : 2*(∑ i ∈ range k, c*3^i) + c = c*3^k := by
    clear hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, pow_succ, ← mul_assoc]
      omega
  have he : size P f ≤ ∑ i ∈ range k, c*3^i := by
    apply le_trans (Int.natAbs_sum_le P (fun i => f i*3^i))
    apply le_trans _ (sum_le_sum_of_subset
      (show P ⊆ range k from fun _ hi => mem_range.mpr (hk _ hi)))
    apply sum_le_sum
    intro i hi
    simp [Int.natAbs_mul,Int.natAbs_pow,hf i hi]
  omega

theorem Uniform.lower (hf : Uniform P f c) (hc : 0 < c) (hu : Top P u) :
    c * 3^u < 2 * size P f := by
  have hl : 2*size (P.erase u) f < c*3^u := by
    apply (hf.mono (erase_subset _ _)).upper hc
    intro i hi
    exact lt_of_le_of_ne (hu.2 _ (mem_of_mem_erase hi)) (mem_erase.mp hi).1
  have he : total P f - total (P.erase u) f = f u * 3^u := by
    unfold total
    rw [← sum_erase_add P _ hu.1]
    ring
  have hh := Int.natAbs_sub_le (total P f) (total (P.erase u) f)
  rw [he,Int.natAbs_mul,hf u hu.1,Int.natAbs_pow] at hh
  change c*3^u ≤ size P f + size (P.erase u) f at hh
  omega

theorem Admissible.upper (hf : Admissible W P f) (hk : ∀ i ∈ P, i < k) :
    2 * size P f < 3^(W+k) := by
  obtain ⟨c,hl,hu,_,h⟩ := hf
  rw [pow_add]
  exact (h.upper hl hk).trans_le (Nat.mul_le_mul_right _ hu)

theorem Admissible.lower (hf : Admissible W P f) {i : ℕ} (hi : i ∈ P) :
    3^i < 2 * size P f := by
  obtain ⟨c,hl,_,_,h⟩ := hf
  obtain ⟨u,ht⟩ := top_exists (show P.Nonempty from ⟨i,hi⟩)
  exact lt_of_le_of_lt ((Nat.pow_le_pow_right (by decide) (ht.2 i hi)).trans
    (Nat.le_mul_of_pos_left _ hl)) (h.lower hl ht)

theorem Admissible.pos (hf : Admissible W P f) (hp : P.Nonempty) :
    0 < size P f := by
  obtain ⟨i,hi⟩ := hp
  have hh : 0 < 2 * size P f := lt_of_le_of_lt (Nat.zero_le _) (hf.lower hi)
  omega

theorem size_eq (he : total Q g = 2^v * total P f) :
    size Q g = 2^v * size P f := by
  simp only [size]
  rw [he,Int.natAbs_mul,Int.natAbs_pow]
  rfl

theorem parts (P : Finset ℕ) (f : ℕ → ℤ) (k : ℕ) :
    total P f = total (below P k) f + total (above P k) f := by
  simpa only [total,below,above,not_lt] using
    (sum_filter_add_sum_filter_not P (· < k) (fun i => f i * 3^i)).symm

theorem divides (f : ℕ → ℤ) (h : ∀ i ∈ P, k ≤ i) :
    (3:ℤ)^k ∣ total P f := dvd_sum fun i hi => dvd_mul_of_dvd_right (pow_dvd_pow _ (h i hi)) _

theorem bottom_ndiv (hf : Admissible W P f) (hu : u ∈ P) (hl : ∀ i ∈ P, u ≤ i) :
    ¬ (3:ℤ)^(u+1) ∣ total P f := by
  intro hd
  have ht : (3:ℤ)^(u+1) ∣ total (P.erase u) f := by
    apply divides
    intro i hi
    exact lt_of_le_of_ne (hl _ (mem_of_mem_erase hi)) (mem_erase.mp hi).1.symm
  have he := dvd_sub hd ht
  have hx : total P f - total (P.erase u) f = f u * 3^u := by
    unfold total
    rw [← sum_erase_add P _ hu]
    ring
  rw [hx,← Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at he
  obtain ⟨c,_,_,hc,hf⟩ := hf
  rw [hf u hu,pow_succ,mul_comm c] at he
  exact hc (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < (3:ℕ)^u) he)

end Ternary.Signed
