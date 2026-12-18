import Ternary.Signed.Balanced
import Ternary.ScalePackingBasic

/-! A repeated input position consumes one slot per occurrence. At each
packed output position maintain a bound on the total absolute input cost,
using the excess number of inputs in the prefix. -/
namespace Ternary.Signed
open Finset Word Scale

variable {k W : ℕ} {P : Finset ℕ} {f : ℕ → ℤ} {c : Fin k → ℤ} {e : Fin k → ℕ}

def through (e : Fin k → ℕ) (y : ℕ) : Finset (Fin k) := univ.filter (fun i => e i ≤ y)
def cost (c : Fin k → ℤ) (e : Fin k → ℕ) (y : ℕ) :=
  ∑ i ∈ through e y, (c i * 3^(e i)).natAbs

theorem half_cost (hf : Uniform P f 1)
    (he : total P f = ∑ i, c i * 3^(e i)) {y : ℕ} (hy : y ∈ P) :
    3^y < 2 * cost c e y := by
  let U := below P (y+1)
  let X := total U f
  let Y := ∑ i ∈ through e y, c i * 3^(e i)
  have hh : (3:ℤ)^(y+1) ∣ Y-X := by
    let T := univ.filter fun i => ¬ e i ≤ y
    have hi : (3:ℤ)^(y+1) ∣ ∑ i ∈ T, c i * 3^(e i) := dvd_sum fun i h =>
      dvd_mul_of_dvd_right (pow_dvd_pow _ (lt_of_not_ge (mem_filter.mp h).2)) _
    have hr : Y + (∑ i ∈ T, c i * 3^(e i)) = total P f := by
      rw [he]
      exact sum_filter_add_sum_filter_not _ (fun i => e i ≤ y) _
    have ht : X + total (above P (y+1)) f = total P f := (parts P f (y+1)).symm
    rw [show Y-X = total (above P (y+1)) f - (∑ i ∈ T, c i * 3^(e i)) by omega]
    exact dvd_sub (divides _ (fun _ h => (mem_above.mp h).2)) hi
  have hU : Uniform U f 1 := hf.mono (below_sub _ _)
  have ht : Top U y := ⟨mem_below.mpr ⟨hy,by omega⟩,
    fun _ h => Nat.le_of_lt_succ (mem_below.mp h).2⟩
  have hl : 3^y < 2*X.natAbs := by simpa [X,size] using hU.lower (by decide) ht
  have hu : 2*X.natAbs < 3^(y+1) := by
    simpa [X,size] using hU.upper (by decide) (k := y+1) (fun _ h => (mem_below.mp h).2)
  have hxy : X.natAbs ≤ Y.natAbs := by
    by_contra! h
    have hv := Int.natAbs_sub_le Y X
    have heq : Y-X = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh
      rw [Int.natAbs_pow]
      change _ < 3^(y+1)
      omega
    rw [sub_eq_zero.mp heq] at h
    omega
  have hc : Y.natAbs ≤ cost c e y := Int.natAbs_sum_le _ _
  exact hl.trans_le (Nat.mul_le_mul_left _ (hxy.trans hc))

theorem add_cost (hc : ∀ i, (c i).natAbs ≤ 3^W) (e : Fin k → ℕ) (y : ℕ)
    (J : Finset (Fin k)) (hs : J ⊆ through e y) :
    cost c e y ≤ (∑ i ∈ J, (c i * 3^(e i)).natAbs) +
      ((through e y).card-J.card)*3^(W+y) := by
  unfold cost
  rw [← sum_sdiff hs,add_comm]
  refine Nat.add_le_add_left ?_ _
  rw [← card_sdiff_of_subset hs]
  calc
    _ ≤ ∑ _i ∈ through e y \ J, 3^(W+y) := by
      apply sum_le_sum
      intro i hi
      have h : e i ≤ y := (mem_filter.mp (mem_sdiff.mp hi).1).2
      rw [Int.natAbs_mul,Int.natAbs_pow,pow_add]
      exact Nat.mul_le_mul (hc i) (Nat.pow_le_pow_right (by decide) h)
    _ = _ := by simp

theorem packed_cost (hf : Uniform P f 1)
    (he : total P f = ∑ i, c i * 3^(e i)) (hc : ∀ i, (c i).natAbs ≤ 3^W)
    {s : ℕ} (hs : W+1 ≤ s) (S : Finset ℕ) (hS : S ⊆ P) (hd : Separated s S)
    (y : ℕ) (ht : Top S y) :
    S.card ≤ (through e y).card ∧
    cost c e y ≤ ((through e y).card-S.card+2)*3^(W+y) := by
  induction S using Finset.strongInductionOn generalizing y with
  | _ S ih =>
    have hy : 3^y < 2*cost c e y := half_cost hf he (hS ht.1)
    let T := S.erase y
    have hT : T ⊆ S := erase_subset _ _
    have htcard : T.card+1 = S.card := card_erase_add_one ht.1
    by_cases hn : T.Nonempty
    · obtain ⟨x,hx⟩ := top_exists hn
      have hx' : x+s < y :=
        hd x (hT hx.1) y ht.1 (lt_of_le_of_ne (ht.2 _ (hT hx.1)) (mem_erase.mp hx.1).1)
      obtain ⟨hcnt,hm⟩ := ih T (erase_ssubset ht.1) (Subset.trans hT hS)
        (fun i hi j hj => hd i (hT hi) j (hT hj)) x hx
      have hsub : through e x ⊆ through e y := by
        intro i hi
        have := (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨mem_univ _,by omega⟩
      have hle := card_le_card hsub
      have step := add_cost hc e y (through e x) hsub
      change cost c e y ≤ cost c e x + _ at step
      have hgap : 4*3^(W+x) ≤ (3:ℕ)^y := by
        calc
          _ ≤ 3^2 * 3^(W+x) := Nat.mul_le_mul_right _ (by decide)
          _ = 3^(2+(W+x)) := (pow_add _ _ _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
      have hcnty : S.card ≤ (through e y).card := by
        by_contra! h
        rw [show (through e y).card-(through e x).card = 0 by omega, zero_mul,add_zero] at step
        rw [show (through e x).card - T.card = 0 by omega] at hm
        omega
      refine ⟨hcnty,?_⟩
      have hu : 2*3^(W+x) ≤ (3:ℕ)^(W+y) :=
        le_trans (by omega : 2*3^(W+x) ≤ (3:ℕ)^y) (Nat.pow_le_pow_right (by decide) (by omega))
      have hxsmall : cost c e x ≤ ((through e x).card-T.card+1)*3^(W+y) := by
        apply hm.trans
        apply le_trans _ (Nat.mul_le_mul_left _ hu)
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      apply step.trans
      apply le_trans (Nat.add_le_add_right hxsmall _)
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    · have h0 : T.card = 0 := by simp [not_nonempty_iff_eq_empty.mp hn]
      have hh : cost c e y ≤ (through e y).card * 3^(W+y) := by
        simpa using add_cost hc e y ∅ (empty_subset _)
      have h1 : 0 < (through e y).card := by
        by_contra! h
        rw [show (through e y).card = 0 by omega,zero_mul] at hh
        rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hy
        exact Nat.not_lt_zero _ hy
      exact ⟨by omega,hh.trans (Nat.mul_le_mul_right _ (by omega))⟩

theorem normalization (hf : Uniform P f 1)
    (he : total P f = ∑ i, c i * 3^(e i)) (hc : ∀ i, (c i).natAbs ≤ 3^W)
    {s : ℕ} (hs : W+1 ≤ s) : packing P s ≤ k := by
  obtain ⟨S,hS,hd,eq⟩ := packing_attained P s
  rw [eq]
  by_cases hn : S.Nonempty
  · obtain ⟨y,hy⟩ := top_exists hn
    exact (packed_cost hf he hc hs S hS hd y hy).1.trans
      (by simpa using card_le_univ (through e y))
  simp [not_nonempty_iff_eq_empty.mp hn]

end Ternary.Signed
