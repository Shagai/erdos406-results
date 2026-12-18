import BinomialDescent.Ordinary

/-!
Subsets are finite sets of ordinary positions. In particular there is no
choice of a hidden enumeration or a multiset of repeated powers.
-/

namespace BinomialDescent

private noncomputable def lower (S : Finset ℕ) := (S.erase 0).image (fun x : ℕ => x - 1)

private theorem sum_step (S : Finset ℕ) :
    (∑ i ∈ S, 3^i : ℕ) =
      3 * (∑ i ∈ lower S, 3^i : ℕ) + (if 0 ∈ S then 1 else 0) := by
  have h : 3 * (∑ i ∈ lower S, 3^i : ℕ) = ∑ i ∈ S.erase 0, 3^i := by
    unfold lower
    have hinj : ∀ x ∈ S.erase 0, ∀ y ∈ S.erase 0, x - 1 = y - 1 → x = y := by
      intro x hx y hy he
      have := (Finset.mem_erase.mp hx).1
      have := (Finset.mem_erase.mp hy).1
      omega
    rw [Finset.sum_image hinj, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have := (Finset.mem_erase.mp hi).1
    rw [← pow_succ', show i - 1 + 1 = i by omega]
  rw [h]
  by_cases hz : 0 ∈ S
  · rw [if_pos hz]
    simpa using (Finset.sum_erase_add S (fun i => (3:ℕ)^i) hz).symm
  · rw [if_neg hz, Finset.erase_eq_of_not_mem hz, add_zero]

theorem picks_sums {S T : Finset ℕ} (h : T ⊆ S) :
    Picks (∑ i ∈ S, 3^i) (∑ i ∈ T, 3^i) := by
  suffices ∀ k : ℕ, ∀ U V : Finset ℕ, V ⊆ U → (∀ x ∈ U, x < k) →
      Picks (∑ i ∈ U, 3^i) (∑ i ∈ V, 3^i) by
    apply this ((∑ i ∈ S, i) + 1) S T h
    intro i hi
    exact Nat.lt_succ_of_le (Finset.single_le_sum (f := fun j : ℕ => j)
      (fun _ _ => Nat.zero_le _) hi)
  intro k
  induction k with
  | zero =>
    intro U V hsub hk
    have he : U = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr
      (fun i hi => (Nat.not_lt_zero i) (hk i hi))
    have hv : V = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr
      (fun i hi => (Nat.not_lt_zero i) (hk i (hsub hi)))
    rw [he, hv, Finset.sum_empty]
    exact Picks.zero
  | succ k ih =>
    intro U V hsub hk
    have hlow : lower V ⊆ lower U := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj
      exact Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨hne,hsub hm⟩,rfl⟩
    have hbound : ∀ i ∈ lower U, i < k := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj
      have := hk j hm
      omega
    rw [sum_step U, sum_step V]
    refine Picks.next (ih _ _ hlow hbound) (by split <;> omega) ?_
    by_cases hv : 0 ∈ V
    · rw [if_pos hv, if_pos (hsub hv)]
    · rw [if_neg hv]; exact Nat.zero_le _

/-- Every word in the ordinary digit convention has a finite support. -/
theorem support_exists {N : ℕ} (hc : Nat.digits 3 N ⊆ [0, 1]) :
    ∃ S : Finset ℕ, (∑ i ∈ S, 3^i : ℕ) = N := by
  rw [digits_iff_clean] at hc
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hz : N = 0
    · exact ⟨∅, by simp [hz]⟩
    obtain ⟨S,hs⟩ := ih (N/3) (by omega) (clean_tail hc)
    have ht : (∑ i ∈ S.image Nat.succ, 3^i : ℕ) = 3 * (N/3) := by
      rw [Finset.sum_image (fun _ _ _ _ e => Nat.succ.inj e), ← hs, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => pow_succ' 3 i)
    have d : N % 3 ≤ 1 := by simpa using hc 0
    by_cases he : N % 3 = 0
    · exact ⟨S.image Nat.succ, by omega⟩
    · refine ⟨insert 0 (S.image Nat.succ), ?_⟩
      rw [Finset.sum_insert (by simp), pow_zero, ht]
      omega

/-- No nonempty proper subset of the powers in any such expansion can
supply a multiple of the claimed step size. -/
theorem first_no_subsum {n : ℕ} (hn : 8 < n) (hc : Nat.digits 3 (2^n) ⊆ [0, 1])
    (hfirst : ∀ k : ℕ, 8 < k → k < n → ¬ Nat.digits 3 (2^k) ⊆ [0, 1])
    {S T : Finset ℕ} (hs : (∑ i ∈ S, 3^i : ℕ) = 2^n)
    (ht : T.Nonempty) (hp : T ⊂ S) :
    ¬ 2^(n-14) ∣ (∑ i ∈ T, 3^i : ℕ) := by
  intro hg
  obtain ⟨i,hi,hi'⟩ := Finset.exists_of_ssubset hp
  have hj : 0 < (∑ i ∈ T, 3^i : ℕ) :=
    Finset.sum_pos (fun _ _ => Nat.pow_pos (by decide)) ht
  have hlt : (∑ i ∈ T, 3^i : ℕ) < (∑ i ∈ S, 3^i : ℕ) :=
    Finset.sum_lt_sum_of_subset hp.1 hi hi' (Nat.pow_pos (by decide))
      (fun _ _ _ => Nat.zero_le _)
  have hmod := (picks_sums hp.1).mod_three
  rw [hs] at hmod hlt
  have hbad := first_divisible hn hc hfirst hj hlt hg
  omega

end BinomialDescent
