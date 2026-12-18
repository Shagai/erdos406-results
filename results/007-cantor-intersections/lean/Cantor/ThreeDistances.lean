import Cantor.Padded

/-! A uniform strict bound when a doubling pair has a third distance. -/
noncomputable section
namespace TritCantor.Extra
open Finset Erdos406Lab.Pressure
open scoped Classical

theorem place {r k : ℤ} (hr : 0 < r) (hk : 0 < k) (e : k ≠ r) (f : k ≠ r+r) :
    ∃ h : Plan, h.r=r ∧ h.s=r+r ∧ h.k=k := by
  rcases lt_or_gt_of_ne e with a|a
  · refine ⟨⟨r,r+r,k,r-k,r+r-k,false,hr,rfl,hk,by omega,by omega,
      .inl ?_,?_,by simp,fun _ => by omega⟩,rfl,rfl,rfl⟩
    all_goals simp only [abs_eq_max_neg]; omega
  rcases lt_or_gt_of_ne f with b|b
  · refine ⟨⟨r,r+r,k,k-r,r+r-k,true,hr,rfl,hk,by omega,by omega,
      .inl ?_,?_,fun _ => ?_,by simp⟩,rfl,rfl,rfl⟩
    all_goals simp only [abs_eq_max_neg]; omega
  · refine ⟨⟨r,r+r,k,k-(r+r),k-r,false,hr,rfl,hk,by omega,by omega,
      .inr ?_,?_,by simp,fun _ => by omega⟩,rfl,rfl,rfl⟩
    all_goals simp only [abs_eq_max_neg]; omega

theorem count {D : Finset ℤ} {r k : ℤ} {M : ℕ}
    (hr : 0 < r) (hk : 0 < k) (e : k ≠ r) (f : k ≠ r+r)
    (a : r ∈ D) (b : r+r ∈ D) (c : k ∈ D) (u : r+r ≤ M) (v : k ≤ M) (n : ℕ) :
    (((sites n).powerset.filter (fun A => avoids D A A)).card : ℝ) ≤ L ^ n * L ^ M := by
  obtain ⟨h,x,y,z⟩ := place hr hk e f
  let G := (sites n).powerset.filter (fun A => avoids D A A)
  let g := fun A => ∏ i ∈ sites (n+M), W h A i
  have mass (A) (ha : A ∈ G) : g A = 1 := by
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    exact padded h (by rw [x];exact a) (by rw [y];exact b) (by rw [z];exact c)
      (by omega) (by omega) (mem_powerset.mp h1) h2
  calc
    _ = ∑ _ ∈ G, (1:ℝ) := by simp [G]
    _ = ∑ A ∈ G, g A := sum_congr rfl fun A ha => (mass A ha).symm
    _ ≤ ∑ A ∈ (sites n).powerset, g A :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => prod_nonneg fun _ _ => nonneg _ _ _ _ _ _ _)
    _ ≤ _ := total h n M

theorem growth {X : Set Z3} {w : Form} {r k : ℕ}
    (hw : Works w X) (hr : 0 < r) (hk : 0 < k) (e : k ≠ r) (f : k ≠ r+r)
    (br : Block X r) (bs : Block X (r+r)) (bk : Block X k) :
    Growth X L (L ^ max (r+r) k) := by
  let D : Finset ℤ := {↑r,↑(r+r),↑k}
  have hd : ∀ j ∈ D, 0 < j ∧ Block X j.toNat := by
    intro j hj
    simp only [D,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact ⟨by omega,by simpa⟩
    · exact ⟨by omega,by simpa⟩
    · exact ⟨by omega,by simpa⟩
  refine growth_of_samples (pow_pos lpos _) ?_
  intro S m n hs hp
  have h := marking hw hs hd (fun _ h => (mem_sites.mp h).1) hp
  refine le_trans ?_ (count (D:=D) (r:=r) (k:=k) (by omega) (by omega) (by omega) (by omega)
    (by simp [D]) (by simp [D]) (by simp [D]) (by omega) (by omega) n)
  apply Nat.cast_le.mpr
  refine h.trans (card_le_card ?_)
  intro A hA
  obtain ⟨h1,_,_,h2⟩ := mem_patterns.mp hA
  exact mem_filter.mpr ⟨mem_powerset.mpr h1,h2⟩

theorem higher {d : ℕ} {t : ℝ} (hd : d ≤ 5) (ht : DistanceRate d 1 t) : L < t := by
  by_contra! e
  have ha : 0 ≤ t^2-1-1 := by linarith [ht.2.2.1]
  have hb : t^(2*d-1) ≤ L^9 :=
    (pow_le_pow_left ht.2.1.le e _).trans (pow_le_pow_right (by norm_num [L]) (by omega))
  have q := mul_le_mul_of_nonneg_right (sub_le_sub_right (sub_le_sub_right
    (pow_le_pow_left ht.2.1.le e 2) 1) 1) (show 0 ≤ L^9 from (pow_pos lpos _).le)
  have qq := (mul_le_mul_of_nonneg_left hb ha).trans q
  rw [ht.2.2.2] at qq
  norm_num [L] at qq

end TritCantor.Extra
