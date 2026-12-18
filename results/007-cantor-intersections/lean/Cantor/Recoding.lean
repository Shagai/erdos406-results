import Cantor.Telescope

/-! A pair of nested subsets encodes each record. Paying a fixed amount
per exceptional position absorbs the sum over all possible records. -/
noncomputable section
namespace TritCantor.Delay
open Finset
open scoped Classical

noncomputable def Sys.extra (D : Sys) (x : Z3) (I : Finset ℕ) :=
  (D.faults x I).filter (fun i => large (D.r x i))

variable {D : Sys} {x y : Z3} {i b n : ℕ} {I : Finset ℕ} {X : Set Z3} {S : Finset Z3}

theorem Valid.extra_iff (v : Valid D X) (hx : x ∈ X) (hi : i ∈ I) :
    i ∈ D.extra x I ↔ large (D.r x i) := by
  rw [Sys.extra,mem_filter]
  refine ⟨And.right,fun h => ⟨mem_filter.mpr ⟨hi,?_⟩,h⟩⟩
  intro ho
  have := v.ranges hx i
  have := ho.1
  unfold large at h
  omega

theorem Valid.common (v : Valid D X) (hs : ↑S ⊆ X) (I A B : Finset ℕ) :
    Common D ((S.filter (fun x => D.faults x I = A)).filter
      (fun x => D.extra x I = B)) I := by
  intro x hx y hy i hi
  obtain ⟨hx,hxB⟩ := mem_filter.mp hx
  obtain ⟨hy,hyB⟩ := mem_filter.mp hy
  obtain ⟨hx,hxA⟩ := mem_filter.mp hx
  obtain ⟨hy,hyA⟩ := mem_filter.mp hy
  constructor
  · have e : i ∈ D.faults x I ↔ i ∈ D.faults y I := by rw [hxA,hyA]
    apply not_iff_not.mp
    simpa [Sys.faults,hi] using e
  rw [← v.extra_iff (hs hx) hi,← v.extra_iff (hs hy) hi,hxB,hyB]

theorem aggregate (S : Finset Z3) (I : Finset ℕ) (A B : Z3 → Finset ℕ)
    (hA : ∀ x ∈ S, A x ⊆ I) (hB : ∀ x ∈ S, B x ⊆ A x) (cost : Z3 → ℝ)
    {c L : ℝ} (hc : 0 ≤ c)
    (bound : ∀ p q, (∑ x ∈ (S.filter (fun x => A x = p)).filter (fun x => B x = q),
      cost x) ≤ L) :
    (∑ x ∈ S, c^(A x).card * cost x) ≤ (2*c+1)^I.card * L := by
  have h₁ : ∀ x ∈ S, A x ∈ I.powerset := fun x hx => mem_powerset.mpr (hA x hx)
  rw [← sum_fiberwise_of_maps_to h₁, ← sum_pow_mul_eq_add_pow (2*c) 1 I,sum_mul]
  apply sum_le_sum
  intro p _
  let T := S.filter (fun x => A x = p)
  have h₂ : ∀ x ∈ T, B x ∈ p.powerset := by
    intro x hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    exact mem_powerset.mpr (e ▸ hB x h)
  have h₃ : (∑ x ∈ T, c^(A x).card * cost x) = c^p.card * ∑ x ∈ T, cost x := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2]
  have h₄ : (∑ x ∈ T, cost x) ≤ (2:ℝ)^p.card * L := by
    rw [← sum_fiberwise_of_maps_to h₂]
    have h := sum_le_sum (s:=p.powerset) (fun q _ => bound p q)
    rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat] at h
    exact h
  rw [h₃,one_pow,mul_one,mul_pow,mul_comm ((2:ℝ)^p.card),mul_assoc]
  exact mul_le_mul_of_nonneg_left h₄ (pow_nonneg hc _)

def catalog : ℝ := 1/256
def recordRate : ℝ := G/(2*catalog+1)

theorem Valid.record_sum (v : Valid D X) (hs : ↑S ⊆ X) (hp : Within S (Ico b (b+n))) :
    (∑ x ∈ S, loss^(D.m+2*D.k) * recordRate^n *
       (loss^2*catalog)^(D.faults x (Ico b (b+n))).card) ≤ 4^D.k*K^n := by
  let I := Ico b (b+n)
  let path := fun x => loss^(D.m+2*D.k) * G^n * (loss^2)^(D.faults x I).card
  have h := aggregate S I (fun x => D.faults x I) (fun x => D.extra x I)
    (fun _ _ => filter_subset _ _) (fun _ _ => filter_subset _ _) path
    (show 0 ≤ catalog by unfold catalog;norm_num) (L:=4^D.k*K^n)
    (fun p q => v.fixed_sum (fun _ h => hs (mem_filter.mp (mem_filter.mp h).1).1)
      (Within.mono (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1) hp) (v.common hs I p q))
  have hi : I.card = n := by dsimp only [I];rw [Nat.card_Ico,Nat.add_sub_cancel_left]
  rw [hi] at h
  have hc : 0 < 2*catalog+1 := by unfold catalog;norm_num
  apply le_of_mul_le_mul_left _ (pow_pos hc n)
  rw [mul_sum]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) h
  intro x _
  dsimp only [path,I,recordRate]
  rw [div_pow,mul_pow]
  have he : (2*catalog+1)^n ≠ 0 := (pow_pos hc n).ne'
  field_simp
  ring

end TritCantor.Delay
