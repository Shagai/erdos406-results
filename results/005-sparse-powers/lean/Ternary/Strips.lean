import Ternary.ScalePackingBasic
import Ternary.Cuts

/-! Separated witnesses in the absence of a cut. -/
namespace Ternary.Scale
open Finset Word
variable {S P Q : Finset ℕ} {a z l r m h : ℕ}

theorem glue (hp : P ⊆ S) (hq : Q ⊆ S) (hs : ∀ i ∈ P, ∀ j ∈ Q, i + a < j) :
    packing P a + packing Q a ≤ packing S a := by
  obtain ⟨U,hu,du,eu⟩ := packing_attained P a
  obtain ⟨V,hv,dv,ev⟩ := packing_attained Q a
  have hd : Disjoint U V := by
    refine disjoint_left.mpr fun i hi hj => ?_
    have := hs i (hu hi) i (hv hj)
    omega
  rw [eu,ev,← card_union_of_disjoint hd]
  apply card_le_packing (union_subset (Subset.trans hu hp) (Subset.trans hv hq))
  intro i hi j hj hij
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact du _ hi _ hj hij
  · exact hs _ (hu hi) _ (hv hj)
  · have := hs _ (hu hj) _ (hv hi)
    omega
  · exact dv _ hi _ hj hij

theorem prepend (hz : z ∈ S) (hp : P ⊆ S) (hs : ∀ i ∈ P, z + a < i) :
    1 + packing P a ≤ packing S a := by
  have hl : 1 ≤ packing {z} a := packing_pos (singleton_nonempty z) a
  exact le_trans (Nat.add_le_add_right hl _) (glue (singleton_subset_iff.mpr hz) hp
    (by simpa using hs))

theorem append (hz : z ∈ S) (hp : P ⊆ S) (hs : ∀ i ∈ P, i + a < z) :
    packing P a + 1 ≤ packing S a := by
  have hl : 1 ≤ packing {z} a := packing_pos (singleton_nonempty z) a
  exact le_trans (Nat.add_le_add_left hl _) (glue hp (singleton_subset_iff.mpr hz)
    (by simpa using hs))

theorem strips (F : ℕ → ℕ → Prop)
    (witness : ∀ i < m, ∃ x ∈ S, F i x)
    (gap : ∀ i j, i < j → ∀ x y, F i x → F j y → x+a < y ∨ y+a < x) :
    m ≤ packing S a := by
  choose f hf hg using fun i : Fin m => witness i i.isLt
  have apart : ∀ i j, i ≠ j → f i + a < f j ∨ f j + a < f i := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact gap _ _ h _ _ (hg i) (hg j)
    · exact (gap _ _ h _ _ (hg j) (hg i)).symm
  have inj : Function.Injective f := by
    intro i j e
    by_contra h
    have := apart i j h
    omega
  have hc : (univ.image f).card = m := by simp [card_image_of_injective _ inj]
  apply le_trans (le_of_eq hc.symm)
  apply card_le_packing
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hf i
  · intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    have := apart i j (by rintro rfl; omega)
    omega

def left (S : Finset ℕ) (z a : ℕ) := S.filter (· + a < z)
def right (S : Finset ℕ) (z a : ℕ) := S.filter (z + a < ·)

theorem no_left (hl : ¬ ∃ k, z ≤ k + m*(a+h) ∧ k ≤ z ∧ Cut S k h) :
    m ≤ packing (left (near S z (m*(a+h)) r) z a) a := by
  let G := a+h
  change m ≤ packing (left (near S z (m*G) r) z a) a
  apply strips (fun i x => x+i*G+a < z ∧ z < x+(i+1)*G)
  · intro i hi
    have e : (i+1)*G ≤ m*G := Nat.mul_le_mul_right G hi
    have ee : (i+1)*G = i*G+a+h := by rw [Nat.succ_mul]; unfold G; omega
    let k := z-(i*G+a)
    have hn : ¬ Cut S k h := fun hc => hl ⟨k,by change z ≤ k + m*G; omega,by omega,hc⟩
    unfold Cut at hn
    push Not at hn
    obtain ⟨x,hx,hx',hx''⟩ := hn
    refine ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨hx,?_,?_⟩,?_⟩,?_,?_⟩ <;> omega
  · intro i j hij x y hx hy
    have ht : (i+1)*G ≤ j*G := Nat.mul_le_mul_right G hij
    right
    omega

theorem no_right (hh : 0 < h) (hr : ¬ ∃ k, z < k ∧ k ≤ z+m*(a+h) ∧ Cut S k h) :
    m ≤ packing (right (near S z l (m*(a+h))) z a) a := by
  let G := a+h
  have hz : 0 < G := by unfold G; omega
  change m ≤ packing (right (near S z l (m*G)) z a) a
  apply strips (fun i x => z+i*G+a < x ∧ x < z+(i+1)*G)
  · intro i hi
    have e : (i+1)*G ≤ m*G := Nat.mul_le_mul_right G hi
    have ee : (i+1)*G = i*G+a+h := by rw [Nat.succ_mul]; unfold G; omega
    have epos : 0 < (i+1)*G := Nat.mul_pos (by omega) (by omega)
    have hn : ¬ Cut S (z+(i+1)*G) h := fun hc => hr ⟨_,by omega,by change _ ≤ z+m*G; omega,hc⟩
    unfold Cut at hn
    push Not at hn
    obtain ⟨x,hx,hx',hx''⟩ := hn
    refine ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨hx,?_,?_⟩,?_⟩,?_,?_⟩ <;> omega
  · intro i j hij x y hx hy
    have ht : (i+1)*G ≤ j*G := Nat.mul_le_mul_right G hij
    left
    omega

end Ternary.Scale
