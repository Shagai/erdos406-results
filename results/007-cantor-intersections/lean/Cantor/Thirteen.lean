import Cantor.Quartets
import Cantor.Recurrence

/-! Equality with only two levels. The four multipliers are 1,4,10,13. -/
noncomputable section
namespace TritCantor.Thirteen
open Finset Erdos406Lab.Pressure
open scoped Classical ENNReal

def Y := {x : Z3 | Clean x ∧ Clean (4*x) ∧ Clean (10*x) ∧ Clean (13*x)}
variable {t : ℝ} {y : Z3}

theorem growth (ht : DistanceRate 3 1 t) : Growth Y t (t^2) := by
  have w : Works identityForm Y := fun x hx => by
    simpa [Form.atPoint,identityForm] using (hx.1 : Clean x)
  have v : Works (plusForm 1 (by decide)) Y := fun x hx => by
    norm_num [plusForm,Form.atPoint]
    exact hx.2.1
  have u : Works (plusForm 2 (by decide)) Y := fun x hx => by
    norm_num [plusForm,Form.atPoint]
    exact hx.2.2.1
  simpa only [pow_one] using Paired.double_growth w (by decide : 0 < 1)
    (block_pair w v (by decide) (id_gap _ _)) (block_pair w u (by decide) (id_gap _ _)) ht

theorem left (h : y ∈ Y) : 3*y ∈ Y := by
  have aux (m : Z3) (hm : Clean (m*y)) : Clean (m*(3*y)) := by
    rw [mul_left_comm]
    simpa using Blocks.clear_join (a:=0) (d:=1) (by decide) (by decide) hm
  exact ⟨by simpa using aux 1 (by simpa using h.1),aux _ h.2.1,aux _ h.2.2.1,aux _ h.2.2.2⟩

theorem right (h : y ∈ Y) : 1+3^3*y ∈ Y := by
  have aux (m : ℕ) (hm : m*1 < 3^3) (hd : ∀ i : Fin 3, m*1/3^i.val%3 ≤ 1)
      (hc : Clean (↑m*y)) : Clean (↑m*(1+3^3*y)) := by
    simpa using (Blocks.clean_mul (y:=y) m hm hd).mpr hc
  refine ⟨?_,?_,?_,?_⟩
  · simpa using Blocks.clear_join (a:=1) (d:=3) (by decide) (by decide) h.1
  · simpa only [Nat.cast_ofNat] using aux 4 (by decide) (by decide) (by simpa using h.2.1)
  · simpa only [Nat.cast_ofNat] using aux 10 (by decide) (by decide) (by simpa using h.2.2.1)
  · simpa only [Nat.cast_ofNat] using aux 13 (by decide) (by decide) (by simpa using h.2.2.2)

theorem lower (n : ℕ) :
    (boxes Y (n+2)).card+(boxes Y n).card ≤ (boxes Y (n+3)).card := by
  let L := (boxes Y (n+2)).image (fun u => 3*u)
  let R := (boxes Y n).image (fun u => 1+27*u)
  have dl : L.card = (boxes Y (n+2)).card := card_image_iff.mpr (by
    intro x _ y _ h
    dsimp at h
    omega)
  have dr : R.card = (boxes Y n).card := card_image_iff.mpr (by
    intro x _ y _ h
    dsimp at h
    omega)
  have dis : Disjoint L R := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    obtain ⟨z,_,h⟩ := mem_image.mp hy
    omega
  rw [← dl,← dr,← card_union_of_disjoint dis]
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨y,hy,rfl⟩ := mem_boxes.mp ha
    exact mem_boxes.mpr ⟨_,left hy,Blocks.left_pre _ (n+2)⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  obtain ⟨y,hy,rfl⟩ := mem_boxes.mp ha
  refine mem_boxes.mpr ⟨_,right hy,?_⟩
  simpa only [Nat.cast_one,show (3:ℕ)^3 = 27 by rfl,Nat.add_comm 3 n] using
    Blocks.join_pre (a:=1) (d:=3) (by decide) y n

theorem thick (ht : DistanceRate 3 1 t) : Thick Y t (t^2) := by
  have hp := ht.2.1
  refine ⟨by positivity,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_lt n 2 with h|h
    · have pos := card_pos.mpr (show (boxes Y n).Nonempty from
        ⟨_,mem_boxes.mpr ⟨0,by simp [Y,Clean,trit,pre],rfl⟩⟩)
      exact (pow_le_pow_right (rate_one ht).le h).trans (le_mul_of_one_le_left (by positivity)
        (by exact_mod_cast (show 1 ≤ (boxes Y n).card from pos)))
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
    have hi := add_le_add (ih (m+2) (by omega)) (ih m (by omega))
    have hc : t^(m+3) = t^(m+2)+t^m := by
      rw [pow_add,pow_add,Paired.cubic ht,mul_add,mul_one]
    rw [hc]
    rw [← add_mul] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast lower m) (by positivity))

theorem dimensions (ht : DistanceRate 3 1 t) :
    dimH Y = exponent t ∧ packDim Y = exponent t ∧ boxDim Y = exponent t ∧
    assouadDim Y = exponent t := by
  have c : IsCompact Y := by
    change IsCompact (cantorSet ∩ ((fun x : Z3 => 4*x) ⁻¹' cantorSet ∩
      ((fun x : Z3 => 10*x) ⁻¹' cantorSet ∩ (fun x : Z3 => 13*x) ⁻¹' cantorSet)))
    exact (closed_clean.inter ((closed_clean.preimage (continuous_const.mul continuous_id)).inter
      ((closed_clean.preimage (continuous_const.mul continuous_id)).inter
      (closed_clean.preimage (continuous_const.mul continuous_id))))).isCompact
  exact same_dimensions ((growth ht).assouad (rate_one ht))
    (exact_dimension (growth ht) (thick ht) (rate_one ht) c)

end TritCantor.Thirteen
