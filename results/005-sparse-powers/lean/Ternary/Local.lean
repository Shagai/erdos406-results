import Ternary.Blocks

namespace Ternary.Scale
open Finset Word
variable {P Q S : Finset ℕ} {a t z k h m l r : ℕ}

theorem two_sides (hz : z ∈ S) :
    packing (left S z a) a + 1 + packing (right S z a) a ≤ packing S a := by
  let U := insert z (left S z a)
  have hg : packing U a + packing (right S z a) a ≤ packing S a := by
    apply glue (insert_subset hz (filter_subset _ _)) (filter_subset _ _)
    intro i hi j hj
    have h' := (mem_filter.mp hj).2
    rcases mem_insert.mp hi with rfl|hi
    · exact h'
    have := (mem_filter.mp hi).2
    omega
  exact le_trans (Nat.add_le_add_right (append (mem_insert_self z _)
    (subset_insert _ _) (fun _ hi => (mem_filter.mp hi).2)) _) hg

theorem right_two (hu : ∃ i, i ∈ P ∧ i ∈ Q ∧ i ≤ z) :
    2 + packing (right (P ∪ Q) z a) a ≤ packing P a + packing Q a := by
  obtain ⟨i,hi,hj,hiz⟩ := hu
  have step (S : Finset ℕ) (hs : i ∈ S) : 1 + packing (right S z a) a ≤ packing S a := by
    apply prepend hs (filter_subset _ _)
    intro j hj
    have := (mem_filter.mp hj).2
    omega
  have hsub : right (P ∪ Q) z a = right P z a ∪ right Q z a := filter_union _ _ _
  rw [hsub]
  have he := packing_union_le (right P z a) (right Q z a) a
  have hp := step P hi
  have hq := step Q hj
  omega

/-- Arithmetic interface to the strip argument. It is proved for ordinary
digits and for balanced digits with independently cleared denominators. -/
def Ready (P Q : Finset ℕ) (a h t : ℕ) : Prop :=
  0 < h ∧ ∀ z ∈ P ∪ Q, ∀ l r : ℕ,
    (∀ i, z ≤ i+l → i ≤ z → Cut (P ∪ Q) i h →
      ∃ u, u ∈ near P z l r ∧ u ∈ near Q z l r ∧ u ≤ z) ∧
    (∀ k, z < k → k ≤ z+r → Cut (P ∪ Q) k h → 0 < packing (near Q z l r) a) ∧
    ((∃ i, z ≤ i+l ∧ i ≤ z ∧ Cut (P ∪ Q) i h) →
      (∃ k, z < k ∧ k ≤ z+r ∧ Cut (P ∪ Q) k h) →
      1 ≤ packing (near P z l r) a ∧ 2 ≤ packing (near Q z l r) a ∧
      t+3 ≤ packing (near P z l r) a + packing (near Q z l r) a)

theorem ready {f g : ℕ → ℕ} {v : ℕ} (hf : Good P f) (hg : Good Q g) (he : val Q g = 2^v * val P f)
    (ha : 3^(a+1) ≤ 2^v) (hh : 2^v * 3 ≤ 3^h) (hb : Block v a t) : Ready P Q a h t := by
  have hpos : 0 < h := by
    by_contra! e
    rw [show h = 0 by omega,pow_zero] at hh
    have : 0 < 2^v := by positivity
    omega
  exact ⟨hpos,fun _ hz _ _ => ⟨fun _ hi hj hc => left_point hf hg he hz hh hc hi hj,
    fun _ hi hj hc => right_point hf hg he hz hh hc hi hj, both hf hg he hz ha hh hb⟩⟩

/-- Every center gives enough separated trits, unless two empty cuts
isolate an exact pair, in which case we use the whole-word estimate. -/
theorem alternatives (hd : Ready P Q a h t) (hz : z ∈ P ∪ Q)
    (hm : 2 ≤ m) (hl : l = m*(a+h)) (hr : r = (m-1)*(a+h)) :
    let p := packing (near P z l r) a
    let q := packing (near Q z l r) a
    (q = 0 → 2*m ≤ p) ∧ (m+1 ≤ p+q ∨ (1 ≤ p ∧ 2 ≤ q ∧ t+3 ≤ p+q)) := by
  subst l r
  let l := m*(a+h)
  let r := (m-1)*(a+h)
  let U := near P z l r
  let V := near Q z l r
  have hpos := hd.1
  obtain ⟨hpnt,hqp,hboth⟩ := hd.2 z hz l r
  have hu : near (P ∪ Q) z l r = U ∪ V := filter_union _ _ _
  have hc : z ∈ U ∪ V := by rw [← hu]; exact mem_filter.mpr ⟨hz,by omega,by omega⟩
  have hlr := packing_union_le U V a
  have hall := two_sides (a := a) hc
  change (packing V a = 0 → 2*m ≤ packing U a) ∧ _
  by_cases lc : ∃ i, z ≤ i+l ∧ i ≤ z ∧ Cut (P ∪ Q) i h
  · obtain ⟨i,hi,hi',hi''⟩ := lc
    have he' : ∃ u, u ∈ U ∧ u ∈ V ∧ u ≤ z := hpnt i hi hi' hi''
    obtain ⟨u,hu',hv,hu''⟩ := he'
    have hq := packing_pos (show V.Nonempty from ⟨u,hv⟩) a
    refine ⟨by omega,?_⟩
    by_cases rc : ∃ k, z < k ∧ k ≤ z+r ∧ Cut (P ∪ Q) k h
    · exact Or.inr (hboth ⟨i,hi,hi',hi''⟩ rc)
    left
    have hnr := no_right (l := l) hpos rc
    rw [hu] at hnr
    have hrt := right_two (a := a) (P := U) (Q := V) (z := z) ⟨u,hu',hv,hu''⟩
    change m+1 ≤ packing U a + packing V a
    omega
  have hnl := no_left (r := r) lc
  rw [hu] at hnl
  refine ⟨?_,Or.inl ?_⟩
  · intro hq
    have rc : ¬ ∃ k, z < k ∧ k ≤ z+r ∧ Cut (P ∪ Q) k h := by
      rintro ⟨k,hk,hk',hc'⟩
      have ht : 0 < packing V a := hqp k hk hk' hc'
      omega
    have hnr := no_right (l := l) hpos rc
    rw [hu] at hnr
    omega
  · change m+1 ≤ packing U a + packing V a
    omega

theorem short_inequality {p q : ℕ} (hm : 2 ≤ m) (hz : q = 0 → 2*m ≤ p)
    (h : m+1 ≤ p+q ∨ (1 ≤ p ∧ 2 ≤ q ∧ t+3 ≤ p+q)) :
    2*m-1 ≤ p+(m-1)*q := by
  by_cases hq : q = 0
  · have := hz hq
    omega
  have e : (m-1)*q + q = m*q := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  rcases h with h|h
  · have hx := Nat.mul_le_mul_left (m-2) (show 1 ≤ q by omega)
    have he : (m-2)*q + q = (m-1)*q := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, show m-2+1 = m-1 by omega]
    omega
  · have := Nat.mul_le_mul_left (m-1) h.2.1
    omega

end Ternary.Scale
