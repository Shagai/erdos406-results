import Cantor.ThreeDistances

/-! A second use of a level is witnessed by two separated pairs of slopes. -/
noncomputable section
namespace TritCantor.Extra
open Finset Erdos406Lab.Pressure Delay
open scoped Classical

variable {α : Type} {S : Finset α} {F : α → Form} {D : Finset ℕ}

def Repeated (S : Finset α) (F : α → Form) (D : Finset ℕ) : Prop :=
  ∃ r ∈ D, ∃ l ∈ D, r < l ∧ ∃ f ∈ S, ∃ g ∈ S, ∃ h ∈ S, ∃ d ∈ S,
    Gap (F g) (F f) r ∧ Gap (F h) (F f) l ∧ Gap (F d) (F g) l

theorem few (hd : Spread S F D) (ht : ∀ k ∈ D, ¬Trident S F k)
    (hn : ¬Repeated S F D) : S.card ≤ D.card+1 := by
  induction D using Finset.induction_on_max generalizing S with
  | h0 =>
    rw [card_empty,zero_add]
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ne
    obtain ⟨k,hk,_⟩ := hd a ha b hb ne
    simp at hk
  | step l D hm ih =>
    have smaller (T : Finset α) (hT : T ⊆ S)
        (skip : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ¬Gap (F a) (F b) l) :
        T.card ≤ D.card+1 := by
      apply ih
      · intro a ha b hb ne
        obtain ⟨k,hk,e⟩ := hd a (hT ha) b (hT hb) ne
        rcases mem_insert.mp hk with rfl|hk
        · exact False.elim (skip a ha b hb ne e)
        exact ⟨k,hk,e⟩
      · rintro k hk ⟨a,ha,b,hb,c,hc,h⟩
        exact ht k (mem_insert_of_mem hk) ⟨a,hT ha,b,hT hb,c,hT hc,h⟩
      · rintro ⟨r,hr,k,hk,e,f,hf,g,hg,h,hh,d,he,H⟩
        exact hn ⟨r,mem_insert_of_mem hr,k,mem_insert_of_mem hk,e,
          f,hT hf,g,hT hg,h,hT hh,d,hT he,H⟩
    rw [card_insert_of_not_mem (fun h => lt_irrefl l (hm _ h))]
    by_cases pair : ∃ f ∈ S, ∃ h ∈ S, Gap (F h) (F f) l
    · obtain ⟨f,hf,h,hh,q⟩ := pair
      have step : (S.erase f).card ≤ D.card+1 := by
        apply smaller _ (erase_subset _ _)
        intro a ha b hb _ ab
        have close (g d : α) (hg : g ∈ S.erase f) (hd' : d ∈ S.erase f)
            (dg : Gap (F d) (F g) l) : Gap (F g) (F f) l := by
          obtain ⟨ne,hg'⟩ := mem_erase.mp hg
          obtain ⟨r,hr,e⟩ := hd g hg' f hf ne
          rcases mem_insert.mp hr with rfl|hr
          · exact e
          exact False.elim (hn ⟨r,mem_insert_of_mem hr,l,mem_insert_self _ _,hm _ hr,
            f,hf,g,hg',h,hh,d,(mem_erase.mp hd').2,e,q,dg⟩)
        exact ht l (mem_insert_self _ _) ⟨a,(mem_erase.mp ha).2,b,(mem_erase.mp hb).2,
          f,hf,ab,close a b ha hb (gap_rev ab),close b a hb ha ab⟩
      rw [card_erase_of_mem hf] at step
      omega
    have q := smaller S (Subset.refl _) (fun a ha b hb _ ab => pair ⟨b,hb,a,ha,ab⟩)
    omega

theorem repeated (h : Valid S F) (ht : ∀ k ∈ Levels S F, ¬Trident S F k)
    (hc : 5 ≤ S.card) (hd : (Levels S F).card+1 < S.card) :
    Repeated S F (Levels S F) ∧ 3 ≤ (Levels S F).card := by
  refine ⟨by_contra fun hn => (not_le.mpr hd) (few (level_data h).1 ht hn),?_⟩
  have cap := binary_leaves (level_data h).1 ht
  by_contra! lt
  have q := Nat.pow_le_pow_right (by decide : 0 < 2) (show (Levels S F).card ≤ 2 by omega)
  omega

end TritCantor.Extra
