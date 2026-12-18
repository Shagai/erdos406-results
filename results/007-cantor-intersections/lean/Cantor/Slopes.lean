import Cantor.Dimension

/-! A binary slope tree on d distinct levels has at most 2^d leaves.
A ternary split instead invokes the two-sided blocking estimate. -/
noncomputable section
namespace TritCantor
open scoped Classical
open Finset Erdos406Lab.Pressure

variable {α : Type} {S : Finset α} {F : α → Form} {D : Finset ℕ} {k : ℕ}

def family (S : Finset α) (F : α → Form) : Set Z3 := {x | ∀ a ∈ S, Clean (F a x)}
def Spread (S : Finset α) (F : α → Form) (D : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ k ∈ D, Gap (F a) (F b) k
def Trident (S : Finset α) (F : α → Form) (k : ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Gap (F a) (F b) k ∧ Gap (F a) (F c) k ∧ Gap (F b) (F c) k

def Valid (S : Finset α) (F : α → Form) : Prop :=
  Set.InjOn (fun a => (F a).slope) ↑S ∧ ∀ a ∈ S, pre (F a).slope 1 = 1

def Levels (S : Finset α) (F : α → Form) : Finset ℕ :=
  ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).image
    (fun p => ((F p.1).slope - (F p.2).slope).valuation.toNat)

theorem level_data (h : Valid S F) :
    Spread S F (Levels S F) ∧
      ∀ i ∈ Levels S F, 0 < i ∧ ∃ a ∈ S, ∃ b ∈ S, Gap (F a) (F b) i := by
  have aux (a) (ha : a ∈ S) (b) (hb : b ∈ S) (ne : a ≠ b) :
      0 < ((F a).slope - (F b).slope).valuation.toNat ∧
      Gap (F a) (F b) ((F a).slope - (F b).slope).valuation.toNat := by
    have hn : (F a).slope ≠ (F b).slope := fun e => ne (h.1 ha hb e)
    have he := norm_scale (sub_ne_zero.mpr hn)
    rw [← dist_eq_norm] at he
    have hc := pre_eq.mp ((h.2 a ha).trans (h.2 b hb).symm)
    rw [he, rad_decreasing.le_iff_le] at hc
    exact ⟨hc,he⟩
  constructor
  · intro a ha b hb ne
    exact ⟨_,mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,ne⟩,rfl⟩,
      (aux _ ha _ hb ne).2⟩
  intro i hi
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hi
  obtain ⟨h',ne⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp h'
  exact ⟨(aux _ ha _ hb ne).1,a,ha,b,hb,(aux _ ha _ hb ne).2⟩

theorem binary_leaves (hd : Spread S F D) (ht : ∀ k ∈ D, ¬Trident S F k) :
    S.card ≤ 2^D.card := by
  induction D using Finset.induction_on_min generalizing S with
  | h0 =>
    rw [card_empty,pow_zero]
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ne
    obtain ⟨k,hk,_⟩ := hd a ha b hb ne
    simp at hk
  | step i D hm ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨a,ha⟩ := hs
      let p (b : α) := pre (F a).slope (i+1) = pre (F b).slope (i+1)
      have out (b : α) (hb : b ∈ S) (h : ¬p b) : Gap (F a) (F b) i := by
        have ne : a ≠ b := by rintro rfl; exact h rfl
        obtain ⟨k,hk,e⟩ := hd a ha b hb ne
        rcases mem_insert.mp hk with rfl|hk
        · exact e
        exact False.elim (h (pre_eq.mpr ((le_of_eq e).trans (rad_decreasing.antitone (hm k hk)))))
      have mask (T : Finset α) (hT : T ⊆ S)
          (avoid : ∀ b ∈ T, ∀ c ∈ T, ¬ Gap (F b) (F c) i) : T.card ≤ 2^D.card := by
        apply ih
        · intro b hb c hc ne
          obtain ⟨k,hk,e⟩ := hd _ (hT hb) _ (hT hc) ne
          rcases mem_insert.mp hk with rfl|hk
          · exact False.elim (avoid b hb c hc e)
          exact ⟨k,hk,e⟩
        intro k hk e
        obtain ⟨u,hu,v,hv,w,hw,he⟩ := e
        exact ht k (mem_insert_of_mem hk) ⟨u,hT hu,v,hT hv,w,hT hw,he⟩
      have hL : (S.filter p).card ≤ 2^D.card := by
        apply mask _ (filter_subset _ _)
        intro b hb c hc e
        have eq := ((mem_filter.mp hb).2 : p b).symm.trans (mem_filter.mp hc).2
        exact (ne_of_lt (next_lt.mpr (pre_eq.mp eq))) e
      have hR : (S.filter (fun b => ¬p b)).card ≤ 2^D.card := by
        apply mask _ (filter_subset _ _)
        intro b hb c hc e
        obtain ⟨hu,he⟩ := mem_filter.mp hb
        obtain ⟨hv,hf⟩ := mem_filter.mp hc
        exact ht i (mem_insert_self _ _) ⟨a,ha,b,hu,c,hv,out b hu he,out c hv hf,e⟩
      have eq := filter_card_add_filter_neg_card_eq_card (s:=S) p
      rw [← eq, card_insert_of_not_mem (fun h => lt_irrefl _ (hm _ h)),pow_succ,Nat.mul_two]
      exact Nat.add_le_add hL hR
    simp [not_nonempty_iff_eq_empty.mp hs]

theorem works_family {a : α} (ha : a ∈ S) : Works (F a) (family S F) :=
  fun _ hx => hx _ ha

theorem trident_growth (h : Trident S F k) (hk : 0 < k)
    {t : ℝ} (ht : 0 < t) (ht2 : 2 ≤ t^2) : Growth (family S F) t (2^k) := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := h
  have H := both_triple (works_family ha) (works_family hb) (works_family hc) hk ab ac bc
  refine growth_of_samples (by positivity) ?_
  intro T m n hs hp
  exact half_to_real _ _ _ (half_bound (works_family ha) hs hp H) ht ht2

theorem level_bound (h : Valid S F) {d : ℕ} (hd : 0 < d) (he : d ≤ (Levels S F).card)
    {t : ℝ} (ht : DistanceRate d 1 t) :
    Growth (family S F) t (2^((Levels S F).sup id)) := by
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq he
  have aux (i) (hi : i ∈ U) := (level_data h).2 i (hu hi)
  obtain ⟨i,hi⟩ := card_pos.mp (hc.symm ▸ hd : 0 < U.card)
  obtain ⟨_,a,ha,_⟩ := aux i hi
  let D : Finset ℤ := U.image Nat.cast
  have eq : D.card = d := (card_image_of_injective _
    (show Function.Injective (Nat.cast : ℕ → ℤ) from Int.ofNat_injective)).trans hc
  apply many_upper (D:=D) (works_family ha) ⟨i,mem_image_of_mem _ hi⟩ _ (eq.symm ▸ ht)
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
  obtain ⟨hp,x,hx,y,hy,hg⟩ := aux k hk
  have hle : k ≤ (Levels S F).sup id := le_sup (f:=id) (hu hk)
  refine ⟨by omega,by omega,?_⟩
  rw [Int.toNat_natCast]
  exact block_pair (works_family hx) (works_family hy) hp hg

theorem arbitrary_family (h : Valid S F) {d : ℕ}
    (hd : 0 < d) (hs : 2^(d-1) < S.card)
    {t : ℝ} (ht : DistanceRate d 1 t) :
    ∃ M : ℕ, Growth (family S F) t (2^M) := by
  by_cases he : ∃ i ∈ Levels S F, Trident S F i
  · obtain ⟨i,hi,tri⟩ := he
    exact ⟨i,trident_growth tri ((level_data h).2 i hi).1 ht.2.1 (by linarith [ht.2.2.1])⟩
  have hb := binary_leaves (level_data h).1 (fun i hi e => he ⟨i,hi,e⟩)
  have hg : d ≤ (Levels S F).card := by
    by_contra! hlt
    have := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (Levels S F).card ≤ d-1 by omega)
    omega
  exact ⟨_,level_bound h hd hg ht⟩

theorem family_dimension (h : Valid S F) {d : ℕ} (hd : 0 < d) (hs : 2^(d-1) < S.card)
    {t : ℝ} (ht : DistanceRate d 1 t) : dimH (family S F) ≤ exponent t := by
  obtain ⟨_,hg⟩ := arbitrary_family h hd hs ht
  exact hg.dimension (rate_one ht)

end TritCantor
