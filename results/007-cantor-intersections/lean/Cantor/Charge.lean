import Cantor.Rows

/-! A fork is relative to one record class. Charges are assigned to
individual paths. They need not be determined at the start of the path. -/
noncomputable section
namespace TritCantor.Delay
open Finset
open scoped Classical

def Common (D : Sys) (S : Finset Z3) (I : Finset ℕ) :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ∀ ⦃i⦄, i ∈ I →
    (D.ok x i ↔ D.ok y i) ∧ (large (D.r x i) ↔ large (D.r y i))

def fork (S : Finset Z3) (x : Z3) (p : ℕ) := ∃ y ∈ S, dist x y = rad p
def Sys.free (D : Sys) (x : Z3) (p : ℕ) := (D.mask x p).1 = false ∧ D.ok x p

def Sys.debit (D : Sys) (S : Finset Z3) (N : ℕ) (x : Z3) (p : ℕ) :=
  D.free x p ∧ fork S x p ∧ (D.m ≤ 2*D.k ∨ N ≤ p+D.m ∨ D.r x (p+D.m) ≠ 0)

def Sys.credit (D : Sys) (S : Finset Z3) (x : Z3) (p : ℕ) :=
  D.free x p ∧ ((D.m ≤ 2*D.k ∧ D.Q x p ≠ 0) ∨ (2*D.k < D.m ∧ ¬fork S x p))

variable {D : Sys} {x y : Z3} {p j b N : ℕ} {X : Set Z3} {S : Finset Z3}

theorem Common.eq (hc : Common D S (Ico b N)) (hx : x ∈ S) (hy : y ∈ S)
    (hb : b ≤ p) (hn : p+D.m < N) :
    ∀ i, p ≤ i → i ≤ p+D.m → (large (D.r x i) ↔ large (D.r y i)) :=
  fun _ _ _ => (hc hx hy (mem_Ico.mpr ⟨by omega,by omega⟩)).2

theorem Valid.debit_pair (v : Valid D X) (hs : ↑S ⊆ X) (hc : Common D S (Ico b N))
    (hx : x ∈ S) (hy : y ∈ S) (hb : b ≤ p) (hp : dist x y = rad p)
    (hf : D.free x p) (hg : D.free y p) :
    D.debit S N x p ∨ D.debit S N y p := by
  have fx : fork S x p := ⟨y,hy,hp⟩
  have fy : fork S y p := ⟨x,hx,(dist_comm _ _).trans hp⟩
  by_cases h : N ≤ p+D.m
  · exact Or.inl ⟨hf,fx,Or.inr (Or.inl h)⟩
  have he := hc.eq hx hy hb (not_le.mp h)
  have hne := v.predict (hs hx) (hs hy) hp (fun i hi hu => he i hi hu.le)
  by_cases hn : D.r x (p+D.m) = 0
  · exact Or.inr ⟨hg,fy,Or.inr (Or.inr (hne.symm.trans_eq hn))⟩
  exact Or.inl ⟨hf,fx,Or.inr (Or.inr hn)⟩

theorem previous (D : Sys) (x : Z3) {i j : ℕ} (h : j+2*D.k = i) :
    D.L x i = D.Q x j := by
  unfold Sys.L Sys.Q
  rw [show i+D.k=j+3*D.k by omega]

theorem Valid.before (v : Valid D X) (hs : ↑S ⊆ X) (hc : Common D S (Ico b N))
    (hx : x ∈ S) (hb : b ≤ p) (hn : p+D.m < N) (hf : fork S x p)
    (hi : D.ok x (p+D.m)) (hj : j+2*D.k = p+D.m) (hj' : j < p) :
    D.Q x j ≠ 0 := by
  obtain ⟨y,hy,hp⟩ := hf
  have he := hc.eq hx hy hb hn
  have hne := v.predict (hs hx) (hs hy) hp (fun i hi hu => he i hi hu.le)
  have hy' := (hc hx hy (mem_Ico.mpr ⟨by omega,hn⟩)).1.mp hi
  have hxq := hi.1
  have hyq := hy'.1
  rw [previous D x hj] at hxq
  rw [previous D y hj] at hyq
  have hQ : D.Q x j = D.Q y j :=
    digit_same v.h v.f (hs hx) (hs hy) v.hf (hp.trans_lt (rad_decreasing hj'))
  omega

theorem Valid.coincide (v : Valid D X) (hs : ↑S ⊆ X) (hc : Common D S (Ico b N))
    (hx : x ∈ S) (hb : b ≤ p) (hn : p+D.m < N) (hf : fork S x p)
    (hi : D.ok x (p+D.m)) (hm : D.m = 2*D.k) :
    D.Q x p ≠ 0 := by
  obtain ⟨y,hy,hp⟩ := hf
  have he := hc.eq hx hy hb hn
  have hz := v.tied (hs hx) (hs hy) hp (fun i hi hu => he i hi hu.le) hm
  have hy' := (hc hx hy (mem_Ico.mpr ⟨by omega,hn⟩)).1.mp hi
  have hxq := hi.1
  have hyq := hy'.1
  have hq : D.Q x p ≠ D.Q y p := digit_ne v.h v.f (hs hx) (hs hy) v.hf hp
  have := v.ranges (hs hy) p
  rw [previous D x (j:=p) (by omega)] at hxq
  rw [previous D y (j:=p) (by omega)] at hyq
  omega

theorem Valid.after (v : Valid D X) (hs : ↑S ⊆ X) (hc : Common D S (Ico b N))
    (hx : x ∈ S) (hb : b ≤ p) (hn : p+D.m < N) (hr : D.r x (p+D.m) ≠ 0)
    (hi : D.ok x (p+D.m)) (hj : j+2*D.k = p+D.m) (hj' : p < j) :
    D.Q x j ≠ 0 ∧ ¬fork S x j := by
  have hxq := hi.1.resolve_left hr
  rw [previous D x hj] at hxq
  refine ⟨hxq.symm.trans_ne hr,?_⟩
  rintro ⟨y,hy,hyj⟩
  have hy' := (hc hx hy (mem_Ico.mpr ⟨by omega,hn⟩)).1.mp hi
  have he := v.lock (hs hx) (hs hy) (hyj.trans_lt (rad_decreasing hj')) (hc.eq hx hy hb hn)
  have hyq := hy'.1.resolve_left (he.symm.trans_ne hr)
  rw [previous D y hj] at hyq
  exact digit_ne v.h v.f (hs hx) (hs hy) v.hf hyj (hxq.symm.trans (he.trans hyq))

theorem Valid.charge (v : Valid D X) (hs : ↑S ⊆ X) (hc : Common D S (Ico b N))
    (hx : x ∈ S) (hb : b ≤ p) (hn : p+D.m < N) (hd : D.debit S N x p)
    (hi : D.ok x (p+D.m)) (hj : j+2*D.k = p+D.m) (ho : D.ok x j) :
    D.credit S x j := by
  have hfree : D.Q x j ≠ 0 → D.free x j := fun h => ⟨ho.2.resolve_right h,ho⟩
  rcases lt_trichotomy j p with lt|eq|gt
  · have h := v.before hs hc hx hb hn hd.2.1 hi hj lt
    exact ⟨hfree h,Or.inl ⟨by omega,h⟩⟩
  · subst j
    have h := v.coincide hs hc hx hb hn hd.2.1 hi (by omega)
    exact ⟨hfree h,Or.inl ⟨by omega,h⟩⟩
  have hr := (hd.2.2.resolve_left (by omega)).resolve_left (by omega)
  obtain ⟨h,hf⟩ := v.after hs hc hx hb hn hr hi hj gt
  exact ⟨hfree h,Or.inr ⟨by omega,hf⟩⟩


noncomputable def Sys.faults (D : Sys) (x : Z3) (I : Finset ℕ) :=
  I.filter (fun i => ¬ D.ok x i)

theorem Valid.total_charge (v : Valid D X) (hs : ↑S ⊆ X) (hc : Common D S (Ico b N))
    (hx : x ∈ S) :
    ((Ico b N).filter (D.debit S N x)).card ≤ ((Ico b N).filter (D.credit S x)).card +
      (2*(D.faults x (Ico b N)).card+(D.m+2*D.k)) := by
  let J := (Ico b N).filter (D.debit S N x)
  let C := (Ico b N).filter (D.credit S x)
  let E := D.faults x (Ico b N)
  let L := Ico b (b+2*D.k)
  let R := Ico (N-D.m) N
  let F := E.image (fun i => i-D.m)
  let T := L ∪ R ∪ F
  have small : T.card ≤ 2*D.k+D.m+E.card := by
    have h₁ : L.card = 2*D.k := by rw [show L=Ico b (b+2*D.k) by rfl,Nat.card_Ico]; omega
    have h₂ : R.card ≤ D.m := by dsimp only [R]; rw [Nat.card_Ico];omega
    have h₃ : F.card ≤ E.card := card_image_le
    have := card_union_le L R
    have := card_union_le (L ∪ R) F
    dsimp only [T]
    omega
  have good (p : ℕ) (hp : p ∈ J \ T) :
      b+2*D.k ≤ p ∧ p+D.m < N ∧ D.ok x (p+D.m) ∧ D.debit S N x p := by
    obtain ⟨hp,ht⟩ := mem_sdiff.mp hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hb,hn⟩ := mem_Ico.mp hp
    simp only [T,L,R,mem_union,mem_Ico,not_or] at ht
    have hi : p+D.m < N := by omega
    refine ⟨by omega,hi,?_,hd⟩
    by_contra ho
    exact ht.2 (mem_image.mpr ⟨p+D.m,mem_filter.mpr
      ⟨mem_Ico.mpr ⟨by omega,hi⟩,ho⟩,Nat.add_sub_cancel _ _⟩)
  have inj : (J \ T).card ≤ (C ∪ E).card := by
    apply card_le_card_of_injOn (fun p => p+D.m-2*D.k)
    · intro p hp
      obtain ⟨hb,hn,hi,hd⟩ := good p hp
      have hj : p+D.m-2*D.k ∈ Ico b N := mem_Ico.mpr ⟨by omega,by omega⟩
      by_cases ho : D.ok x (p+D.m-2*D.k)
      · exact mem_union_left _ (mem_filter.mpr ⟨hj,v.charge hs hc hx (by omega) hn hd hi
          (by omega) ho⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hj,ho⟩)
    intro p hp q hq e
    change p+D.m-2*D.k = q+D.m-2*D.k at e
    have := (good p hp).1
    have := (good q hq).1
    omega
  change J.card ≤ C.card + (2*E.card+(D.m+2*D.k))
  have := card_union_le C E
  have := card_le_card_sdiff_add_card (s:=J) (t:=T)
  omega

end TritCantor.Delay
