import Cantor.Corners

/-! Cardinality of simultaneous time residues times shift residues. -/
noncomputable section
namespace TritCantor.Residues
open Finset Orbit Erdos406Lab.Pressure
open scoped Classical

variable {x : Z3} {S T : Finset ℕ} {m : ℕ}

theorem clean_count (r m p : ℕ) :
    (boxes (cantorSet ∩ cylinder r p) (r+m)).card ≤ 2^m := by
  obtain ⟨A,sub,eq,inj⟩ := representatives (cantorSet ∩ cylinder r p) (r+m)
  have h : Spans A r (sites m) :=
    span_of_prefix (fun _ hx _ hy => ((sub hx).2 : _ = p).trans (sub hy).2.symm) inj
  have hw : Works identityForm cantorSet := by
    intro y hy
    simpa only [Form.atPoint,identityForm,one_mul,add_zero] using (hy : Clean y)
  have ha : ↑A ⊆ cantorSet := fun _ hx => (sub hx).1
  have entry := marking (D:=∅) hw ha (by simp) (fun _ hi => (mem_sites.mp hi).1) h
  rw [← eq]
  refine entry.trans ?_
  have e := card_le_card (filter_subset (s:=(sites m).powerset)
    (fun U => A.Nonempty ∧ (∀ i ∈ U, Realized A r i) ∧ avoids ∅ U U))
  rw [card_powerset,card_sites] at e
  exact e

def key (x : Z3) (m e : ℕ) := pre (atTime x e) (x.valuation.toNat+1+m)

theorem pack (hx : x ≠ 0) (anchor : 0 ∈ S) (all : ∀ e ∈ T, ∀ s ∈ S, Clean (atTime x (e+s)))
    (label : ℕ → ℕ) (agree : ∀ e ∈ T, ∀ f ∈ T, key x m e = key x m f → label e = label f) :
    (T.image label).card * (reduced S m).card ≤ 2^m := by
  let I := T.image label
  let J := reduced S m
  have pick (i : ℕ) : ∃ e : ℕ, i ∈ I → e ∈ T ∧ label e = i := by
    by_cases h : i ∈ I
    · obtain ⟨e,he,eq⟩ := mem_image.mp h
      exact ⟨e,fun _ => ⟨he,eq⟩⟩
    exact ⟨0,fun a => False.elim (h a)⟩
  have shifts (j : ℕ) : ∃ s : ℕ, j ∈ J → s ∈ S ∧ s % (2*3^m) = j := by
    by_cases h : j ∈ J
    · obtain ⟨s,hs,eq⟩ := mem_image.mp h
      exact ⟨s,fun _ => ⟨hs,eq⟩⟩
    exact ⟨0,fun a => False.elim (h a)⟩
  choose u hu using pick
  choose v hv using shifts
  let g := fun ab : ℕ × ℕ => key x m (u ab.1 + v ab.2)
  rw [← card_product]
  refine le_trans ?_ (clean_count (x.valuation.toNat+1) m (3^x.valuation.toNat))
  apply card_le_card_of_injOn g
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have good := all _ (hu a ha).1 _ (hv b hb).1
    exact mem_boxes.mpr ⟨_,⟨good,start_prefix hx good⟩,rfl⟩
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  obtain ⟨pa,ea⟩ := hu a ha
  obtain ⟨pb,eb⟩ := hv b hb
  obtain ⟨pc,ec⟩ := hu c hc
  obtain ⟨pd,ed⟩ := hv d hd
  have h := corner (e:=u a) (f:=u c) hx (all _ pa 0 anchor) (all _ pc 0 anchor)
    (all _ pa _ pb) (all _ pc _ pb) (all _ pa _ pd) (all _ pc _ pd) eq
  have h' := (rectangle (m:=m) (e:=u a) (f:=u c) hx (all _ pa 0 anchor) (all _ pc 0 anchor)
    (all _ pa _ pb) (all _ pc _ pb) (all _ pa _ pd) (all _ pc _ pd) eq).2
  exact Prod.ext (ea.symm.trans ((agree _ pa _ pc h).trans ec))
    (eb.symm.trans (Eq.trans h' ed))

theorem product_bound (hx : x ≠ 0) (anchor : 0 ∈ S)
    (all : ∀ e ∈ T, ∀ s ∈ S, Clean (atTime x (e+s))) (m : ℕ) :
    (reduced T m).card * (reduced S m).card ≤ 2^m :=
  pack (m:=m) hx anchor all (· % (2*3^m)) (fun e he f hf h =>
    same_time (e:=e) (f:=f) hx (all _ he 0 anchor) (all _ hf 0 anchor) h)

end TritCantor.Residues
