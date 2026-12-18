import Cantor.Paths

/-! Upper estimates for the descendants of every cylinder. -/
noncomputable section
namespace TritCantor
open Finset Erdos406Lab.Pressure
open scoped Classical

def cylinder (m p : ℕ) : Set Z3 := {x | pre x m = p}
def boxes (X : Set Z3) (n : ℕ) : Finset ℕ :=
  (range (3^n)).filter (fun p => ∃ x ∈ X, pre x n = p)
def Growth (X : Set Z3) (t C : ℝ) : Prop :=
  0 < C ∧ ∀ m p n, ((boxes (X ∩ cylinder m p) (m+n)).card : ℝ) ≤ t^n * C

variable {f g h : Form} {S : Finset Z3} {X : Set Z3} {m n p k l r M : ℕ}
  {D : Finset ℤ} {t C : ℝ}

theorem mem_boxes : p ∈ boxes X n ↔ ∃ x ∈ X, pre x n = p := by
  rw [boxes, mem_filter]
  refine ⟨And.right, fun h => ⟨mem_range.mpr ?_,h⟩⟩
  obtain ⟨x,_,rfl⟩ := h
  exact pre_lt x n

theorem representatives (X : Set Z3) (n : ℕ) :
    ∃ S : Finset Z3, ↑S ⊆ X ∧ S.card = (boxes X n).card ∧
      Set.InjOn (fun x => pre x n) ↑S := by
  have hall (p : ℕ) : ∃ x : Z3, p ∈ boxes X n → x ∈ X ∧ pre x n = p := by
    by_cases hp : p ∈ boxes X n
    · obtain ⟨x,hx,e⟩ := mem_boxes.mp hp
      exact ⟨x,fun _ => ⟨hx,e⟩⟩
    exact ⟨0,fun h => False.elim (hp h)⟩
  choose a ha using hall
  refine ⟨(boxes X n).image a,?_,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (ha p hp).1
  · refine card_image_iff.mpr ?_
    intro p hp q hq e
    exact (ha p hp).2.symm.trans ((congrArg (fun x => pre x n) e).trans (ha q hq).2)
  · intro x hx y hy hxy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact congrArg a ((ha p hp).2.symm.trans (hxy.trans (ha q hq).2))

theorem span_of_prefix (hu : ∀ x ∈ S, ∀ y ∈ S, pre x m = pre y m)
    (hl : Set.InjOn (fun x => pre x (m+n)) ↑S) : Spans S m (sites n) := by
  intro x hx y hy hne
  obtain ⟨j,hj⟩ := level hne
  have hm := pre_eq.mp (hu x hx y hy)
  have hn : ¬dist x y ≤ rad (m+n) := fun h => hne (hl hx hy (pre_eq.mpr h))
  rw [hj, rad_decreasing.le_iff_le] at hm hn
  refine ⟨↑(j-m),mem_sites.mpr (by omega),?_⟩
  rw [idx, Int.toNat_natCast, Nat.add_sub_of_le hm, hj]

theorem growth_of_samples (hc : 0 < C)
    (bound : ∀ (S : Finset Z3) (m n : ℕ), ↑S ⊆ X → Spans S m (sites n) →
      (S.card : ℝ) ≤ t^n * C) : Growth X t C := by
  refine ⟨hc,?_⟩
  intro m p n
  obtain ⟨S,hs,e,h⟩ := representatives (X ∩ cylinder m p) (m+n)
  rw [← e]
  exact bound S m n (fun _ hx => (hs hx).1) (span_of_prefix (fun x hx y hy =>
    ((hs hx).2 : pre x m = p).trans ((hs hy).2 : pre y m = p).symm) h)

theorem Growth.global_bound (hg : Growth X t C) (n : ℕ) :
    ((boxes X n).card : ℝ) ≤ t^n * C := by
  simpa [show X ∩ cylinder 0 0 = X by ext; simp [cylinder]] using hg.2 0 0 n

theorem many_upper (hf : Works f X) (hne : D.Nonempty)
    (hd : ∀ k ∈ D, 0 < k ∧ k ≤ M ∧ Block X k.toNat)
    (ht : DistanceRate D.card 1 t) : Growth X t (2^M) :=
  growth_of_samples (by positivity) fun _ _ _ hs hp => sample_bound hf hs hp hne hd ht

theorem two_gaps (hf : Works f X) (hk : 0 < k) (hl : 0 < l) (hne : k ≠ l)
    (hkm : k ≤ M) (hlm : l ≤ M) (bk : Block X k) (bl : Block X l)
    (ht : DistanceRate 2 1 t) : Growth X t (2^M) := by
  let D : Finset ℤ := {↑k,↑l}
  have hd : D.card = 2 := by
    rw [show D = insert (k:ℤ) {(l:ℤ)} by rfl, card_insert_of_not_mem, card_singleton]
    simp [hne]
  refine many_upper (D := D) hf ⟨k,by simp [D]⟩ ?_ (hd.symm ▸ ht)
  intro a ha
  simp only [D, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨by omega,by omega,by simpa⟩
  · exact ⟨by omega,by omega,by simpa⟩

/-- All three positive gap valuations are supplied. They may coincide. -/
theorem triple_upper (hk : 0 < k) (hl : 0 < l) (hr : 0 < r)
    (fg : Gap f g k) (fh : Gap f h l) (gh : Gap g h r)
    (hkm : k ≤ M) (hlm : l ≤ M) (hrm : r ≤ M)
    (ht : DistanceRate 2 1 t) : Growth (triple f g h) t (2^M) := by
  have hf : Works f (triple f g h) := fun _ hx => hx.1
  have hg : Works g (triple f g h) := fun _ hx => hx.2.1
  have hh : Works h (triple f g h) := fun _ hx => hx.2.2
  have bk := block_pair hf hg hk fg
  by_cases e : k = l
  · subst l
    by_cases e' : k = r
    · subst r
      refine growth_of_samples (by positivity) ?_
      intro S m n hs hp
      have ha := half_bound hf hs hp (both_triple hf hg hh hk fg fh gh)
      exact le_trans (half_to_real _ _ _ ha ht.2.1 (by linarith only [ht.2.2.1]))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right (by norm_num) hkm)
          (pow_nonneg ht.2.1.le _))
    exact two_gaps hf hk hr e' hkm hrm bk (block_pair hg hh hr gh) ht
  exact two_gaps hf hk hl e hkm hlm bk (block_pair hf hh hl fh) ht

theorem gap_exists (hne : f.slope ≠ g.slope) (hc : pre f.slope 1 = pre g.slope 1) :
    ∃ k, 0 < k ∧ Gap f g k := by
  obtain ⟨k,hk⟩ := level hne
  have h := pre_eq.mp hc
  rw [hk,rad_decreasing.le_iff_le] at h
  exact ⟨k,h,hk⟩

theorem three_forms (fg : f.slope ≠ g.slope) (fh : f.slope ≠ h.slope)
    (gh : g.slope ≠ h.slope) (cg : pre f.slope 1 = pre g.slope 1)
    (ch : pre f.slope 1 = pre h.slope 1) (ht : DistanceRate 2 1 t) :
    ∃ M : ℕ, Growth (triple f g h) t (2^M) := by
  obtain ⟨k,hk,bk⟩ := gap_exists fg cg
  obtain ⟨l,hl,bl⟩ := gap_exists fh ch
  obtain ⟨r,hr,br⟩ := gap_exists gh (cg.symm.trans ch)
  exact ⟨max k (max l r), triple_upper hk hl hr bk bl br (by omega) (by omega) (by omega) ht⟩

end TritCantor
