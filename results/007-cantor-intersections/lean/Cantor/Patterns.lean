import Cantor.Fork
import Erdos406Lab.Pressure.Distances
import Mathlib.Data.Finset.Sort

/-! A counting lemma for arbitrary finite samples. A pattern is an independent
set of split levels, each realized somewhere in the current sample.
Common child patterns can be marked by adjoining the first level. -/
noncomputable section
namespace TritCantor

open Finset Erdos406Lab.Pressure
open scoped Classical

def idx (m : ℕ) (i : ℤ) : ℕ := m+i.toNat
def Spans (S : Finset Z3) (m : ℕ) (I : Finset ℤ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i ∈ I, dist x y = rad (idx m i)
def Realized (S : Finset Z3) (m : ℕ) (i : ℤ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, dist x y = rad (idx m i)
def patterns (S : Finset Z3) (m : ℕ) (I D : Finset ℤ) : Finset (Finset ℤ) :=
  I.powerset.filter (fun A => S.Nonempty ∧ (∀ i ∈ A, Realized S m i) ∧ avoids D A A)

variable {X : Set Z3} {S T L R : Finset Z3} {m n : ℕ} {I D A : Finset ℤ}
  {f : Form} {i : ℤ}

theorem singleton_case (h : Spans S m ∅) : S.card ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy => by_contra fun he => ?_
  obtain ⟨a,ha,_⟩ := h x hx y hy he
  simp at ha

theorem partition_sample (hf : Works f X) (hs : ↑S ⊆ X)
    (hi : 0 ≤ i) (hm : ∀ j ∈ I, i < j) (hp : Spans S m (insert i I)) :
    ∃ L R : Finset Z3, L ⊆ S ∧ R ⊆ S ∧ S.card = L.card + R.card ∧
      Spans L m I ∧ Spans R m I ∧
      ∀ x ∈ L, ∀ y ∈ R, dist x y = rad (idx m i) := by
  let p := fun x : Z3 => trit (f x) (idx m i) = 0
  have he (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      dist x y = rad (idx m i) ↔ ¬(p x ↔ p y) := by
    have hle : dist (f x) (f y) ≤ rad (idx m i) := by
      rw [f.iso]
      by_cases h : x = y
      · rw [h, dist_self]; exact (rad_pos _).le
      obtain ⟨j,hj,hd⟩ := hp x hx y hy h
      rw [hd]
      apply rad_decreasing.antitone
      unfold idx
      rcases mem_insert.mp hj with rfl | h'
      · exact le_rfl
      · exact Nat.add_le_add_left (Int.toNat_le_toNat (hm _ h').le) _
    rw [← f.iso x y, split_iff hle]
    have := hf x (hs hx) (idx m i)
    have := hf y (hs hy) (idx m i)
    dsimp only [p]
    omega
  have same (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hne : x ≠ y) (e : p x ↔ p y) :
      ∃ j ∈ I, dist x y = rad (idx m j) := by
    obtain ⟨j,hj,hd⟩ := hp x hx y hy hne
    rcases mem_insert.mp hj with rfl | hj
    · exact False.elim ((he x hx y hy).mp hd e)
    exact ⟨j,hj,hd⟩
  refine ⟨S.filter p, S.filter (fun x => ¬p x), filter_subset _ _, filter_subset _ _,
    (filter_card_add_filter_neg_card_eq_card p).symm, ?_, ?_, ?_⟩
  · intro x hx y hy hne
    exact same x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
      (iff_of_true (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  · intro x hx y hy hne
    exact same x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
      (iff_of_false (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  · intro x hx y hy
    rw [he x (mem_filter.mp hx).1 y (mem_filter.mp hy).1]
    exact fun e => (mem_filter.mp hy).2 (e.mp (mem_filter.mp hx).2)

theorem mem_patterns : A ∈ patterns S m I D ↔
    A ⊆ I ∧ S.Nonempty ∧ (∀ j ∈ A, Realized S m j) ∧ avoids D A A := by
  rw [patterns, mem_filter, mem_powerset]

theorem larger_pattern (hs : T ⊆ S) (ha : A ∈ patterns T m I D) :
    A ∈ patterns S m (insert i I) D := by
  obtain ⟨h,⟨x,hx⟩,hr,hd⟩ := mem_patterns.mp ha
  refine mem_patterns.mpr ⟨h.trans (subset_insert _ _),⟨x,hs hx⟩,?_,hd⟩
  intro j hj
  obtain ⟨y,hy,z,hz,e⟩ := hr j hj
  exact ⟨y,hs hy,z,hs hz,e⟩

theorem common_pattern (hs : ↑S ⊆ X) (hl : L ⊆ S) (hr : R ⊆ S)
    (hi : 0 ≤ i) (hm : ∀ j ∈ I, i < j)
    (hb : ∀ k ∈ D, 0 < k ∧ Block X k.toNat)
    (cross : ∀ x ∈ L, ∀ y ∈ R, dist x y = rad (idx m i))
    (ha : A ∈ patterns L m I D) (ha' : A ∈ patterns R m I D) :
    insert i A ∈ patterns S m (insert i I) D := by
  obtain ⟨h,⟨x,hx⟩,ra,hd⟩ := mem_patterns.mp ha
  obtain ⟨_,⟨y,hy⟩,rb,_⟩ := mem_patterns.mp ha'
  have hj (j) (hj : j ∈ A) : i < j := hm j (h hj)
  refine mem_patterns.mpr ⟨insert_subset_insert i h,⟨x,hl hx⟩,?_,?_⟩
  · intro j hj'
    rcases mem_insert.mp hj' with rfl | hj'
    · exact ⟨x,hl hx,y,hr hy,cross x hx y hy⟩
    obtain ⟨u,hu,v,hv,e⟩ := ra j hj'
    exact ⟨u,hl hu,v,hl hv,e⟩
  · intro a hleft b hright hbad
    obtain ⟨hp,block⟩ := hb _ hbad
    rcases mem_insert.mp hleft with rfl | ha
    · rcases mem_insert.mp hright with rfl | hbb
      · omega
      · have := hj b hbb
        omega
    rcases mem_insert.mp hright with rfl | hbb
    · obtain ⟨u,hu,v,hv,e⟩ := ra a ha
      obtain ⟨s,hs',t,ht,e'⟩ := rb a ha
      have eq : idx m a = idx m b + (a-b).toNat := by
        unfold idx
        have := Int.toNat_of_nonneg hi
        have := Int.toNat_of_nonneg hp.le
        have := Int.toNat_of_nonneg (show 0 ≤ a by omega)
        omega
      rw [eq] at e e'
      exact block (hs (hl hu)) (hs (hr hs')) (hs (hl hv)) (hs (hr ht))
        (cross u hu s hs') e e'
    exact hd a ha b hbb hbad

theorem marking (hf : Works f X) (hs : ↑S ⊆ X)
    (hb : ∀ k ∈ D, 0 < k ∧ Block X k.toNat)
    (hn : ∀ i ∈ I, 0 ≤ i) (hp : Spans S m I) : S.card ≤ (patterns S m I D).card := by
  induction I using Finset.induction_on_min generalizing S with
  | h0 =>
    by_cases he : S.Nonempty
    · refine (singleton_case hp).trans (card_pos.mpr ⟨∅,mem_patterns.mpr ?_⟩)
      exact ⟨le_rfl,he,by simp,by simp [avoids]⟩
    · simp [not_nonempty_iff_eq_empty.mp he]
  | step i I hm ih =>
    have hi := hn _ (mem_insert_self i I)
    have hn' : ∀ j ∈ I, 0 ≤ j := fun j hj => hn _ (mem_insert_of_mem hj)
    obtain ⟨L,R,hl,hr,eq,hL,hR,cr⟩ := partition_sample hf hs hi hm hp
    let U := patterns L m I D
    let V := patterns R m I D
    let T := patterns S m (insert i I) D
    have drop (A) (ha : A ∈ U ∪ V) : i ∉ A := by
      have hni : i ∉ I := fun h => lt_irrefl _ (hm _ h)
      rcases mem_union.mp ha with h|h
      · exact fun e => hni ((mem_patterns.mp h).1 e)
      · exact fun e => hni ((mem_patterns.mp h).1 e)
    have hin : U ∪ V ⊆ T := by
      intro A ha
      rcases mem_union.mp ha with h|h
      · exact larger_pattern hl h
      · exact larger_pattern hr h
    have had : (U ∩ V).image (insert i) ⊆ T := by
      intro A ha
      obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
      exact common_pattern hs hl hr hi hm hb cr (mem_inter.mp hB).1 (mem_inter.mp hB).2
    have hdis : Disjoint (U ∪ V) ((U ∩ V).image (insert i)) := by
      refine disjoint_left.mpr ?_
      intro A ha ha'
      obtain ⟨B,_,rfl⟩ := mem_image.mp ha'
      exact drop _ ha (mem_insert_self _ _)
    have he : ((U ∩ V).image (insert i)).card = (U ∩ V).card := by
      refine card_image_iff.mpr ?_
      intro A hA B hB he
      have ha := drop A (mem_union_left _ (mem_inter.mp hA).1)
      have hb' := drop B (mem_union_left _ (mem_inter.mp hB).1)
      simpa only [erase_insert ha, erase_insert hb'] using
        congrArg (fun s : Finset ℤ => s.erase i) he
    have hc := card_le_card (union_subset hin had)
    rw [card_union_of_disjoint hdis, he, card_union_add_card_inter] at hc
    rw [eq]
    exact le_trans (Nat.add_le_add (ih (fun _ h => hs (hl h)) hn' hL)
      (ih (fun _ h => hs (hr h)) hn' hR)) hc

theorem sample_bound (hf : Works f X) (hs : ↑S ⊆ X) (hp : Spans S m (sites n))
    {M : ℕ} (hne : D.Nonempty) (hd : ∀ k ∈ D, 0 < k ∧ k ≤ M ∧ Block X k.toNat)
    {t : ℝ} (ht : DistanceRate D.card 1 t) : (S.card : ℝ) ≤ t^n * 2^M := by
  have h := marking hf hs (fun k hk => ⟨(hd k hk).1,(hd k hk).2.2⟩)
    (fun _ h => (mem_sites.mp h).1) hp
  refine le_trans ?_ (distance_bound hne (fun k hk => ⟨(hd k hk).1,(hd k hk).2.1⟩) ht n)
  apply Nat.cast_le.mpr
  refine h.trans (card_le_card ?_)
  intro A ha
  obtain ⟨h,_,_,hd⟩ := mem_patterns.mp ha
  exact mem_filter.mpr ⟨mem_powerset.mpr h,hd⟩

end TritCantor
