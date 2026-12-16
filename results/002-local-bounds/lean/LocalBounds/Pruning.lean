import LocalBounds.Basics

/-!
The pruning proof does not assume that the passing positions are consecutive.
It transports an arbitrary list of distinct positions of bounded diameter.
-/
namespace LocalBounds

structure Cluster (ps : List Nat) (b cap : Nat) : Prop where
  distinct : ps.Nodup
  many : cap < ps.length
  width : ∀ p ∈ ps, ∀ t ∈ ps, p ≤ t + b

namespace Rows

def Desc (ys : Rows) : Prop :=
  ys.positions.Pairwise fun x y => y ≤ x

theorem desc_cons {p q w : Nat} {ys : Rows} :
    (cons p q w ys).Desc ↔ (∀ t ∈ ys.positions, t ≤ p) ∧ ys.Desc := by
  simp only [Desc, positions, List.pairwise_cons]

/-- A row is usable for the indicated high word, with no restriction on
higher, untested digits of r. -/
def Active (n r t : Nat) : Rows → Prop
  | nil => False
  | cons p q w ys => (t = p ∧ good n (q+w*r) = true) ∨ Active n r t ys

theorem active_mem {ys : Rows} {n r t : Nat} (h : Active n r t ys) :
    t ∈ ys.positions := by
  induction ys with
  | nil => contradiction
  | cons p q w ys ih =>
    rw [positions, List.mem_cons]
    exact h.imp And.left ih

theorem close_of_length {p b n : Nat} {ys : Rows} (ord : ys.Desc)
    (count : n ≤ (ys.positions.filter (fun t => decide (p ≤ t+b))).length) :
    close p b n ys = true := by
  induction n generalizing ys with
  | zero => rfl
  | succ n ih =>
    cases ys with
    | nil => simp [positions] at count
    | cons t q w ys =>
      obtain ⟨top, tail⟩ := desc_cons.mp ord
      have near : p ≤ t+b := by
        apply Classical.byContradiction
        intro bad
        have h : ((cons t q w ys).positions.filter (fun z => decide (p ≤ z+b))) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro z hz
          have le : z ≤ t := by
            rcases List.mem_cons.mp hz with rfl | h
            · exact Nat.le_refl _
            · exact top _ h
          simp only [decide_eq_true_eq]; omega
        rw [h] at count; simp at count
      simp only [positions, List.filter_cons, decide_eq_true_eq, near, if_true,
        List.length_cons] at count
      rw [close, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨near, ih tail (by omega)⟩

theorem trim_preserves {b cap n r : Nat} {ps : List Nat} {ys : Rows}
    (group : Cluster ps b cap) (ord : ys.Desc)
    (live : ∀ p ∈ ps, Active n r p ys) :
    (ys.trim b cap).Desc ∧ ∀ p ∈ ps, Active n r p (ys.trim b cap) := by
  induction ys with
  | nil => exact ⟨ord, live⟩
  | cons p q w ys ih =>
    rw [trim]
    split
    · exact ⟨ord, live⟩
    next tooFar =>
      have tail := (desc_cons.mp ord).2
      have absent : p ∉ ps := by
        intro hp
        apply tooFar
        apply close_of_length tail
        have h := subset_size group.distinct (ys := (cons p q w ys).positions.filter
            (fun z => decide (p ≤ z+b))) (fun z hz => List.mem_filter.mpr
              ⟨active_mem (live z hz), decide_eq_true (group.width p hp z hz)⟩)
        have hpp : p ≤ p+b := by omega
        simp only [positions, List.filter_cons, decide_eq_true_eq, hpp, if_true,
          List.length_cons] at h
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le group.many h)
      refine ih tail ?_
      intro z hz
      rcases live z hz with ⟨rfl, _⟩ | h
      · contradiction
      · exact h

/-- One choice of the common digit, written separately for the proof. -/
def child (i : Nat) : Rows → Rows
  | nil => nil
  | cons p q w ys => emit p (q+i*w) w (child i ys)

theorem split_eq (ys : Rows) :
    ys.split = ⟨child 0 ys, child 1 ys, child 2 ys⟩ := by
  induction ys with
  | nil => rfl
  | cons p q w ys ih => simp only [split, ih, child, Nat.zero_mul, Nat.add_zero, Nat.one_mul]

theorem child_subset (i : Nat) (ys : Rows) :
    (ys.child i).positions.Sublist ys.positions := by
  induction ys with
  | nil => exact .slnil
  | cons p q w ys ih =>
    rw [child, emit, positions]
    split
    · exact ih.cons p
    · exact ih.cons₂ p

theorem child_desc {ys : Rows} (ord : ys.Desc) (i : Nat) : (ys.child i).Desc :=
  List.Pairwise.sublist (child_subset i ys) ord

theorem child_active {ys : Rows} {t r n : Nat}
    (h : Active (n+1) r t ys) : Active n (r/3) t (ys.child (r%3)) := by
  induction ys with
  | nil => contradiction
  | cons p q w ys ih =>
    rw [child, emit]
    rcases h with ⟨eq, pass⟩ | ht
    · have e : q + w*r = (q + r%3*w) + 3*(w*(r/3)) := by
        calc
          _ = q + w*(r%3+3*(r/3)) := by rw [Nat.mod_add_div]
          _ = _ := by grind
      rw [e, good, Bool.and_eq_true, bne_iff_ne, Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left _ _ (by decide : 0 < 3)] at pass
      rw [if_neg pass.1]
      exact .inl ⟨eq,pass.2⟩
    · split
      · exact ih ht
      · exact .inr (ih ht)

end Rows

open Rows

/-- Follow the chosen higher digits, even when the width is exactly b.
A successful walk must eventually account for this entire group at a leaf. -/
theorem walk_sound {b cap : Nat} {finish : Nat → Rows → Bool}
    {n r s u : Nat} {ps : List Nat} {ys : Rows}
    (group : Cluster ps b cap) (ord : ys.Desc)
    (live : ∀ t ∈ ps, Active n u t ys)
    (ok : walk b cap finish n ys r s = true) :
    ∃ zs : Rows, finish (r+s*(u % 3^n)) zs = true ∧ ∀ t ∈ ps, t ∈ zs.positions := by
  induction n generalizing r s u ys with
  | zero => exact ⟨ys, by simpa only [walk, Nat.pow_zero, Nat.mod_one, Nat.mul_zero,
      Nat.add_zero] using ok, fun t ht => active_mem (live t ht)⟩
  | succ n ih =>
    obtain ⟨sorted, kept⟩ := trim_preserves group ord live
    rw [walk] at ok
    cases he : ys.trim b cap with
    | nil =>
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil ps (by
        intro e; have := group.many; simp [e] at this)
      rw [he] at kept
      exact False.elim (kept t ht)
    | cons p q w tail =>
      rw [he] at sorted kept ok
      simp only [split_eq, Bool.and_eq_true] at ok
      have step : walk b cap finish n ((cons p q w tail).child (u%3))
          (r+s*(u%3)) (3*s) = true := by
        rcases (show u%3 = 0 ∨ u%3 = 1 ∨ u%3 = 2 by omega) with h|h|h
        · simpa only [h, Nat.mul_zero, Nat.add_zero] using ok.1.1
        · simpa only [h, Nat.mul_one] using ok.1.2
        · simpa only [h, Nat.mul_comm s 2] using ok.2
      have arith : r + s*(u % 3^(n+1)) =
          (r+s*(u%3)) + 3*s*(u/3 % 3^n) := by
        rw [Nat.pow_succ', Nat.mod_mul (a := 3) (b := 3^n)]
        grind
      rw [arith]
      exact ih (child_desc sorted _) (fun t ht => child_active (kept t ht)) step

end LocalBounds
