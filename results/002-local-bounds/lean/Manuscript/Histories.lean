import Manuscript.Labels

/-!
Mathematical live-label counts, indexed by root, for both methods.
Equality holds at every depth. No numerical search transcript is a hypothesis.
-/
namespace LocalBounds.Manuscript
open Certificates
set_option autoImplicit false

theorem start_parent {k d e p z : Nat} (de : d ≤ e) :
    start k e p z % 3^(k+1+d) = start k d p (z%3^d) := by
  unfold start
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (Nat.add_le_add_left de _))]
  have eq : Cong (3^(k+1+d)) (3^(k+1)*z) (3^(k+1)*(z%3^d)) := by
    unfold Cong
    rw [Nat.pow_add 3 (k+1) d,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,Nat.mod_mod]
  exact Cong.mul (Cong.add (show Cong (3^(k+1+d)) 1 1 from rfl) eq)
    (show Cong (3^(k+1+d)) (4^p) (4^p) from rfl)

/-- Dropping high digits preserves an entire qualifying set of positions. -/
theorem live_parent {k d e b m z : Nat} (de : d ≤ e) (h : LiveUnit k e b m z) :
    LiveUnit k d b m (z%3^d) := by
  obtain ⟨_,p,hp,_,hx,ts,hz,nd,sz,valid⟩ := h
  have lt : k+1+d ≤ k+1+e := by omega
  refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), p, hp, ?_⟩
  rw [← start_parent (k:=k) (p:=p) (z:=z) de]
  refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)),?_,ts,hz,nd,sz,?_⟩
  · rwa [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega : 1 ≤ k+1+d))]
  · intro t ht
    obtain ⟨le,pass⟩ := valid _ ht
    refine ⟨le,?_⟩
    rw [good_congr (show Cong (3^(k+1+d))
      (start k e p z % 3^(k+1+d) *4^t) (start k e p z * 4^t) from Nat.mod_mul_mod ..)]
    exact good_drop lt pass

theorem label_inj {k d i j : Nat} (hi : i < 3^d) (hj : j < 3^d)
    (eq : label k d i = label k d j) : i = j := by
  obtain ⟨a,_,_,unique⟩ := label_bijection k d (label k d j) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  exact (unique _ hi eq).trans (unique _ hj rfl).symm

/-- n label digits identify the root, d digits the level being compared. -/
theorem same_root {k n d j i : Nat} (nd : n ≤ d) (hi : i < 3^n) :
    label k d j%3^n = label k n i ↔ j%3^n = i := by
  rw [label_parent nd]
  exact ⟨label_inj (Nat.mod_lt _ (Nat.pow_pos (by decide))) hi,congrArg _⟩

open Classical in
noncomputable def survivors (d n base : Nat) (test : Nat → Prop) : List Nat :=
  (List.range (3^d)).filter fun z => decide (z%3^n = base ∧ test z)

open Classical in
theorem survivor {d n base z : Nat} {test : Nat → Prop} :
    z ∈ survivors d n base test ↔ z < 3^d ∧ z%3^n = base ∧ test z := by
  rw [survivors,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem survivor_nodup (d n base : Nat) (test : Nat → Prop) :
    (survivors d n base test).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

theorem equal_histories (k d n b m i : Nat) (nd : n ≤ d) (hi : i < 3^n) :
    (survivors d n i (LiveExponent k d b m)).length =
    (survivors d n (label k n i) (LiveUnit k d b m)).length := by
  let exps := survivors d n i (LiveExponent k d b m)
  let units := survivors d n (label k n i) (LiveUnit k d b m)
  have valid : ∀ j ∈ exps, j < 3^d := fun _ h => (survivor.mp h).1
  have dup : exps.Nodup := survivor_nodup ..
  have nd' : (exps.map (label k d)).Nodup :=
    List.pairwise_map.mpr (dup.imp_of_mem fun a b neq eq =>
      neq (label_inj (valid _ a) (valid _ b) eq))
  have iff : ∀ z, z ∈ exps.map (label k d) ↔ z ∈ units := by
    intro z
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      obtain ⟨lt,base,live⟩ := survivor.mp hj
      have v := (live_equiv lt).mp live
      exact survivor.mpr ⟨v.1,(same_root nd hi).mpr base,v⟩
    · intro h
      obtain ⟨lt,base,live⟩ := survivor.mp h
      obtain ⟨j,hj,rfl,_⟩ := label_bijection k d z lt
      exact List.mem_map.mpr ⟨j,survivor.mpr ⟨hj,(same_root nd hi).mp base,
        (live_equiv hj).mpr live⟩,rfl⟩
  have size := Nat.le_antisymm (subset_size nd' (fun z => (iff z).mp))
    (subset_size (show units.Nodup from survivor_nodup ..) (fun z => (iff z).mpr))
  rwa [List.length_map] at size

end LocalBounds.Manuscript
