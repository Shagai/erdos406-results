import LocalBounds.Fast

/-!
Kernel proof packaging. Split the initial scan into intervals. At each root
only retain anchors passing the first four shared digits. Each segment and
each sieve equality is checked before its use in a proof about the entire scan.
-/
namespace LocalBounds.Kernel
open Rows
abbrev Points := List (Nat × Nat)
def cfg (b : Nat) : Case := ⟨11,b,3⟩

theorem scan_append (k p n a : Nat) (acc : Points) :
    anchorsAux k n p a acc = anchorsAux k n p a [] ++ acc := by
  induction n generalizing p a acc with
  | zero => rfl
  | succ n ih =>
    simp only [anchorsAux]
    split
    · rw [ih _ _ ((p,a)::acc), ih _ _ [(p,a)]]; simp
    · rw [ih _ _ acc]

theorem scan_split (k p n m : Nat) (acc : Points) :
    anchorsAux k (n+m) p (4^p % 3^57) acc =
    anchorsAux k m (p+n) (4^(p+n) % 3^57) (anchorsAux k n p (4^p % 3^57) acc) := by
  induction n generalizing p acc with
  | zero => simp [anchorsAux]
  | succ n ih =>
    simp only [Nat.succ_add, anchorsAux]
    rw [Nat.mul_mod_mod, ← Nat.pow_succ' (m:=4), ih, show p+1+n = p+(n+1) by omega]

structure Segment (p n : Nat) (ps : Points) : Prop where
  checked : anchorsAux 11 n p (mpow (3^57) 4 p) [] = ps

theorem joinSegment {p n m : Nat} {low high : Points}
    (a : Segment p n low) (b : Segment (p+n) m high) :
    Segment p (n+m) (high ++ low) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  constructor
  rw [mpow_eq] at a b ⊢
  rw [scan_split, scan_append 11 (p+n), a, b]

noncomputable def sieve (j : Nat) (ps : Points) :=
  ps.filter fun z => quickGood 4 (z.2 / 531441 + j*z.2)

theorem sieve_eq (i : Nat) (ps : Points) :
    seed 11 i (sieve (i%81) ps) = seed 11 i ps := by
  induction ps with
  | nil => rfl
  | cons z ps ih =>
    change seed 11 i (List.filter _ (z :: ps)) = install 11 i z (seed 11 i ps)
    rw [List.filter_cons, quickGood_eq]
    split
    · change install 11 i z (seed 11 i (sieve (i%81) ps)) = _
      rw [ih]
    next bad =>
      change seed 11 i (sieve (i%81) ps) = _
      rw [ih]
      have drop : good 7 (z.2 / 531441 + i*z.2) ≠ true := by
        intro h
        apply bad
        rw [good_congr (Cong.add (show Cong (3^4) (z.2 / 531441) (z.2 / 531441) from rfl)
          (show Cong (3^4) (i%81*z.2) (i*z.2) from Nat.mod_mul_mod ..))]
        exact good_drop (by decide) h
      simp only [install]
      exact (if_neg drop).symm

def Batch (b : Nat) (ps : Points) (lo n : Nat) : Prop :=
  (ps.Pairwise fun x y => y.1 ≤ x.1) →
    ∀ i, lo ≤ i → i < lo+n → rootOK (cfg b) shortTable ps i = true

theorem join {lo n m b : Nat} {ps : Points}
    (left : Batch b ps lo n) (right : Batch b ps (lo+n) m) : Batch b ps lo (n+m) := by
  intro ord i hi hj
  by_cases h : i < lo+n
  · exact left ord i hi h
  · exact right ord i (by omega) (by omega)

noncomputable def shard (b i : Nat) (pts : Points) : Bool :=
  fast b (leaf (cfg b) shortTable i) 38 (start i pts) 0 1

theorem single {b i : Nat} {ps pts : Points} (slice : sieve (i%81) ps = pts)
    (h : shard b i pts = true) : Batch b ps i 1 := by
  intro ord j hj hj'
  have eq : j = i := by omega
  subst j
  unfold shard at h
  rw [start_eq, ← slice, sieve_eq, fast_eq _ _ _ (seed_sorted ord 11 i)] at h
  exact h

theorem conclude {b : Nat} {ps : Points}
    (a : Segment 0 (177147+b) ps) (h : Batch b ps 0 2187) :
    check (cfg b) shortTable = true := by
  have points : anchors (cfg b) = ps := by
    obtain ⟨a⟩ := a
    rw [mpow_eq] at a
    exact a
  have sorted := anchors_sorted (acc:=[]) (p:=0) (by simp [anchorInv]) 1 11 (177147+b)
  change (anchors (cfg b)).Pairwise _ at sorted
  unfold check
  rw [points] at sorted ⊢
  refine List.all_eq_true.mpr fun i hi => h sorted i (Nat.zero_le _) ?_
  exact List.mem_range.mp hi

end LocalBounds.Kernel
