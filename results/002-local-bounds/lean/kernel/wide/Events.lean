import Wide.Masks

/-! A five-hit sliding window across the two periods.

Order the positions by their index modulo B, breaking ties in favor of
the second period. A legal group is read as second-period hits followed
by first-period hits. The last hit in that ordering must be in the first
period. This includes the tie at distance exactly B.
-/
namespace LocalBounds.Wide
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev span := 4782969

def rank (p : Nat) := if p < span then 2*p+1 else 2*(p-span)

def Data.positions : Data → List Nat
  | .nil => []
  | .cons p _ _ _ t => p::t.positions

def Data.Sorted (xs : Data) : Prop :=
  xs.positions.Pairwise fun p t => rank t ≤ rank p

def Data.Lawful : Data → Prop
  | .nil => True
  | .cons _ _ w m t => Valid w m ∧ t.Lawful

def Usable (n r t : Nat) : Data → Prop
  | .nil => False
  | .cons p q w _ xs => (t = p ∧ good n (q+w*r) = true) ∨ Usable n r t xs

theorem usable_mem {n r t : Nat} {xs : Data} (h : Usable n r t xs) :
    t ∈ xs.positions := by
  induction xs with
  | nil => contradiction
  | cons p q w m xs ih =>
    rw [Data.positions,List.mem_cons]
    exact h.imp And.left ih

def AllSecond (ps : List Nat) : Prop := ∀ t ∈ ps, span ≤ t

structure Reached (ps : List Nat) (j : Nat) (s : State) : Prop where
  a : 1 ≤ ps.length → At s.a j
  b : 2 ≤ ps.length → At s.b j
  c : 3 ≤ ps.length → At s.c j
  d : 4 ≤ ps.length → At s.d j
  e : 5 ≤ ps.length → ¬AllSecond ps → At s.e j
  g : 1 ≤ ps.length → AllSecond ps → At s.g j
  h : 2 ≤ ps.length → AllSecond ps → At s.h j
  i : 3 ≤ ps.length → AllSecond ps → At s.i j

theorem preserve {ps : List Nat} {j : Nat} {s : State} (old : Reached ps j s)
    (v : Nat) (side : Bool) : Reached ps j (hit s v side) := by
  cases side <;> constructor
  · exact fun h => at_or.mpr (.inl (old.a h))
  · exact fun h => at_or.mpr (.inl (old.b h))
  · exact fun h => at_or.mpr (.inl (old.c h))
  · exact fun h => at_or.mpr (.inl (old.d h))
  · exact fun h h' => at_or.mpr (.inl (old.e h h'))
  · exact old.g
  · exact old.h
  · exact old.i
  · exact fun h => at_or.mpr (.inl (old.a h))
  · exact fun h => at_or.mpr (.inl (old.b h))
  · exact fun h => at_or.mpr (.inl (old.c h))
  · exact fun h => at_or.mpr (.inl (old.d h))
  · exact old.e
  · exact fun h h' => at_or.mpr (.inl (old.g h h'))
  · exact fun h h' => at_or.mpr (.inl (old.h h h'))
  · exact fun h h' => at_or.mpr (.inl (old.i h h'))

theorem grow {ps : List Nat} {p j v : Nat} {s : State}
    (hp : p ∈ ps) (e : span ≤ p → AllSecond ps)
    (old : Reached (ps.erase p) j s) (mark : At v j) :
    Reached ps j (hit s v (second p)) := by
  have size := List.length_erase_of_mem hp
  by_cases small : span ≤ p
  · have side : second p = true := Nat.ble_eq.mpr small
    rw [side]
    have every := e small
    have earlier : AllSecond (ps.erase p) :=
      fun _ ht => every _ (List.mem_of_mem_erase ht)
    constructor
    · exact fun _ => at_or.mpr (.inr mark)
    · exact fun h => at_or.mpr (.inr (at_and.mpr ⟨mark,old.g (by omega) earlier⟩))
    · exact fun h => at_or.mpr (.inr (at_and.mpr ⟨mark,old.h (by omega) earlier⟩))
    · exact fun h => at_or.mpr (.inr (at_and.mpr ⟨mark,old.i (by omega) earlier⟩))
    · exact fun _ bad => (bad every).elim
    · exact fun _ _ => at_or.mpr (.inr mark)
    · exact fun h _ => at_or.mpr (.inr (at_and.mpr ⟨mark,old.g (by omega) earlier⟩))
    · exact fun h _ => at_or.mpr (.inr (at_and.mpr ⟨mark,old.h (by omega) earlier⟩))
  · have side : second p = false := Bool.eq_false_iff.mpr (fun u => small (Nat.ble_eq.mp u))
    rw [side]
    constructor
    · exact fun _ => at_or.mpr (.inr mark)
    · exact fun h => at_or.mpr (.inr (at_and.mpr ⟨mark,old.a (by omega)⟩))
    · exact fun h => at_or.mpr (.inr (at_and.mpr ⟨mark,old.b (by omega)⟩))
    · exact fun h => at_or.mpr (.inr (at_and.mpr ⟨mark,old.c (by omega)⟩))
    · exact fun h _ => at_or.mpr (.inr (at_and.mpr ⟨mark,old.d (by omega)⟩))
    · exact fun _ h => (small (h p hp)).elim
    · exact fun _ h => (small (h p hp)).elim
    · exact fun _ h => (small (h p hp)).elim

/-- It is enough to set the bit on every row which could still be a hit.
The scan may ignore other positions or add arbitrary bits for them. -/
inductive Tracks (n r j : Nat) : Data → State → Prop
  | nil : Tracks n r j .nil empty
  | visit {xs : Data} {s : State} {p q w v : Nat} {m : Masks}
      (sub : Tracks n r j xs s)
      (marks : good n (q+w*r) = true → At v j) :
      Tracks n r j (.cons p q w m xs) (hit s v (second p))
  | skipRow {xs : Data} {s : State} {p q w : Nat} {m : Masks}
      (sub : Tracks n r j xs s)
      (miss : good n (q+w*r) ≠ true) :
      Tracks n r j (.cons p q w m xs) s

def Diameter (ps : List Nat) : Prop := ∀ p ∈ ps, ∀ t ∈ ps, p ≤ t+span

theorem Tracks.progress {n r j : Nat} {xs : Data} {s : State} (run : Tracks n r j xs s)
    (ord : xs.Sorted) {ps : List Nat} (nd : ps.Nodup) (width : Diameter ps)
    (alive : ∀ t ∈ ps, Usable n r t xs) : Reached ps j s := by
  induction run generalizing ps with
  | nil =>
    have h : ps = [] := List.eq_nil_iff_forall_not_mem.mpr fun t ht => alive t ht
    subst ps
    constructor <;> simp
  | @skipRow xs s p q w m sub miss ih =>
    have tail := (List.pairwise_cons.mp ord).2
    exact ih tail nd width fun t ht => (alive t ht).resolve_left fun h => miss h.2
  | @visit xs s p q w v m sub mark ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases take : p ∈ ps ∧ good n (q+w*r) = true
    · have prev : ∀ t ∈ ps.erase p, Usable n r t xs := by
        intro t ht
        have ne : t ≠ p := by
          intro eq
          subst t
          exact nd.not_mem_erase ht
        exact (alive t (List.mem_of_mem_erase ht)).resolve_left fun h => ne h.1
      have small : Diameter (ps.erase p) := fun t ht u hu =>
        width t (List.mem_of_mem_erase ht) u (List.mem_of_mem_erase hu)
      apply grow take.1 _ (ih tail (nd.erase p) small prev) (mark take.2)
      intro late t ht
      by_cases eq : t = p
      · exact eq.symm ▸ late
      · have found := prev t ((List.mem_erase_of_ne eq).mpr ht)
        have rankle := head t (usable_mem found)
        have le := width p take.1 t ht
        simp only [rank] at rankle
        split at rankle <;> split at rankle <;> omega
    · apply preserve
      exact ih tail nd width fun t ht =>
        (alive t ht).resolve_left fun h => take ⟨h.1 ▸ ht,h.2⟩

end LocalBounds.Wide
