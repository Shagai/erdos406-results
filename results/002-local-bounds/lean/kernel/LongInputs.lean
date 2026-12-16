import LocalBounds.Blocks

/-! Coverage of the first fifteen trits and all eighty-one depth-19 root lists. -/
namespace LocalBounds.Kernel.Long

structure Segment (p n : Nat) (xs : Points) : Prop where
  checked : anchorsAux 14 n p (mpow (3^57) 4 p) [] = xs

theorem append {p n m : Nat} {low high : Points}
    (a : Segment p n low) (b : Segment (p+n) m high) :
    Segment p (n+m) (high ++ low) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  constructor
  rw [mpow_eq] at a b ⊢
  rw [scan_split, scan_append 14 (p+n), a, b]

noncomputable def retain (i : Nat) (ps : Points) :=
  ps.filter fun z => quickGood 4 (z.2 / 14348907 + i*z.2)

theorem retain_eq (i : Nat) (xs : Points) : seed 14 i (retain i xs) = seed 14 i xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    change seed 14 i (List.filter _ (z::xs)) = install 14 i z (seed 14 i xs)
    rw [List.filter_cons,quickGood_eq]
    split
    · change install 14 i z (seed 14 i (retain i xs)) = _
      rw [ih]
    next bad =>
      change seed 14 i (retain i xs) = _
      rw [ih]
      exact (if_neg bad).symm

structure Selected (i : Nat) (xs ys : Points) : Prop where
  eq : retain i xs = ys

theorem combine {i : Nat} {xs ys us vs : Points}
    (h : Selected i xs us) (k : Selected i ys vs) : Selected i (xs ++ ys) (us ++ vs) := by
  constructor
  rw [← h.eq, ← k.eq]
  exact List.filter_append xs ys

theorem anchors_eq {xs : Points} (p : Segment 0 9565938 xs) : anchors long = xs := by
  have h := p.checked
  rw [mpow_eq, Nat.pow_zero, show (1:Nat) % 3^57 = 1 by decide] at h
  unfold anchors
  rw [show long.period + long.span = 9565938 by decide]
  exact h

def Remaining (pages : List Points) : Prop :=
  ∀ i ps, pages[i]? = some ps → rootOK long longTable ps i = true

theorem selected_eq {xs ys : Points} {i : Nat} (p : Segment 0 9565938 xs)
    (e : Selected i xs ys) :
    rootOK long longTable (anchors long) i = rootOK long longTable ys i := by
  rw [anchors_eq p, ← e.eq]
  unfold rootOK
  rw [show long.k = 14 by rfl, retain_eq]

def RootRange (xs : Points) (start count : Nat) (pages : List Points) : Prop :=
  pages.length = count ∧ ∀ i ps, pages[i]? = some ps → Selected (start+i) xs ps

theorem one {xs ys : Points} {i : Nat} (h : Selected i xs ys) : RootRange xs i 1 [ys] := by
  refine ⟨rfl, ?_⟩
  rintro (_|j) ps eq
  · simp at eq; subst ps; exact h
  · simp at eq

theorem join {xs : Points} {start n m : Nat} {left right : List Points}
    (h : RootRange xs start n left) (k : RootRange xs (start+n) m right) :
    RootRange xs start (n+m) (left ++ right) := by
  refine ⟨by rw [List.length_append,h.1,k.1],?_⟩
  intro i ps hi
  by_cases lt : i < left.length
  · rw [List.getElem?_append_left lt] at hi
    exact h.2 _ _ hi
  · rw [List.getElem?_append_right (by omega)] at hi
    have := k.2 _ _ hi
    rw [show start+n+(i-left.length) = start+i by have := h.1; omega] at this
    exact this

theorem remaining_iff {xs : Points} {pages : List Points}
    (p : Segment 0 9565938 xs) (e : RootRange xs 0 81 pages) :
    Remaining pages ↔ check long longTable = true := by
  rw [check, List.all_eq_true]
  constructor
  · intro h i hi
    have bound : i < pages.length := by rw [e.1]; exact List.mem_range.mp hi
    have mem := List.getElem?_eq_getElem bound
    have s := e.2 i _ mem
    rw [Nat.zero_add] at s
    rw [selected_eq p s]
    exact h i _ mem
  · intro h i ps hi
    have s := e.2 i ps hi
    rw [Nat.zero_add] at s
    rw [← selected_eq p s]
    exact h _ (List.mem_range.mpr (by
      change i < 81
      rw [← e.1]
      exact List.getElem?_eq_some_iff.mp hi |>.choose))

end LocalBounds.Kernel.Long
