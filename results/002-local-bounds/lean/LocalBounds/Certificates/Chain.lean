import LocalBounds.Results

/-!
A second check of the numerical evidence. The search soundness theorem only
needs an overestimate at depth 57. Here we additionally verify each listed
start as a lower witness and reconstruct the exact subsequent lists, including
the empty final page. Exhaustiveness at every depth follows from coverage at 57.
-/
namespace LocalBounds.Certificates

def Group (b m d x : Nat) (ts : List Nat) : Prop :=
  0 ∈ ts ∧ ts.Nodup ∧ m ≤ ts.length ∧ ∀ t ∈ ts, t ≤ b ∧ good d (x*4^t) = true

def Viable (b m d x : Nat) : Prop :=
  x < 3^d ∧ x%3 = 1 ∧ ∃ ts, Group b m d x ts

def Encloses (b m d : Nat) (xs : List Entry) : Prop :=
  ∀ x, x%3 = 1 → ∀ ts, Group b m d x ts →
    ∃ e ∈ xs, e.x = x%3^d ∧ ∀ t ∈ ts, t ∈ e.offsets

def low (d x t : Nat) : Bool := good d (x * mpow (3^d) 4 t)

theorem low_eq (d x t : Nat) : low d x t = good d (x*4^t) := by
  rw [low, mpow_eq, good_congr (show Cong (3^d) (x*(4^t%3^d)) (x*4^t) from
    Nat.mul_mod_mod ..)]

def validRow (b m d : Nat) (e : Entry) := decide
    (e.x < 3^d ∧ e.x % 3 = 1 ∧ e.offsets.length = m ∧ e.offsets.Nodup ∧ 0 ∈ e.offsets) &&
  e.offsets.all fun t => decide (t ≤ b) && low d e.x t

theorem validRow_sound {b m d : Nat} {e : Entry} (v : validRow b m d e = true) :
    e.x < 3^d ∧ e.x%3 = 1 ∧ e.offsets.length = m ∧ Group b m d e.x e.offsets := by
  simp only [validRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, low_eq] at v
  obtain ⟨⟨lt,hx,len,nd,hz⟩,h⟩ := v
  exact ⟨lt,hx,len,hz,nd,Nat.le_of_eq len.symm,h⟩

def ascending : List Nat → Bool
  | [] => true
  | [_] => true
  | x::y::ys => decide (x < y) && ascending (y::ys)

theorem ascending_sound {xs : List Nat} (h : ascending xs = true) :
    xs.Pairwise (· < ·) := by
  match xs with
  | [] => exact List.Pairwise.nil
  | [x] => simp
  | x::y::ys =>
    simp only [ascending, Bool.and_eq_true, decide_eq_true_eq] at h
    have t := ascending_sound h.2
    refine List.pairwise_cons.mpr ⟨?_,t⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp t).1 z hz)
termination_by xs.length

def validPage (b m d : Nat) (xs : List Entry) :=
  xs.all (validRow b m d) && ascending (xs.map Entry.x)

theorem row {b m d : Nat} {xs : List Entry} (v : validPage b m d xs = true)
    {e : Entry} (he : e ∈ xs) : validRow b m d e = true :=
  List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp v).1 e he

/-- Each offset in a tight parent must pass the very same extension. -/
def advance (d : Nat) (xs : List Entry) : List Entry := [0,1,2].flatMap fun i =>
  xs.filterMap fun e =>
    let x := e.x + i*3^d
    if e.offsets.all (low (d+1) x) then some (Entry.mk x e.offsets) else none

theorem advance_sound {b m d : Nat} {xs : List Entry}
    (ok : validPage b m d xs = true) (cover : Encloses b m d xs) :
    Encloses b m (d+1) (advance d xs) := by
  rintro x hx ts ⟨hz,nd,many,live⟩
  obtain ⟨e,he,eq,sub⟩ := cover x hx ts
    ⟨hz,nd,many,fun t ht => ⟨(live t ht).1,good_drop (by omega) (live t ht).2⟩⟩
  have len := (validRow_sound (row ok he)).2.2.1
  have back := tight nd sub (by omega)
  let i := x / 3^d % 3
  have mem : i ∈ [0,1,2] := by unfold i; simp; omega
  have h : e.x + i*3^d = x % 3^(d+1) := by
    rw [eq,Nat.pow_succ,Nat.mod_mul,Nat.mul_comm i]
  have all : e.offsets.all (low (d+1) (e.x + i*3^d)) = true := by
    refine List.all_eq_true.mpr fun t ht => ?_
    rw [h, low_eq, good_congr (show Cong (3^(d+1)) (x % 3^(d+1)*4^t) (x*4^t) from
      Nat.mod_mul_mod ..)]
    exact (live t (back _ ht)).2
  refine ⟨⟨e.x + i*3^d, e.offsets⟩, List.mem_flatMap.mpr ⟨i,mem,?_⟩,h,sub⟩
  refine List.mem_filterMap.mpr ⟨e,he,?_⟩
  simp [all]

/-- This page lists the viable starting units once each. -/
structure ExactPage (b m d : Nat) (xs : List Entry) : Prop where
  distinct : (xs.map Entry.x).Nodup
  iff_viable : ∀ x, x ∈ xs.map Entry.x ↔ Viable b m d x
  complete : Encloses b m d xs
  genuine : ∀ e ∈ xs, e.offsets.length = m ∧ Group b m d e.x e.offsets

theorem exactPage {b m d : Nat} {xs : List Entry} (ok : validPage b m d xs = true)
    (cover : Encloses b m d xs) : ExactPage b m d xs := by
  refine ⟨?_,?_,cover,fun _ he => (validRow_sound (row ok he)).2.2⟩
  · exact (ascending_sound (Bool.and_eq_true _ _ |>.mp ok).2).imp
      (fun h => Nat.ne_of_lt h)
  · intro x
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      obtain ⟨lt,hx,_,g⟩ := validRow_sound (row ok he)
      exact ⟨lt,hx,e.offsets,g⟩
    · rintro ⟨lt,hx,ts,h⟩
      obtain ⟨e,he,ex,_⟩ := cover x hx ts h
      exact List.mem_map.mpr ⟨e,he,ex.trans (Nat.mod_eq_of_lt lt)⟩

/-- Pages are ordered by consecutive depth. No interpolation of counts. -/
inductive Chain (b m : Nat) : Nat → List Entry → List (List Entry) → Prop
  | last {d xs} (ok : validPage b m d xs = true) : Chain b m d xs []
  | step {d xs ys rest} (ok : validPage b m d xs = true)
      (transition : advance d xs = ys) (tail : Chain b m (d+1) ys rest) :
      Chain b m d xs (ys::rest)

def ExactSeries (b m d : Nat) (pages : List (List Entry)) : Prop :=
  ∀ i xs, pages[i]? = some xs → ExactPage b m (d+i) xs

theorem Chain.sound {b m d : Nat} {first : List Entry} {rest : List (List Entry)}
    (chain : Chain b m d first rest) (cover : Encloses b m d first) :
    ExactSeries b m d (first::rest) := by
  induction chain with
  | last ok =>
    rintro (_|i) xs h
    · simp at h; subst xs; exact exactPage ok cover
    · simp at h
  | @step d xs ys rest ok transition _ ih =>
    rintro (_|i) zs h
    · simp at h; subst zs; exact exactPage ok cover
    · have next := advance_sound ok cover
      rw [transition] at next
      rw [show d+i.succ = d+1+i by omega]
      exact ih next i zs h

theorem extract {c : Case} {xs : List Entry} (h : Covered c xs) :
    Encloses c.span (c.cap+1) 57 xs :=
  fun x hx ts g => h x hx ts g.1 g.2.1 g.2.2.1 g.2.2.2

theorem narrow {b b' b'' m d : Nat} {xs : List Entry} (le : b' ≤ b)
    (ok : validPage b'' m d xs = true) (cov : Encloses b m d xs) :
    Encloses b' m d (xs.filter fun e => e.offsets.all fun t => decide (t ≤ b')) := by
  rintro x hx ts ⟨hz,nd,many,live⟩
  obtain ⟨e,he,eq,sub⟩ := cov x hx ts
    ⟨hz,nd,many,fun t ht => ⟨Nat.le_trans (live t ht).1 le,(live t ht).2⟩⟩
  have len := (validRow_sound (row ok he)).2.2.1
  have back := tight nd sub (by omega)
  exact ⟨e,List.mem_filter.mpr ⟨he,List.all_eq_true.mpr fun t ht =>
    decide_eq_true (live t (back _ ht)).1⟩,eq,sub⟩

/-- The next trit of each product for the canonical representative. -/
def carryList (d : Nat) (e : Entry) : Entry × List Nat :=
  (e, e.offsets.map fun t => (e.x * mpow (3^(d+1)) 4 t) % 3^(d+1) / 3^d)

theorem carryList_eq (d : Nat) (e : Entry) :
    carryList d e = (e, e.offsets.map fun t => (e.x * 4^t) / 3^d % 3) := by
  simp only [carryList, mpow_eq, Nat.mul_mod_mod, Nat.pow_succ, Nat.mod_mul_right_div_self]

def blocked (d : Nat) (e : Entry) := [0,1,2].all fun i =>
  !(e.offsets.all (low (d+1) (e.x + i*3^d)))

theorem blocked_sound {d : Nat} {e : Entry} (h : blocked d e = true) :
    ∀ i < 3, ∃ t ∈ e.offsets, good (d+1) ((e.x+i*3^d)*4^t) = false := by
  intro i hi
  have g := List.all_eq_true.mp h i (by simp; omega)
  simp only [Bool.not_eq_true', List.all_eq_false, low_eq] at g
  obtain ⟨t,ht,bad⟩ := g
  exact ⟨t,ht,Bool.eq_false_iff.mpr bad⟩

end LocalBounds.Certificates
