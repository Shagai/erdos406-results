import LocalBounds.Coverage

/-!
Close an overapproximation of the depth-57 survivors. No multiplicity,
order or liveness claim in the input data is trusted. If enough distinct
hits remain, a tight list forces *every* entry to survive every further digit.
-/
namespace LocalBounds

abbrev Word := Nat × Nat

def admits (r : Nat) (a : Word) := (a.1 + a.2*r) % 3 != 2

def pushDigit (r : Nat) (a : Word) : Word := ((a.1 + a.2*r)/3, a.2)

/-- All three possible common extensions must be ruled out. -/
def dies : Nat → List Word → Bool
  | 0, _ => false
  | n+1, xs =>
    [0,1,2].all fun i =>
      !(xs.all (admits i)) || dies n (xs.map (pushDigit i))

def highWord (n x t : Nat) : Word :=
  let w := mpow (3^(57+n)) 4 t
  (x*w / 3^57, w)

def crop (b : Nat) (e : Entry) := e.offsets.filter (fun t => decide (t ≤ b))

def resolved (b cap n : Nat) (e : Entry) : Bool :=
  let os := crop b e
  decide (os.length ≤ cap) ||
    (os.length == cap+1 && dies n (os.map (highWord n e.x)))

theorem survives {n r : Nat} {xs : List Word}
    (h : ∀ a ∈ xs, good n (a.1 + a.2*r) = true) : dies n xs = false := by
  induction n generalizing xs r with
  | zero => rfl
  | succ n ih =>
    have ok : ∀ a ∈ xs, admits (r%3) a = true ∧
        good n ((pushDigit (r%3) a).1 + (pushDigit (r%3) a).2*(r/3)) = true := by
      intro a ha
      specialize h a ha
      have e : a.1 + a.2*r = (a.1+a.2*(r%3)) + 3*(a.2*(r/3)) := by
        calc
          _ = a.1 + a.2*(r%3+3*(r/3)) := by rw [Nat.mod_add_div]
          _ = _ := by grind
      rw [e, good, Bool.and_eq_true, Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left _ _ (by decide : 0 < 3)] at h
      exact h
    have g := ih (xs := xs.map (pushDigit (r%3))) (r := r/3) (by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      exact (ok a ha).2)
    have aok : xs.all (admits (r%3)) = true :=
      List.all_eq_true.mpr fun a ha => (ok a ha).1
    apply Bool.eq_false_iff.mpr
    intro no
    rw [dies, List.all_eq_true] at no
    specialize no (r%3) (by simp; omega)
    simp only [aok, g, Bool.not_true, Bool.or_self, Bool.false_eq_true] at no

theorem highWord_good {n x t : Nat} (h : good (57+n) (x*4^t) = true) :
    let a := highWord n (x%3^57) t
    good n (a.1 + a.2*(x / 3^57)) = true := by
  let w := mpow (3^(57+n)) 4 t
  have eq : Cong (3^(57+n)) (x*w) (x*4^t) := by
    unfold w Cong
    rw [mpow_eq, Nat.mul_mod_mod]
  have val : x*w = (x%3^57)*w + 3^57*(w*(x/3^57)) := by
    calc
      _ = (x%3^57+3^57*(x/3^57))*w := by rw [Nat.mod_add_div]
      _ = _ := by rw [Nat.add_mul, Nat.mul_assoc (3^57), Nat.mul_comm (x / 3^57)]
  rw [← good_congr eq, val, good_affine, Bool.and_eq_true] at h
  exact h.2

theorem tight {ts os : List Nat} (nd : ts.Nodup) (sub : ∀ t ∈ ts, t ∈ os)
    (size : os.length ≤ ts.length) : ∀ t ∈ os, t ∈ ts := by
  intro t ht
  apply Classical.byContradiction
  intro ne
  have f := subset_size (xs := t :: ts) (ys := os) (List.nodup_cons.mpr ⟨ne,nd⟩) (by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ht
    · exact sub _ hu)
  simp only [List.length_cons] at f
  omega

/-- A bound on *any* finite list of distinct half-offsets anchored at zero. -/
def OffsetBound (b l cap : Nat) : Prop :=
  ∀ (x : Nat) (ts : List Nat), x % 3 = 1 → 0 ∈ ts → ts.Nodup →
    (∀ t ∈ ts, t ≤ b ∧ good l (x*4^t) = true) → ts.length ≤ cap

theorem close_table {c : Case} {table : List Entry} {b cap n : Nat}
    (cover : Covered c table) (span : b ≤ c.span) (target : c.cap ≤ cap)
    (endgame : table.all (resolved b cap n) = true) :
    OffsetBound b (57+n) cap := by
  intro x ts hx hz nd h
  apply Nat.le_of_not_lt
  intro many
  obtain ⟨e,he,ex,all⟩ := cover x hx ts hz nd (Nat.lt_of_le_of_lt target many)
    (fun t ht => ⟨Nat.le_trans (h t ht).1 span, good_drop (by omega) (h t ht).2⟩)
  have sub : ∀ t ∈ ts, t ∈ crop b e := fun t ht =>
    List.mem_filter.mpr ⟨all _ ht, decide_eq_true (h t ht).1⟩
  have cert := List.all_eq_true.mp endgame e he
  simp only [resolved, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at cert
  rcases cert with fits | ⟨size, dead⟩
  · exact Nat.not_lt_of_le (Nat.le_trans (subset_size nd sub) fits) many
  · have full := tight nd sub (by omega)
    have alive := survives (n:=n) (r:=x/3^57) (xs := (crop b e).map (highWord n e.x)) (by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
      rw [ex]
      exact highWord_good (h t (full t ht)).2)
    simp [dead] at alive

end LocalBounds
