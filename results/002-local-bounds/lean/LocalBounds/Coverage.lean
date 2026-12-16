import LocalBounds.Seeds
import LocalBounds.Powers

/-!
Correctness of the complete search. There is no trust in a pruning census or in
the program that wrote the tables. A table may overapproximate the feasible groups.
-/
namespace LocalBounds

/-- Every group passing at 57 within the span, normalized at its first hit,
is included in some row with the correct starting residue. -/
def Covered (c : Case) (table : List Entry) : Prop :=
  ∀ x : Nat, x % 3 = 1 → ∀ ts : List Nat, 0 ∈ ts → ts.Nodup → c.cap < ts.length →
    (∀ t ∈ ts, t ≤ c.span ∧ good 57 (x*4^t) = true) →
      ∃ e ∈ table, e.x = x % 3^57 ∧ ∀ t ∈ ts, t ∈ e.offsets

theorem truncate_label {c : Case} (hk : c.k ≤ 18) (i u : Nat) :
    Cong (3^57) (1+3^(c.k+1)*(i+c.roots*(u % 3^38)))
      (1+3^(c.k+1)*(i+c.roots*u)) := by
  have d : (3^(c.k+1)*c.roots)*3^38 = 3^57 := by
    unfold Case.roots
    rw [← Nat.pow_add, ← Nat.pow_add, show c.k+1+(18-c.k)+38 = 57 by omega]
  have sm := scale_congr (3^(c.k+1)*c.roots)
    (show Cong (3^38) (u%3^38) u from Nat.mod_mod ..)
  rw [d] at sm
  rw [Nat.mul_add, Nat.mul_add (3^(c.k+1)) i (c.roots*u),
    ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Cong.add (Eq.refl _) (Cong.add (Eq.refl _) sm)

theorem offsets_size {p : Nat} {ts : List Nat} (nd : ts.Nodup) :
    (ts.map (p+·)).Nodup :=
  nodup_map nd (fun _ _ _ _ h => Nat.add_left_cancel h)

theorem leaf_sound {c : Case} {table : List Entry} {p x i u : Nat} {ts : List Nat}
    {zs : Rows} (hk : c.k ≤ 18) (hp : p < c.period)
    (xeq : Cong (3^57) x ((1+3^(c.k+1)*(i+c.roots*u))*4^p))
    (zero : 0 ∈ ts) (nd : ts.Nodup) (many : c.cap < ts.length)
    (bound : ∀ t ∈ ts, t ≤ c.span)
    (inside : ∀ t ∈ ts, p+t ∈ zs.positions)
    (result : leaf c table i (u % 3^38) zs = true) :
    ∃ e ∈ table, e.x = x % 3^57 ∧ ∀ t ∈ ts, t ∈ e.offsets := by
  have first : p ∈ zs.positions := by simpa using inside 0 zero
  have inPeers : ∀ t ∈ ts, p+t ∈ peers p c.span zs.positions := by
    intro t ht
    exact List.mem_filter.mpr ⟨inside t ht, decide_eq_true ⟨by omega,
      Nat.add_le_add_left (bound t ht) p⟩⟩
  have size : c.cap < (peers p c.span zs.positions).length := by
    have h := subset_size (offsets_size (p := p) nd) (ys := peers p c.span zs.positions)
      (by
        intro v hv
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
        exact inPeers t ht)
    rw [List.length_map] at h
    omega
  simp only [leaf, List.all_eq_true] at result
  specialize result p first
  simp only [coveredAt, if_pos hp, if_neg (Nat.not_le.mpr size), List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at result
  obtain ⟨e,he,eq,sub⟩ := result
  refine ⟨e, he, ?_, ?_⟩
  · rw [eq, mpow_eq, Nat.mul_mod_mod]
    exact (Cong.mul (truncate_label (c:=c) hk i u) (show Cong (3^57) (4^p) (4^p)
      from rfl)).trans xeq.symm
  · intro t ht
    simpa using sub _ (inPeers t ht)

/-- No counterexample escapes the common-label search. The antecedent names
the exact executable Boolean, including anchors, roots, pruning and all leaves. -/
theorem check_sound {c : Case} {table : List Entry} (hk : c.k ≤ 18)
    (ok : check c table = true) : Covered c table := by
  intro x hx ts hz nd many pass
  obtain ⟨p,hp,z,hx⟩ := label_exists c.k x hx
  change p < c.period at hp
  let i := z % c.roots
  let u := z / c.roots
  have xe : Cong (3^57) x ((1+3^(c.k+1)*(i+c.roots*u))*4^p) := by
    unfold i u
    rw [Nat.mod_add_div]
    exact hx
  have cl : Cluster (ts.map (p+·)) c.span c.cap := by
    refine ⟨offsets_size nd, by simpa only [List.length_map] using many, ?_⟩
    intro a ha b hb
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    have := (pass t ht).1
    omega
  have live : ∀ v ∈ ts.map (p+·), Rows.Active 38 u v (seed c.k i (anchors c)) := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    obtain ⟨bound,g⟩ := pass t ht
    apply start_active (c:=c) hk (by omega)
    rw [Nat.pow_add 4 p t, ← Nat.mul_assoc _ (4^p) (4^t), ← good_congr (Cong.mul xe
      (show Cong (3^57) (4^t) (4^t) from rfl))]
    exact g
  have ord : (seed c.k i (anchors c)).Desc :=
    seed_sorted (anchors_sorted (acc:=[]) (p:=0) (by simp [anchorInv]) 1 c.k _) _ _
  have ir : i ∈ List.range c.roots := List.mem_range.mpr (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  have proof := List.all_eq_true.mp ok i ir
  obtain ⟨zs,fin,inside⟩ := walk_sound cl ord live proof
  simp only [Nat.one_mul, Nat.zero_add] at fin
  exact leaf_sound hk hp xe hz nd many (fun t ht => (pass t ht).1)
    (fun t ht => inside _ (List.mem_map.mpr ⟨t,ht,rfl⟩)) fin

end LocalBounds
