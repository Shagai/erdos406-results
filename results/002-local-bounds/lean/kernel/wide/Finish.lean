import Wide.Transfer
namespace LocalBounds.Wide

set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev Gate := Nat → Nat → Masks → Bool
def narrowRows (f : Gate) (a d : Nat) (s : Bool) (ys : Rows) : Data → Rows
  | .nil => ys
  | .cons p q w m t =>
    let rest := narrowRows f a d s ys t
    if second p = s ∧ f q w m = true then .cons p ((q+w*a)/d) w rest else rest

def originalOrder (f : Gate) (a d : Nat) (xs : Data) : Rows :=
  narrowRows f a d true (narrowRows f a d false .nil xs) xs

theorem narrow_mem {f : Gate} {a d p : Nat} {s : Bool} {ys : Rows} {xs : Data}
    (hp : p ∈ (narrowRows f a d s ys xs).positions) :
    p ∈ ys.positions ∨ (p ∈ xs.positions ∧ second p = s) := by
  induction xs with
  | nil => exact .inl hp
  | cons t q w m xs ih =>
    rw [narrowRows] at hp
    simp only [Data.positions,List.mem_cons]
    split at hp
    next h =>
      rw [Rows.positions,List.mem_cons] at hp
      rcases hp with rfl|hp
      · exact .inr ⟨.inl rfl,h.1⟩
      · exact (ih hp).imp_right fun a => ⟨.inr a.1,a.2⟩
    next => exact (ih hp).imp_right fun a => ⟨.inr a.1,a.2⟩

theorem narrow_desc (f : Gate) (a d : Nat) {s : Bool} {ys : Rows} {xs : Data}
    (ord : xs.Sorted) (rest : ys.Desc)
    (lower : ∀ p, second p = s → ∀ t ∈ ys.positions, t ≤ p) :
    (narrowRows f a d s ys xs).Desc := by
  induction xs with
  | nil => exact rest
  | cons p q w m xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    simp only [narrowRows]
    split
    next h =>
      refine Rows.desc_cons.mpr ⟨?_,ih tail⟩
      intro t ht
      rcases narrow_mem ht with old|⟨mem,eq⟩
      · exact lower p h.1 _ old
      · have le := head t mem
        have same : span ≤ t ↔ span ≤ p := by
          rw [← Nat.ble_eq, ← Nat.ble_eq]
          exact iff_of_eq (congrArg (· = true) (eq.trans h.1.symm))
        unfold rank at le
        split at le <;> split at le <;> omega
    next => exact ih tail

theorem ordered (f : Gate) (a d : Nat) {xs : Data} (ord : xs.Sorted) :
    (originalOrder f a d xs).Desc := by
  apply narrow_desc f a d ord
  · exact narrow_desc f a d ord List.Pairwise.nil (by simp [Rows.positions])
  · intro p hp t ht
    have late : span ≤ p := Nat.ble_eq.mp hp
    rcases narrow_mem ht with h|⟨_,he⟩
    · simp [Rows.positions] at h
    · have early : ¬span ≤ t := fun h => by rw [show second t = true from Nat.ble_eq.mpr h] at he; contradiction
      omega

theorem narrow_keep (f : Gate) (a d : Nat) (s : Bool) (xs : Data) {ys : Rows} {n r t : Nat}
    (h : Rows.Active n r t ys) : Rows.Active n r t (narrowRows f a d s ys xs) := by
  induction xs with
  | nil => exact h
  | cons p q w m xs ih =>
    simp only [narrowRows]
    split
    · exact .inr ih
    · exact ih

def Keeps (f : Gate) (a d n r u : Nat) : Prop :=
  ∀ q w m, Valid w m → good 26 (q+w*u) = true →
    f q w m = true ∧ good n ((q+w*a)/d+w*r) = true

theorem narrow_hit {f : Gate} {a d n r t u : Nat} (k : Keeps f a d n r u)
    {xs : Data} (ok : xs.Lawful) (h : Usable 26 u t xs) (ys : Rows) :
    Rows.Active n r t (narrowRows f a d (second t) ys xs) := by
  induction xs with
  | nil => contradiction
  | cons p q w m xs ih =>
    simp only [narrowRows]
    rcases h with ⟨rfl,g⟩|h
    · obtain ⟨passed,live⟩ := k q w m ok.1 g
      rw [if_pos (And.intro rfl passed)]
      exact .inl ⟨rfl,live⟩
    · split
      · exact .inr (ih ok.2 h)
      · exact ih ok.2 h

theorem ordered_hit {f : Gate} {a d n r t u : Nat} (k : Keeps f a d n r u)
    {xs : Data} (ok : xs.Lawful) (h : Usable 26 u t xs) :
    Rows.Active n r t (originalOrder f a d xs) := by
  cases e : second t with
  | true =>
    have g := narrow_hit k ok h (narrowRows f a d false .nil xs)
    rw [e] at g
    exact g
  | false =>
    have g := narrow_hit k ok h .nil
    rw [e] at g
    exact narrow_keep f a d true xs g

def f11 (r : Nat) : Gate := fun q _ m =>
  !(Nat.beq (Nat.land (mask q m) (Nat.shiftLeft 1 r)) 0)
noncomputable def f16 (r s : Nat) : Gate := fun q w m => !(live q w r s m)

theorem half_eq (s : Bool) (r : Nat) (ys : Rows) (xs : Data) :
    half s r ys xs = narrowRows (f11 r) r 177147 s ys xs := by
  induction xs with
  | nil => rfl
  | cons p q w m xs ih =>
    change Bool.rec (motive:=fun _ => Rows) (half s r ys xs)
      (ready p q w r m (half s r ys xs)) (second p == s) = _
    rw [ih,narrowRows]
    cases h : Nat.beq (Nat.land (mask q m) (Nat.shiftLeft 1 r)) 0 <;>
      cases second p <;> cases s <;> simp only [ready,f11,h] <;> rfl

theorem hs_eq (side : Bool) (r s : Nat) (ys : Rows) (xs : Data) :
    hs side r s ys xs = narrowRows (f16 r s) (r+s*177147) 43046721 side ys xs := by
  induction xs with
  | nil => rfl
  | cons p q w m xs ih =>
    change Bool.rec (motive:=fun _ => Rows) (hs side r s ys xs)
      (Bool.rec (motive:=fun _ => Rows)
        (Rows.cons p ((q+w*(r+s*177147))/43046721) w (hs side r s ys xs))
        (hs side r s ys xs) (live q w r s m)) (second p == side) = _
    rw [ih,narrowRows]
    unfold f16
    cases second p <;> cases side <;> cases live q w r s m <;> rfl

theorem mark_ne {m i : Nat} (g : At m i) :
    Nat.beq (Nat.land m (Nat.shiftLeft 1 i)) 0 = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have k := at_and.mpr (And.intro g (at_one.mpr rfl))
  rw [Nat.beq_eq.mp h] at k
  exact at_zero k

theorem keeps11 (u : Nat) : Keeps (f11 (u%177147)) (u%177147) 177147 15 (u/177147) u := by
  intro q w m ok h
  refine ⟨?_,split_digits (k:=11) (n:=15) h⟩
  simp only [f11,mark_ne (mask_sound ok (low11 h)),Bool.not_false]

theorem keeps16 (u : Nat) : Keeps (f16 (u%177147) (u/177147%243))
    (u%177147+(u/177147%243)*177147) 43046721 10 (u/43046721) u := by
  intro q w m ok h
  constructor
  · have v : Cong (3^5) (m.inv*w) 1 := Cong.down ok.1 (by decide)
    have hi : At (roll 243 m.small m.inv ((q+(u%177147)*w)/177147)) (u/177147%243) := by
      apply roll_sound (n:=5) (Nat.mod_lt _ (by decide)) v ok.2.2
      rw [good_congr (Cong.add (Eq.refl (((q+(u%177147)*w)/177147)%3^5))
        (show Cong (3^5) (w*(u/177147%243)) (w*(u/177147)) from Nat.mul_mod_mod w _ (3^5)))]
      exact five h
    unfold f16 live
    rw [mark_ne (mask_sound ok (low11 h))]
    exact congrArg Bool.not (mark_ne hi)
  · rw [Nat.mul_comm (u/177147%243),← Nat.mod_mul]
    exact split_digits (k:=16) (n:=10) h

def Accounted (z u : Nat) (ps : List Nat) : Prop :=
  ∃ zs, leaf long longTable z ((u%3^26)*531441) zs = true ∧ ∀ t ∈ ps, t ∈ zs.positions

theorem test_sound {xs : Data} {ps : List Nat} {u z code : Nat}
    (ok : xs.Lawful) (ord : xs.Sorted) (cl : Cluster ps span 4)
    (first : ¬AllSecond ps) (usable : ∀ t ∈ ps, Usable 26 u t xs)
    (run : test z code xs = true) : Accounted z u ps := by
  rcases finish_or ok ord cl first usable run with h|h
  · unfold finish at h
    simp only [half_eq] at h
    have k := keeps11 u
    obtain ⟨zs,pass,inside⟩ := walk_sound cl (ordered _ _ _ ord)
      (fun t ht => ordered_hit k ok (usable t ht)) h
    refine ⟨zs,?_,inside⟩
    rwa [show u%3^26*531441 = u%177147*531441 + 94143178827*(u/177147%3^15) by
      rw [show 3^26 = (177147:Nat)*3^15 by decide, Nat.mod_mul]
      omega]
  · unfold finish2 at h
    simp only [hs_eq] at h
    have k := keeps16 u
    obtain ⟨zs,pass,inside⟩ := walk_sound cl (ordered _ _ _ ord)
      (fun t ht => ordered_hit k ok (usable t ht)) h
    refine ⟨zs,?_,inside⟩
    rwa [show u%3^26*531441 =
        (u%177147+(u/177147%243)*177147)*531441 + 3^28*(u/43046721%3^10) by
      rw [show 3^26 = (43046721:Nat)*3^10 by decide, Nat.mod_mul,
        Nat.mul_comm (u/177147%243),← Nat.mod_mul]
      omega]

end LocalBounds.Wide
