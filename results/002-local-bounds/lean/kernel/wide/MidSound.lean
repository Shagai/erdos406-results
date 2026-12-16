import Wide.Mid

namespace LocalBounds.Wide.Mid
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

theorem weaken {t u : Nat} {xs : Data} (h : Usable 32 u t xs) : Usable 26 u t xs := by
  induction xs with
  | nil => contradiction
  | cons p q w m xs ih =>
    rcases h with ⟨rfl,g⟩|next
    · exact .inl ⟨rfl, good_drop (by decide) g⟩
    · exact .inr (ih next)

theorem remaining_accepts {slots z extra n u buf bad : Nat} {xs : Data}
    (h : remaining slots z extra xs n buf bad = true) (mark : At bad u) :
    ∃ s, safe (rot extra 243 (key u slots)) s z u xs = true := by
  induction n generalizing buf bad with
  | zero =>
    change Nat.beq bad 0 = true at h
    rw [Nat.beq_eq.mp h] at mark
    exact (at_zero mark).elim
  | succ n ih =>
    let r := Nat.land buf 262143
    let s := Nat.land (Nat.shiftRight buf 18) 255
    change (safe (rot extra 243 (key r slots)) s z r xs &&
      remaining slots z extra xs n (Nat.shiftRight buf 26) (Nat.xor bad (Nat.shiftLeft 1 r))) = true at h
    obtain ⟨yes,more⟩ := Bool.and_eq_true _ _ |>.mp h
    by_cases eq : r = u
    · rw [eq] at yes
      exact ⟨s,yes⟩
    · apply ih more
      have hn := Bool.eq_false_iff.mpr (mt at_one.mp eq)
      change (bad ^^^ (Nat.shiftLeft 1 r)).testBit u = true
      rw [Nat.testBit_xor,hn]
      simpa using mark

theorem finish_or {xs : Data} {ps : List Nat} {u z code : Nat}
    (ok : xs.Lawful) (ord : xs.Sorted) (cl : Cluster ps 125000 3)
    (strong : ∀ t ∈ ps, Usable 32 u t xs)
    (run : test z code xs = true) :
    finish z (u%177147) xs = true ∨ finish2 z (u%177147) ((u/177147)%243) xs = true := by
  have width : Diameter ps := fun p hp t ht =>
    Nat.le_trans (cl.width p hp t ht) (Nat.add_le_add_left (by decide) t)
  have usable := fun t ht => weaken (strong t ht)
  have initial : At (scan xs).d (u%177147) := ((scan_tracks u ok).progress ord cl.distinct width usable).d cl.many
  unfold test at run
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at run
  rcases run with died|⟨ok2,endgame⟩
  · rw [died] at initial
    exact (at_zero initial).elim
  have later := ((scan2_tracks ok initial ok2).progress ord cl.distinct width usable).d cl.many
  rcases endgame with dead|remainingOK
  · rw [dead] at later
    exact (at_zero later).elim
  obtain ⟨s,h⟩ := remaining_accepts remainingOK initial
  have shifted := at_rot (show (u/177147)%243 < 243 from Nat.mod_lt _ (by decide)) later
  generalize rot _ 243 _ = piece at h shifted
  unfold safe at h
  cases eq : Nat.beq piece 0 with
  | true =>
    rw [Nat.beq_eq.mp eq] at shifted
    exact (at_zero shifted).elim
  | false =>
    rw [eq] at h
    cases one : Nat.beq piece (Nat.shiftLeft 1 s) with
    | false => rw [one] at h; exact .inl h
    | true =>
      rw [one] at h
      rw [Nat.beq_eq.mp one] at shifted
      rw [← at_one.mp shifted]
      exact .inr h

def Keeps (f : Gate) (a d n r u : Nat) : Prop :=
  ∀ q w m, Valid w m → good 32 (q+w*u) = true →
    f q w m = true ∧ good n ((q+w*a)/d+w*r) = true

theorem narrow_hit {f : Gate} {a d n r t u : Nat} (k : Keeps f a d n r u)
    {xs : Data} (ok : xs.Lawful) (h : Usable 32 u t xs) (ys : Rows) :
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
    {xs : Data} (ok : xs.Lawful) (h : Usable 32 u t xs) :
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


theorem pass11 (u : Nat) : Keeps (f11 (u%177147)) (u%177147) 177147 21 (u/177147) u := by
  intro q w m ok h
  exact ⟨(Wide.keeps11 u q w m ok (good_drop (by decide) h)).1,split_digits (k:=11) (n:=21) h⟩

theorem pass16 (u : Nat) : Keeps (f16 (u%177147) (u/177147%243))
    (u%177147+(u/177147%243)*177147) 43046721 16 (u/43046721) u := by
  intro q w m ok h
  refine ⟨(Wide.keeps16 u q w m ok (good_drop (by decide) h)).1,?_⟩
  rw [Nat.mul_comm (u/177147%243),← Nat.mod_mul]
  exact split_digits (k:=16) (n:=16) h

def Accounted (z u : Nat) (ps : List Nat) : Prop :=
  ∃ zs, leaf short shortTable z ((u%3^32)*729) zs = true ∧ ∀ t ∈ ps, t ∈ zs.positions

theorem test_sound {xs : Data} {ps : List Nat} {u z code : Nat}
    (ok : xs.Lawful) (ord : xs.Sorted) (cl : Cluster ps 125000 3)
    (usable : ∀ t ∈ ps, Usable 32 u t xs)
    (run : test z code xs = true) : Accounted z u ps := by
  rcases finish_or ok ord cl usable run with h|h
  · unfold finish at h
    simp only [half_eq] at h
    have k := pass11 u
    obtain ⟨zs,pass,inside⟩ := walk_sound cl (ordered _ _ _ ord)
      (fun t ht => ordered_hit k ok (usable t ht)) h
    refine ⟨zs,?_,inside⟩
    rwa [show u%3^32*729 = u%177147*729 + 129140163*(u/177147%3^21) by
      rw [show 3^32 = (177147:Nat)*3^21 by decide, Nat.mod_mul]
      omega]
  · unfold finish2 at h
    simp only [hs_eq] at h
    have k := pass16 u
    obtain ⟨zs,pass,inside⟩ := walk_sound cl (ordered _ _ _ ord)
      (fun t ht => ordered_hit k ok (usable t ht)) h
    refine ⟨zs,?_,inside⟩
    rwa [show u%3^32*729 =
        (u%177147+(u/177147%243)*177147)*729 + 3^22*(u/43046721%3^16) by
      rw [show 3^32 = (43046721:Nat)*3^16 by decide, Nat.mod_mul,
        Nat.mul_comm (u/177147%243),← Nat.mod_mul]
      omega]

def Handles (n z stride : Nat) (xs : Data) : Prop :=
  xs.Lawful → xs.Sorted → ∀ u ps, Cluster ps 125000 3 →
    (∀ t ∈ ps, Usable (32+n) u t xs) →
    Accounted (z+stride*(u%3^n)) (u/3^n) ps

theorem combine {n z stride : Nat} {xs : Data}
    (h₀ : Handles n z (3*stride) (split xs).zero)
    (h₁ : Handles n (z+stride) (3*stride) (split xs).one)
    (h₂ : Handles n (z+(stride+stride)) (3*stride) (split xs).two) :
    Handles (n+1) z stride xs := by
  intro ok ord u ps cl live
  have h : Handles n (z+stride*(u%3)) (3*stride) (branch (u%3) xs) := by
    obtain ⟨eq₀,eq₁,eq₂⟩ := branch_eq xs
    rcases (show u%3 = 0 ∨ u%3 = 1 ∨ u%3 = 2 by omega) with d|d|d
    · rwa [d,eq₀,Nat.mul_zero,Nat.add_zero]
    · rwa [d,eq₁,Nat.mul_one]
    · rwa [d,eq₂,Nat.mul_two]
  have acc := h (branch_ok _ ok) (List.Pairwise.sublist (sub_branch _ _) ord)
    (u/3) ps cl (fun t ht => branch_hit (live t ht))
  rw [Nat.pow_succ',Nat.mod_mul,← Nat.div_div_eq_div_mul,
    Nat.mul_add,← Nat.add_assoc, ← Nat.mul_assoc stride 3,Nat.mul_comm stride 3]
  exact acc

theorem batch_sound {n z stride : Nat} {xs : Data} {codes : List Nat}
    (h : batch n z stride xs codes = true) : Handles n z stride xs := by
  induction n generalizing z stride xs codes with
  | zero =>
    intro ok ord u ps cl live
    simp only [Nat.pow_zero,Nat.mod_one,Nat.mul_zero,Nat.add_zero,Nat.div_one]
    exact test_sound (code:=codes.headD 0) ok ord cl live h
  | succ n ih =>
    change (batch n z (3*stride) (split xs).zero codes &&
      batch n (z+stride) (3*stride) (split xs).one (codes.drop (3^n)) &&
      batch n (z+(stride+stride)) (3*stride) (split xs).two (codes.drop (3^n+3^n))) = true at h
    simp only [Bool.and_eq_true] at h
    exact combine (ih h.1.1) (ih h.1.2) (ih h.2)

end
end LocalBounds.Wide.Mid
