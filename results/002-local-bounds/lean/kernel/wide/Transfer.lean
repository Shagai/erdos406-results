import Wide.Events

/-!
Correctness of the two sparse passes. A proposed list of surviving indices
is accepted only if its bit vector is exactly the intersection with the
first pass. Slots for the next five trits may collide. Any collision only
adds possibilities, which the last search has to handle.
-/
namespace LocalBounds.Wide
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem low11 {q w r : Nat} (h : good 26 (q+w*r) = true) :
    good 11 (q+w*r) = true := good_drop (by decide) h

theorem split_digits {n r q w k : Nat} (h : good (k+n) (q+w*r) = true) :
    good n ((q+w*(r%3^k))/3^k + w*(r/3^k)) = true := by
  have eq : q+w*r = q+w*(r%3^k)+3^k*(w*(r/3^k)) := by
    calc
      _ = q+w*(r%3^k+3^k*(r/3^k)) := by rw [Nat.mod_add_div]
      _ = _ := by grind
  rw [eq,good_affine,Bool.and_eq_true] at h
  exact h.2

theorem five {q w r : Nat} (h : good 26 (q+w*r) = true) :
    good 5 ((q+(r%177147)*w)/177147+w*(r/177147)) = true := by
  rw [Nat.mul_comm (r%177147)]
  exact good_drop (by decide) (split_digits (n:=15) (k:=11) h)

theorem scan_tracks {xs : Data} (r : Nat) (ok : xs.Lawful) :
    Tracks 26 r (r%177147) xs (scan xs) := by
  induction xs with
  | nil => exact .nil
  | cons p q w m xs ih =>
    exact .visit (ih ok.2) fun h => mask_sound ok.1 (low11 h)

theorem decode_covers {q w slots u : Nat} {m : Masks}
    (ok : Valid w m) (h : good 26 (q+w*u) = true) (n buf : Nat)
    (a : At (decode q w slots m n buf).indices (u%177147)) :
    At (decode q w slots m n buf).out (key (u%177147) slots + (u/177147)%243) := by
  induction n generalizing buf with
  | zero => exact (at_zero a).elim
  | succ n ih =>
    let r := Nat.land buf 262143
    let t := decode q w slots m n (Nat.shiftRight buf 18)
    change At (Nat.lor (Nat.shiftLeft 1 r) t.indices) _ at a
    apply at_or.mpr
    rcases at_or.mp a with head|tail
    · left
      change At (part r q w m slots) _
      rw [at_one.mp head]
      exact part_sound slots ok (five h)
    · exact .inr (ih _ tail)

theorem add_track {slots bad u p q w size : Nat} {m : Masks} {ys : Data}
    {t : Done} {bits : Parts} (ok : Valid w m)
    (prior : t.valid = true → Tracks 26 u (key (u%177147) slots+(u/177147)%243) ys t.state)
    (marked : At bad (u%177147))
    (covered : good 26 (q+w*u) = true → At bits.indices (u%177147) →
      At bits.out (key (u%177147) slots+(u/177147)%243))
    (pass : (accept p size bits t (Nat.land bad (mask q m))).valid = true) :
    Tracks 26 u (key (u%177147) slots+(u/177147)%243) (.cons p q w m ys)
      (accept p size bits t (Nat.land bad (mask q m))).state := by
  obtain ⟨prev,eq⟩ := (Bool.and_eq_true _ _).mp pass
  refine .visit (prior prev) fun live => covered live ?_
  rw [← Nat.beq_eq.mp eq]
  exact at_and.mpr ⟨marked,mask_sound ok (low11 live)⟩

theorem scan2_tracks {slots bad code u : Nat} {xs : Data} (ok : xs.Lawful)
    (marked : At bad (u%177147)) (pass : (scan2 slots bad code xs).valid = true) :
    Tracks 26 u (key (u%177147) slots+(u/177147)%243) xs (scan2 slots bad code xs).state := by
  induction xs with
  | nil => exact .nil
  | cons p q w m xs ih =>
    let t := scan2 slots bad code xs
    let want := Nat.land bad (mask q m)
    change (next p q w m slots bad t).valid = true at pass
    change Tracks _ _ _ _ (next p q w m slots bad t).state
    simp only [next] at pass ⊢
    generalize eq : Nat.beq (Nat.land bad (mask q m)) 0 = b at pass ⊢
    cases b with
    | true =>
      refine .skipRow (ih ok.2 pass) fun h => ?_
      have eq' := Nat.beq_eq.mp eq
      have g : At (Nat.land bad (mask q m)) (u%177147) :=
        at_and.mpr ⟨marked,mask_sound ok.1 (low11 h)⟩
      rw [eq'] at g
      exact at_zero g
    | false =>
      change (read p q w m slots want t).valid = true at pass
      change Tracks _ _ _ _ (read p q w m slots want t).state
      simp only [read] at pass ⊢
      generalize Nat.ble (Nat.land t.rest 262143) 177146 = b at pass ⊢
      cases b with
      | false =>
        exact add_track (t:=t) (bad:=bad) (bits:=decode q w slots m
          (Nat.sub (Nat.land t.rest 262143) 177147) (Nat.shiftRight t.rest 18))
          (size:=18+18*(Nat.land t.rest 262143-177147)) ok.1 (ih ok.2) marked
          (fun h a => decode_covers ok.1 h _ _ a) pass
      | true =>
        let r := Nat.land t.rest 262143
        apply add_track (t:=t) (bad:=bad) (bits:=⟨Nat.shiftLeft 1 r,part r q w m slots⟩)
          (size:=18) ok.1 (ih ok.2) marked _ pass
        intro h a
        change At (part r q w m slots) _
        rw [at_one.mp a]
        exact part_sound slots ok.1 (five h)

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
    (ok : xs.Lawful) (ord : xs.Sorted) (cl : Cluster ps span 4)
    (first : ¬AllSecond ps) (usable : ∀ t ∈ ps, Usable 26 u t xs)
    (run : test z code xs = true) :
    finish z (u%177147) xs = true ∨ finish2 z (u%177147) ((u/177147)%243) xs = true := by
  have initial := ((scan_tracks u ok).progress ord cl.distinct cl.width usable).e cl.many first
  unfold test at run
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at run
  rcases run with died|⟨ok2,endgame⟩
  · rw [died] at initial
    exact (at_zero initial).elim
  have later := ((scan2_tracks ok initial ok2).progress ord cl.distinct cl.width usable).e cl.many first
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

end LocalBounds.Wide
