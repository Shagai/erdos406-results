import LocalBounds.Certificates.Pages

/-!
The three exact censuses. A page is indexed by its distance from depth 57.
For each page, the units listed are distinct, with membership equivalent to
the existence of a group of the required size. Every listed offset set is exact.
-/
namespace LocalBounds.Certificates

theorem small_census (h : Encloses 25000 4 57 shortTable) :
    ExactSeries 25000 4 57 smallPages :=
  small_chain.sound (narrow (Nat.le_refl _) short57_valid h)

theorem short_census (h : ShortOK) : ExactSeries 125000 4 57 shortPages :=
  short_chain.sound (extract (check_sound (c:=short) (by decide) h))

theorem long_census (h : LongOK) : ExactSeries 4782969 5 57 longPages :=
  long_chain.sound (extract (check_sound (c:=long) (by decide) h))

theorem ExactPage.offsets {b m d : Nat} {xs : List Entry} (ok : ExactPage b m d xs)
    {e : Entry} (he : e ∈ xs) (t : Nat) :
    t ∈ e.offsets ↔ t ≤ b ∧ good d (e.x*4^t) = true := by
  obtain ⟨len,hz,nd,_,live⟩ := ok.genuine e he
  refine ⟨live t,fun h => ?_⟩
  apply Classical.byContradiction
  intro miss
  have hx : e.x % 3 = 1 := ((ok.iff_viable e.x).mp (List.mem_map_of_mem he)).2.1
  have g : Group b m d e.x (t::e.offsets) := by
    refine ⟨List.mem_cons_of_mem _ hz,List.nodup_cons.mpr ⟨miss,nd⟩,by simp [len],?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact h
    · exact live u hu
  obtain ⟨f,hf,_,inc⟩ := ok.complete e.x hx (t::e.offsets) g
  have too := subset_size g.2.1 inc
  rw [List.length_cons,len,(ok.genuine f hf).1] at too
  omega

/-- The count column for a given width is the size of a duplicate-free
enumeration of precisely the viable starts. -/
theorem ExactSeries.at_depth {b m : Nat} {pages : List (List Entry)}
    (series : ExactSeries b m 57 pages) {i n : Nat} (h : (pages.map List.length)[i]? = some n) :
    ∃ units : List Nat, units.Nodup ∧ units.length = n ∧
      ∀ x, x ∈ units ↔ Viable b m (57+i) x := by
  rw [List.getElem?_map] at h
  cases eq : pages[i]? with
  | none => simp [eq] at h
  | some xs =>
    have ok := series i xs eq
    simp [eq] at h
    exact ⟨xs.map Entry.x,ok.distinct,by simpa using h,ok.iff_viable⟩

end LocalBounds.Certificates
