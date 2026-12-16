import LocalBounds.Tail

/-!
The interval is half-open in ordinary exponents. The half-offset bound B
is inclusive. All finite counts have an explicit list interpretation.
-/
namespace LocalBounds

def hits (u a W L : Nat) : List Nat :=
  (List.range' a W).filter fun n => good L (u*2^n)

def count (u a W L : Nat) : Nat := (hits u a W L).length

theorem mem_hits {u a W L n : Nat} :
    n ∈ hits u a W L ↔ (a ≤ n ∧ n < a+W) ∧ good L (u*2^n) = true := by
  rw [hits, List.mem_filter, List.mem_range'_1]

theorem mem_hits_digits {u a W L n : Nat} :
    n ∈ hits u a W L ↔ (a ≤ n ∧ n < a+W) ∧ ∀ i < L, (u*2^n) / 3^i % 3 ≤ 1 := by
  rw [mem_hits, good_iff]

theorem hit_distinct (u a W L : Nat) : (hits u a W L).Nodup :=
  List.Nodup.sublist List.filter_sublist (List.nodup_range' 1)

theorem count_antitone {u a W l L : Nat} (le : l ≤ L) :
    count u a W L ≤ count u a W l := by
  apply subset_size (hit_distinct ..)
  intro n hn
  obtain ⟨pos,h⟩ := mem_hits.mp hn
  exact mem_hits.mpr ⟨pos, good_drop le h⟩

theorem two_mod (n : Nat) : 2^n % 3 = if n%2 = 0 then 1 else 2 := by
  have h : 2^n = 4^(n/2)*2^(n%2) := by
    rw [show 4 = (2:Nat)^2 from rfl, ← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  rw [h, Nat.mul_mod, pow4_unit]
  rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with e|e <;> rw [e] <;> decide

theorem last_one {u n L : Nat} (unit : u%3 ≠ 0) (pos : 0 < L)
    (h : good L (u*2^n) = true) : u*2^n % 3 = 1 := by
  have z := (good_iff ..).mp h 0 pos
  simp only [Nat.pow_zero, Nat.div_one] at z
  rw [Nat.mul_mod, two_mod] at z ⊢
  by_cases par : n%2 = 0 <;> simp only [par, if_false, if_true] at z ⊢ <;> omega

/-- A passing exponent has an even gap to the first one. -/
theorem gap {u p n L : Nat} (unit : u%3 ≠ 0) (pos : 0 < L)
    (hp : good L (u*2^p) = true) (hn : good L (u*2^n) = true) (le : p ≤ n) :
    n = p + 2*((n-p)/2) := by
  have power : u*2^n = u*2^p*2^(n-p) := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le le]
  have h := last_one unit pos hn
  rw [power, Nat.mul_mod, last_one unit pos hp, two_mod] at h
  split at h
  · omega
  · contradiction

theorem from_offsets {b cap L u a W : Nat} (upper : OffsetBound b L cap)
    (pos : 0 < L) (unit : u%3 ≠ 0) (width : W ≤ 2*b+2) :
    count u a W L ≤ cap := by
  let ns := hits u a W L
  change ns.length ≤ cap
  by_cases empty : ns = []
  · rw [empty]; simp
  let p := ns.min empty
  have first : p ∈ ns := List.min_mem empty
  obtain ⟨⟨lo,_⟩, hp⟩ := mem_hits.mp first
  let f := fun n : Nat => (n-p)/2
  have form : ∀ n ∈ ns, n = p+2*f n := fun n hn =>
    gap unit pos hp (mem_hits.mp hn).2 (List.min_le_of_mem hn)
  rw [← List.length_map (f:=f)]
  apply upper (u*2^p) _ (last_one unit pos hp)
  · exact List.mem_map.mpr ⟨p,first,by simp [f]⟩
  · exact nodup_map (hit_distinct ..) fun x hx y hy eq =>
      (form x hx).trans (by rw [eq, ← form y hy])
  · intro t ht
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ht
    obtain ⟨⟨_,hi⟩,pass⟩ := mem_hits.mp hn
    refine ⟨by have := form n hn; omega, ?_⟩
    rw [Nat.mul_assoc, show 4 = (2:Nat)^2 from rfl, ← Nat.pow_mul, ← Nat.pow_add, ← form n hn]
    exact pass

/-- The full expansion of the ordinary natural number, independently of L. -/
def CleanPower (n : Nat) : Prop := ∀ i : Nat, 2^n / 3^i % 3 ≤ 1

open Classical in
noncomputable def fullHits (a W : Nat) : List Nat :=
  (List.range' a W).filter fun n => decide (CleanPower n)

noncomputable def fullCount (a W : Nat) := (fullHits a W).length

open Classical in
theorem mem_full {a W n : Nat} :
    n ∈ fullHits a W ↔ (a ≤ n ∧ n < a+W) ∧ CleanPower n := by
  rw [fullHits, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]

theorem full_le (a W L : Nat) : fullCount a W ≤ count 1 a W L := by
  apply subset_size (List.Nodup.sublist List.filter_sublist (List.nodup_range' 1))
  intro n hn
  obtain ⟨pos,h⟩ := mem_full.mp hn
  apply mem_hits_digits.mpr
  exact ⟨pos, fun i _ => by rw [Nat.one_mul]; exact h i⟩

theorem all_digits_of_good {n L : Nat} (finite : good L (2^n) = true)
    (small : 2^n < 3^L) : CleanPower n := by
  intro i
  by_cases hi : i < L
  · exact (good_iff ..).mp finite i hi
  · have e := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi))
    rw [Nat.div_eq_of_lt e]
    decide

theorem original_three : CleanPower 0 ∧ CleanPower 2 ∧ CleanPower 8 := by
  exact ⟨all_digits_of_good (L:=1) (by decide) (by decide),
         all_digits_of_good (L:=2) (by decide) (by decide),
         all_digits_of_good (L:=6) (by decide) (by decide)⟩

theorem three_full {W : Nat} (width : 8 < W) : 3 ≤ fullCount 0 W := by
  change [0,2,8].length ≤ (fullHits 0 W).length
  apply subset_size (by decide)
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  apply mem_full.mpr
  rcases hn with rfl|rfl|rfl
  · exact ⟨by omega, original_three.1⟩
  · exact ⟨by omega, original_three.2.1⟩
  · exact ⟨by omega, original_three.2.2⟩

end LocalBounds
