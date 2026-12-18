import Erdos406Lab.Pressure.Tree
import Mathlib.Data.Finset.Sort

/-! Sorted forbidden differences and their exact translated counts. -/

namespace Erdos406Lab.Pressure

open Finset

noncomputable def offsets (s : ℕ → ℤ) (j : ℕ) : Finset ℤ := (range j).image s

theorem mem_offsets {s : ℕ → ℤ} {j : ℕ} {t : ℤ} :
    t ∈ offsets s j ↔ ∃ l < j, s l = t := by simp [offsets]

/-- The first k+1 entries are strictly increasing and lie between −L and U. -/
structure Sorted (s : ℕ → ℤ) (k L U : ℕ) : Prop where
  increasing : ∀ i j, i < j → j ≤ k → s i < s j
  bounded : ∀ j, j ≤ k → -(L : ℤ) ≤ s j ∧ s j ≤ U

theorem sort_offsets {S : Finset ℤ} {k L U : ℕ} (hc : S.card = k+1)
    (hs : ∀ t ∈ S, -(L : ℤ) ≤ t ∧ t ≤ U) :
    ∃ s : ℕ → ℤ, Sorted s k L U ∧ offsets s (k+1) = S := by
  let e := S.orderIsoOfFin hc
  let s (i : ℕ) := if hi : i < k+1 then (e ⟨i, hi⟩).val else 0
  have he (i : ℕ) (hi : i < k+1) : s i = (e ⟨i, hi⟩).val := dif_pos hi
  have hm (i : ℕ) (hi : i < k+1) : s i ∈ S := by
    rw [he i hi]
    exact (e _).property
  refine ⟨s, ⟨?_, fun j hj => hs _ (hm j (by omega))⟩, ?_⟩
  · intro i j hij hj
    rw [he i (by omega), he j (by omega)]
    exact e.strictMono (show (⟨i, by omega⟩ : Fin (k+1)) < ⟨j, by omega⟩ from hij)
  · ext t
    rw [mem_offsets]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hm i hi
    · intro ht
      obtain ⟨i, hi⟩ := e.surjective ⟨t, ht⟩
      exact ⟨i.val, i.isLt, (he i.val i.isLt).trans (congrArg Subtype.val hi)⟩

/-- All second-side positions blocked by the first-side word A, even outside it. -/
noncomputable def blocked (A S : Finset ℤ) : Finset ℤ := (A ×ˢ S).image (fun q => q.1 - q.2)

theorem mem_blocked {A S : Finset ℤ} {t : ℤ} :
    t ∈ blocked A S ↔ ∃ a ∈ A, ∃ b ∈ S, a - b = t := by
  simp only [blocked, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, ht⟩
    exact ⟨a, ha, b, hb, ht⟩
  · rintro ⟨a, ha, b, hb, ht⟩
    exact ⟨a, b, ⟨ha, hb⟩, ht⟩

theorem next_free (A : Finset ℤ) (s : ℕ → ℤ) (i : ℤ) (j : ℕ) :
    i - s j ∉ blocked A (offsets s (j+1)) ↔
      i ∉ A ∧ i - s j ∉ blocked A (offsets s j) := by
  have he : offsets s (j+1) = insert (s j) (offsets s j) := by
    rw [offsets, range_add_one, image_insert, offsets]
  rw [he, mem_blocked, mem_blocked]
  constructor
  · intro h
    refine ⟨fun ha => h ⟨i, ha, _, mem_insert_self _ _, rfl⟩, ?_⟩
    rintro ⟨a, ha, b, hb, hab⟩
    exact h ⟨a, ha, b, mem_insert_of_mem hb, hab⟩
  · rintro ⟨hi, h⟩ ⟨a, ha, b, hb, hab⟩
    rcases mem_insert.mp hb with rfl | hb
    · exact hi ((show a = i by omega) ▸ ha)
    · exact h ⟨a, ha, b, hb, hab⟩

namespace Sorted
variable {s : ℕ → ℤ} {k L U n : ℕ}

theorem past (h : Sorted s k L U) (A : Finset ℤ) (i a : ℤ) (hia : i ≤ a)
    (j : ℕ) (hj : j ≤ k) :
    i - s j ∉ blocked (insert a A) (offsets s j) ↔
      i - s j ∉ blocked A (offsets s j) := by
  apply not_congr
  rw [mem_blocked, mem_blocked]
  constructor
  · rintro ⟨b, hb, t, ht, hbt⟩
    rcases mem_insert.mp hb with rfl | hb
    · obtain ⟨l, hl, rfl⟩ := mem_offsets.mp ht
      have := h.increasing l j hl hj
      omega
    · exact ⟨b, hb, t, ht, hbt⟩
  · rintro ⟨b, hb, t, ht, hbt⟩
    exact ⟨b, mem_insert_of_mem hb, t, ht, hbt⟩

/-- Translate a finite forbidden set completely into a prescribed window. -/
theorem count_absent (B : Finset ℤ) (v : ℤ) (N : ℕ) (z : ℝ)
    (ht : ∀ b ∈ B, b + v ∈ sites N) :
    (∏ i ∈ sites N, if i - v ∉ B then z else 1) = z ^ (N - B.card) := by
  let C := B.image (fun b => b + v)
  have hc : C ⊆ sites N := by
    intro i hi
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
    exact ht b hb
  have he : {i ∈ sites N | i - v ∉ B} = sites N \ C := by
    ext i
    have hm : i ∈ C ↔ i - v ∈ B := by
      constructor
      · intro hi
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
        simpa using hb
      · intro hi
        exact mem_image.mpr ⟨i-v, hi, sub_add_cancel i v⟩
    rw [mem_filter, mem_sdiff, hm]
  have hd := card_sdiff_add_card (sites N) C
  have hec : C.card = B.card := card_image_of_injective _ (fun _ _ he => add_right_cancel he)
  rw [hec, union_eq_left.mpr hc, card_sites] at hd
  rw [← prod_filter, he, prod_const, show (sites N \ C).card = N - B.card by omega]

theorem prod_free (h : Sorted s k L U) {A : Finset ℤ} (ha : A ⊆ sites n)
    (z : ℝ) (j r : ℕ) (hj : j ≤ k) (hr : r ≤ j+1) :
    (∏ i ∈ sites (n + (L+U)), if i - s j ∉ blocked A (offsets s r) then z else 1) =
      z ^ (n + (L+U) - (blocked A (offsets s r)).card) := by
  apply count_absent
  intro b hb
  obtain ⟨a, hat, t, ht, rfl⟩ := mem_blocked.mp hb
  obtain ⟨l, hl, rfl⟩ := mem_offsets.mp ht
  have ht := mem_sites.mp (ha hat)
  have hjb := h.bounded j hj
  have hlb := h.bounded l (by omega)
  have hle : s l ≤ s j := by
    rcases lt_or_eq_of_le (show l ≤ j by omega) with hlt | rfl
    · exact (h.increasing _ _ hlt hj).le
    · exact le_rfl
  rw [mem_sites]
  omega

end Sorted

theorem available_le {S A : Finset ℤ} {L U n : ℕ}
    (hs : ∀ t ∈ S, -(L : ℤ) ≤ t ∧ t ≤ U) (ha : A ⊆ sites n) :
    (sites n \ blocked A S).card ≤ n + (L+U) - (blocked A S).card := by
  have hh : ((sites n ∪ blocked A S).image (fun i : ℤ => i + U)) ⊆ sites (n + (L+U)) := by
    intro i hi
    obtain ⟨a, ha', rfl⟩ := mem_image.mp hi
    rw [mem_sites]
    rcases mem_union.mp ha' with h1 | h2
    · have := mem_sites.mp h1
      omega
    · obtain ⟨b, hb, t, ht, rfl⟩ := mem_blocked.mp h2
      have hh := mem_sites.mp (ha hb)
      have hl := hs t ht
      omega
  have hd := card_le_card hh
  rw [card_sites, card_image_of_injective _ (fun _ _ he => add_right_cancel he),
    ← card_sdiff_add_card] at hd
  omega

end Erdos406Lab.Pressure
