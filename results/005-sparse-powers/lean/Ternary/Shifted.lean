import Ternary.Changes

/-! Uniformity in a fixed period, or a variable choice of a bounded
shift. The multiplier in the fixed case absorbs the entire period. -/
namespace Ternary.Changes

open Finset Signed

theorem multiplier_pos {p : ℕ} (hp : 0 < p) : 1 < (3:ℕ)^p :=
  one_lt_pow₀ (by decide) hp.ne'

theorem nonzero {p : ℕ} (hp : 0 < p) (n : ℕ) : 0 < count p n := by
  have hp' : 1 < (3:ℤ)^p := by exact_mod_cast multiplier_pos hp
  obtain ⟨c,e,_,he⟩ := encoded p n
  by_contra! h
  have hz : ∑ i, c i*3^(e i) = 0 := sum_eq_zero fun i _ => by have := i.isLt; omega
  exact (mul_pos (sub_pos.mpr hp') (show (0:ℤ) < 2^n by positivity)).ne' (he.symm.trans hz)

theorem represent {p W B : ℕ} {u : ℝ} (hp : 0 < p) (hW : 0 < W)
    (hb : 0 < B) (hb' : B ≤ 3^W) (hu : B*u = 3^p-1) (n : ℕ) :
    Represents u W n (count p n) := by
  obtain ⟨c,e,h,he⟩ := encoded p n
  refine ⟨nonzero hp n,B,c,e,hb,hb',fun i => (h i).trans (multiplier_pos hW),?_⟩
  rw [he,hu,zpow_natCast]
  push_cast
  rfl

theorem fixed {p : ℕ} (hp : 0 < p) (n : ℕ) :
    Represents ((3:ℝ)^p-1) 1 n (count p n) :=
  represent (B := 1) hp (by decide) (by decide) (by decide) (by simp) n

theorem fixed_pos {p : ℕ} (hp : 0 < p) : (3:ℝ)^p-1 ≠ 0 :=
  (sub_pos.mpr (show (1:ℝ) < 3^p by exact_mod_cast multiplier_pos hp)).ne'

theorem varying {p W : ℕ} (hp : 0 < p) (hw : p ≤ W) (n : ℕ) :
    Represents 1 W n (count p n) := by
  have h := multiplier_pos hp
  apply represent (B := 3^p-1) hp (hp.trans_le hw) (by omega)
    ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hw)) _ n
  rw [mul_one,Nat.cast_sub h.le]
  push_cast
  rfl

/-- Restrict the signed theorem to any set of natural indices and retain
interval anchors in the restricted set. -/
theorem restricted {u : ℝ} {W K : ℕ} (hu : u ≠ 0) (hw : 0 < W)
    (E : Set ℕ) (h : ∀ n ∈ E, (n:ℤ) ∈ few u W K) :
    E.Finite ∧ E.ncard ≤ 41000*W*K^10 ∧
      ∃ F : Finset ℕ, (↑F : Set ℕ) ⊆ E ∧ F.card ≤ 100*K^10 ∧
        ∀ y ∈ E, ∃ x ∈ F, x ≤ y ∧ y-x < 410*W := by
  let f : ℕ → ℤ := Nat.cast
  have hi : Function.Injective f := Nat.cast_injective
  have ss : f '' E ⊆ few u W K := by
    rintro _ ⟨n,hn,rfl⟩
    exact h n hn
  have hf : E.Finite :=
    ((covering hu hw K).1.subset ss).of_finite_image hi.injOn
  let X := hf.toFinset.image f
  have sub : (↑X : Set ℤ) ⊆ few u W K := by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp (show y ∈ X from hy)
    exact h n (hf.mem_toFinset.mp hn)
  obtain ⟨F,hF,hc,hcov,hx⟩ := Signed.finite_cover hu hw K X sub
  have anchor : ∀ x ∈ F, ∃ n ∈ E, f n = x := by
    intro x hmem
    obtain ⟨n,hn,rfl⟩ := mem_image.mp (hF hmem)
    exact ⟨n,hf.mem_toFinset.mp hn,rfl⟩
  refine ⟨hf,?_,F.image Int.toNat,?_,card_image_le.trans hc,?_⟩
  · rw [Set.ncard_eq_toFinset_card _ hf]
    unfold X at hx
    rwa [card_image_of_injective _ hi] at hx
  · intro x hx'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (show x ∈ F.image Int.toNat from hx')
    obtain ⟨n,hn,rfl⟩ := anchor z hz
    simpa [f] using hn
  · intro y hy
    obtain ⟨z,hz,hlo,hhi⟩ := hcov (f y) (mem_image_of_mem f (hf.mem_toFinset.mpr hy))
    obtain ⟨n,hn,rfl⟩ := anchor z hz
    refine ⟨(f n).toNat,mem_image_of_mem _ hz,?_⟩
    dsimp [f] at *
    omega

theorem finite_weight {p : ℕ} (hp : 0 < p) (X : Finset ℕ) :
    ∑ n ∈ X, 1/(count p n:ℝ)^10 ≤ 41000 := by
  let u := (3:ℝ)^p-1
  let f : ℕ → ℤ := Nat.cast
  have hi : Function.Injective f := Nat.cast_injective
  have h : (↑(X.image f) : Set ℤ) ⊆ orbit u 1 := by
    intro x hx
    obtain ⟨n,_,rfl⟩ := mem_image.mp (show x ∈ X.image f from hx)
    exact ⟨_,fixed hp n⟩
  have hsum := Signed.finite_moment (fixed_pos hp) (by decide : 0 < 1) _ h
  rw [sum_image hi.injOn,Nat.cast_one,mul_one] at hsum
  refine le_trans (sum_le_sum ?_) hsum
  intro n hn
  have hspec := least_spec (u := u) (W := 1) (n := f n) ⟨_,fixed hp n⟩
  have hpos : 0 < (least u 1 (f n) : ℝ) := Nat.cast_pos.mpr hspec.1.1
  exact one_div_le_one_div_of_le (pow_pos hpos 10)
    (pow_le_pow_left₀ hpos.le (Nat.cast_le.mpr (hspec.2 _ (fixed hp n))) _)

theorem moment {p : ℕ} (hp : 0 < p) :
    Summable (fun n : ℕ => 1/(count p n:ℝ)^10) ∧
    (∑' n : ℕ, 1/(count p n:ℝ)^10) ≤ 41000 := by
  have hs : Summable (fun n : ℕ => 1/(count p n:ℝ)^10) :=
    summable_of_sum_le (by intro n; dsimp; positivity) (finite_weight hp)
  exact ⟨hs,le_of_tendsto hs.hasSum (Filter.Eventually.of_forall (finite_weight hp))⟩

end Ternary.Changes
