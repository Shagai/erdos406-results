import SpacingTable

/-! Separation on a whole orbit. The last theorem concerns two finite
    prefixes. It does not exhibit two simultaneous hits on that orbit. -/
noncomputable section
open Finset TritCantor TritCantor.Orbit TritCantor.Blocks
open scoped Classical
namespace VIIInterval

theorem separation (x : ℤ_[3]) (hx : x ≠ 0) (e f : ℕ) (lt : e < f)
    (he : Clean (2^e*x) ∧ Clean (2^(e+2)*x) ∧ Clean (2^(e+8)*x))
    (hf : Clean (2^f*x) ∧ Clean (2^(f+2)*x) ∧ Clean (2^(f+8)*x)) :
    158750992638 ≤ f-e :=
  Spacing.gap (by decide) Spacing.expected Spacing.certified hx lt
    ((visit x e).mpr he) ((visit x f).mpr hf)

theorem interval (x : ℤ_[3]) (hx : x ≠ 0) (B : ℕ) :
    ((Ico B (B+158750992638)).filter (fun e =>
        Clean (2^e*x) ∧ Clean (2^(e+2)*x) ∧ Clean (2^(e+8)*x))).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro e he f hf
  obtain ⟨p,a⟩ := mem_filter.mp he
  obtain ⟨q,b⟩ := mem_filter.mp hf
  rw [mem_Ico] at p q
  rcases lt_trichotomy e f with h|h|h
  · have := separation x hx e f h a b
    omega
  · exact h
  · have := separation x hx f e h b a
    omega

theorem natural (m : ℕ) (hm : 0 < m) (B : ℕ) :
    ((Ico B (B+158750992638)).filter (fun e =>
        Nat.digits 3 (m*2^e) ⊆ [0,1] ∧ Nat.digits 3 (m*2^(e+2)) ⊆ [0,1] ∧
        Nat.digits 3 (m*2^(e+8)) ⊆ [0,1])).card ≤ 1 := by
  have hn : (m:ℤ_[3]) ≠ 0 := by exact_mod_cast hm.ne'
  simpa only [← digit_bridge,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm] using
    interval m hn B

theorem ordinary (B : ℕ) :
    ((Ico B (B+158750992638)).filter (fun e =>
        Nat.digits 3 (2^e) ⊆ [0,1] ∧ Nat.digits 3 (2^(e+2)) ⊆ [0,1] ∧
        Nat.digits 3 (2^(e+8)) ⊆ [0,1])).card ≤ 1 := by
  simpa only [one_mul] using natural 1 (by decide) B

theorem achieved :
    ((Ico 0 158750992638).filter (fun e : ℕ =>
        Nat.digits 3 (2^e) ⊆ [0,1] ∧ Nat.digits 3 (2^(e+2)) ⊆ [0,1] ∧
        Nat.digits 3 (2^(e+8)) ⊆ [0,1])).card = 1 := by
  apply le_antisymm (ordinary 0)
  apply card_pos.mpr
  refine ⟨0,mem_filter.mpr ⟨mem_Ico.mpr (by decide),?_⟩⟩
  have hx : (1:Z3) ∈ X := by simpa using (Blocks.one 0).mpr contains_zero
  have h := (visit 1 0).mp (by simpa [atTime] using hx)
  simpa only [← digit_bridge,Nat.cast_pow,Nat.cast_ofNat,atTime,mul_one] using h

/-- The two residue classes each have a continuation in X. The continuations
    need not be related to one another by the indicated power of two. -/
theorem boundary :
    1283427419586707952 - 1283427260835715314 = (158750992638:ℕ) ∧
    pre ((2:ℤ_[3])^1283427260835715314) 39 ∈ boxes (X ∩ cylinder 6 1) 39 ∧
    pre ((2:ℤ_[3])^1283427419586707952) 39 ∈ boxes (X ∩ cylinder 6 1) 39 := by
  have convert (a : ℕ) (h : a < 3^38) (w : Spacing.test 38 a) :
      pre ((2:ℤ_[3])^(2*a)) 39 ∈ boxes (X ∩ cylinder 6 1) 39 := by
    rw [pow_mul,show (2:Z3)^2=4 by norm_num]
    exact Spacing.test_sound h w
  have h := convert 641713630417857657 (by decide) (by decide)
  have k := convert 641713709793353976 (by decide) (by decide)
  rw [show 2*641713630417857657 = (1283427260835715314:ℕ) by decide] at h
  rw [show 2*641713709793353976 = (1283427419586707952:ℕ) by decide] at k
  exact ⟨by decide,h,k⟩

end VIIInterval
