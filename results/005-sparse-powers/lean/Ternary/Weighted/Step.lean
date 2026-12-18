import Ternary.Weighted.Moment
import Ternary.Weighted.Reset

/-!
A stage is the entire family of fine resolutions, one for each future
trial. Its first entry is the starting resolution. Transitions here are
deterministic, even when different endpoints witness different trials.
-/

namespace Ternary.Weighted

def Valid (b : ℝ) (s : ℕ → ℝ) : Prop :=
  256*b ≤ s 0 ∧ ∀ i, s 0 ≤ s i ∧ s i ≤ inflation i * s 0

noncomputable def after (b : ℝ) (s : ℕ → ℝ) (j i : ℕ) : ℝ :=
  radius b (s 0) (s j) j (strips (tier j) i)

theorem valid_init (b : ℝ) (hb : 0 < b) : Valid b (fun _ => 256*b) := by
  refine ⟨le_rfl, fun i => ⟨le_rfl, ?_⟩⟩
  exact le_mul_of_one_le_left (by positivity) (inflation_bounds i).1

theorem valid_after {b : ℝ} {s : ℕ → ℝ} (hb : 0 < b) (hs : Valid b s) (j : ℕ) :
    Valid b (after b s j) := by
  have hs' : 0 < s 0 := lt_of_lt_of_le (by positivity) hs.1
  have ha : 256 * b ≤ s j := hs.1.trans (hs.2 j).1
  have ha' : 0 < s j := by linarith
  have hp : 0 ≤ height b (s 0) j + s j := by unfold height width; positivity
  have e (i) : after b s j i =
      (2 * (strips (tier j) i:ℝ) - 1) * (height b (s 0) j + s j) + (2*s j + b) := by
    unfold after radius
    ring
  constructor
  · rw [e]
    have hm : (2:ℝ) ≤ strips (tier j) 0 := by exact_mod_cast (strips_bounds (tier j) 0).1
    linarith [mul_nonneg (show 0 ≤ 2 * (strips (tier j) 0:ℝ) - 1 by linarith) hp]
  · intro i
    rw [e,e]
    constructor
    · have hm : (strips (tier j) 0:ℝ) ≤ strips (tier j) i :=
        Nat.cast_le.mpr (strips_bounds (tier j) i).2.1
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hp) le_rfl
    · have hk := le_mul_of_one_le_left (show 0 ≤ 2*s j + b by positivity) (inflation_bounds i).1
      linarith [mul_le_mul_of_nonneg_right (strips_ratio (tier j) i) hp]

/-- A local estimate for the covering number at the two lists.
For the given fine scale, at least one endpoint satisfies every comparison. -/
def Success (b s a : ℝ) (j : ℕ) (N : ℝ → ℕ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ limit (tier j) →
    factor (tier j) m * N (radius b s a j m) ≤ (N a:ℝ)

def PairGrowth (E : Finset ℕ) (b : ℝ) (N : ℕ → ℝ → ℕ) : Prop :=
  ∀ s : ℝ, 256 * b ≤ s → ∀ j : ℕ, ∀ a : ℝ, s ≤ a →
    a ≤ (5/2:ℝ)^j * s → a ≤ 85 * s →
    ∀ x ∈ E, ∀ y ∈ E, x < y → width s j ≤ ((y-x:ℕ):ℝ) →
    ((y-x:ℕ):ℝ) < width s (j+1) →
    Success b s a j (N x) ∨ Success b s a j (N y)

theorem success_credit {b : ℝ} {s : ℕ → ℝ} {j : ℕ} {N : ℝ → ℕ}
    (h : Success b (s 0) (s j) j N) (i : ℕ) :
    gain (group j) * (discount i * N (after b s j i)) ≤ discount j * N (s j) := by
  obtain ⟨lo,mid,hi⟩ := strips_bounds (tier j) i
  have hh := h _ (lo.trans mid) hi
  have hd : 0 ≤ discount j := le_trans (by norm_num) (discount_bounds j).1
  rw [credit_gain, mul_comm _ (discount j), mul_assoc, ← mul_assoc (full (tier j))]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (factor_le _ _) (Nat.cast_nonneg _)).trans hh) hd

/-- At the initial resolution the weight may reflect an individual
upper bound on each point's covering number. -/
theorem local_weight (E : Finset ℕ) (b : ℕ) (N : ℕ → ℝ → ℕ)
    (hb : 0 < b)
    (hn : ∀ x ∈ E, ∀ a : ℝ, 256 * b ≤ a → 0 < N x a)
    (hm : ∀ x ∈ E, ∀ s a : ℝ, 256 * b ≤ s → s ≤ a → N x a ≤ N x s)
    (hp : PairGrowth E b N) (w : ℕ → ℝ) (hw : ∀ x ∈ E, 0 ≤ w x)
    (hi : ∀ x ∈ E, w x * (N x (256 * b) : ℝ)^10 ≤ 1) :
    (∑ x ∈ E, w x ≤ 41000 * (b:ℝ)) ∧
    ((∀ x ∈ E, ∀ y ∈ E, x < y → 410*b ≤ y-x) → ∑ x ∈ E, w x ≤ 100) := by
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  let S := {s : ℕ → ℝ // Valid b s}
  let s₀ : S := ⟨fun _ => 256 * b, valid_init b hb'⟩
  let scale : S → ℝ := fun s => 8/5 * s.val 0
  let step : S → ℕ → S := fun s j => ⟨after b s.val j, valid_after hb' s.property j⟩
  let profiles (x : ℕ) (s : S) (i : ℕ) := N x (s.val i)
  have hbase (s : S) : 0 < s.val 0 := lt_of_lt_of_le (by positivity) s.property.1
  have hpos (s : S) : 0 < scale s := mul_pos (by norm_num) (hbase s)
  have hround : ⌈scale s₀⌉₊ ≤ 410 * b := by
    rw [Nat.ceil_le]
    dsimp [scale,s₀]
    push_cast
    linarith
  have hc : PairCredit E scale (5/2) step group profiles discount := by
    intro s j x hx y hy xy lo up
    obtain ⟨ha,hbnd⟩ := s.property.2 j
    have hle := (hbase s).le
    have hu := hbnd.trans (mul_le_mul_of_nonneg_right (inflation_bounds j).2.2 hle)
    have hv := hbnd.trans (mul_le_mul_of_nonneg_right (inflation_bounds j).2.1 hle)
    exact (hp _ s.property.1 j _ ha hu hv x hx y hy xy lo up).imp
      (success_credit (s := s.val)) (success_credit (s := s.val))
  obtain ⟨h,hsep⟩ := tenth_weight E scale (5/2) step cost group profiles discount
    hpos (by norm_num) cost_pos trial_budget
    (fun s j => reset_le hb' s.property.1 (s.property.2 j).1 (s.property.2 j).2)
    (fun x hx s i => hn x hx _ (s.property.1.trans (s.property.2 i).1))
    (fun x hx s i => hm x hx _ _ s.property.1 (s.property.2 i).1)
    discount_bounds ⟨5, by norm_num [discount,short]⟩ hc s₀ w hw hi
  constructor
  · have h' := Nat.cast_le (α := ℝ) |>.mpr hround
    push_cast at h'
    linarith
  · exact fun he => hsep fun x hx y hy xy =>
      Nat.ceil_le.mp (hround.trans (he x hx y hy xy))

end Ternary.Weighted
