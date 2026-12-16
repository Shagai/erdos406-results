import Counting.Transfer

/-! Folding the ternary tree and iterating the cosine transfer inequalities. -/
noncomputable section
namespace Erdos406.Counting.Transfer

open Erdos406.TransferLimit Finset

/-- Fractional parts are represented on the closed unit interval. The endpoints agree
after reflection. -/
def fold (x : ℝ) := min x (1-x)

theorem fold_mem {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ fold x ∧ fold x ≤ 1/2 := by
  unfold fold
  constructor
  · exact le_min hl (sub_nonneg.mpr hu)
  · by_cases h : x ≤ 1/2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)

/-- The phase of a character has the same absolute cosine after folding. -/
theorem abs_cos_eq_cost_fold {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) :
    |Real.cos (Real.pi*x)| = cost (fold x) := by
  obtain ⟨hl',hu'⟩ := fold_mem hl hu
  have hpos := cost_nonneg hl' hu'
  unfold cost fold at *
  by_cases h : x ≤ 1-x
  · simpa only [min_eq_left h] using abs_of_nonneg hpos
  · rw [min_eq_right (le_of_not_ge h), mul_sub, mul_one, Real.cos_pi_sub] at hpos ⊢
    exact abs_of_nonpos (by linarith)

def rawChild (x : ℝ) (i : Fin 3) := (x+i.val)/3

theorem rawChild_mem {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) (i : Fin 3) :
    0 ≤ rawChild x i ∧ rawChild x i ≤ 1 := by
  fin_cases i <;> norm_num [rawChild] <;> constructor <;> linarith

/-- Reflection reverses the order of the unfurled child indices. -/
def foldPerm (x : ℝ) : Equiv.Perm (Fin 3) :=
  if x ≤ 1/2 then Equiv.refl _ else Fin.revPerm

theorem fold_child {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1) (i : Fin 3) :
    fold (rawChild x i) = child (fold x) (foldPerm x i) := by
  unfold foldPerm
  split_ifs with h
  · fin_cases i <;> norm_num [fold, rawChild, child, left, middle, right, min_def]
      <;> split_ifs <;> linarith
  · fin_cases i <;> norm_num [fold, rawChild, child, left, middle, right, min_def,
      Fin.revPerm, Fin.rev]
      <;> split_ifs <;> linarith

/-- The two-child mask may depend on the entire path to the node. -/
inductive PairTree : ℕ → Type
  | leaf : PairTree 0
  | node {n : ℕ} (i j : Fin 3) (distinct : i ≠ j) (a b : PairTree n) : PairTree (n+1)

/-- Normalized tree sum of path products, with an arbitrary terminal weight. -/
def PairTree.eval (g : ℝ → ℝ) : {n : ℕ} → PairTree n → ℝ → ℝ
  | _, .leaf, x => g x
  | _, .node i j _ a b, x =>
    (cost (child x i) * a.eval g (child x i) + cost (child x j) * b.eval g (child x j)) / 2

theorem PairTree.eval_le {n : ℕ} (t : PairTree n) (g : ℝ → ℝ)
    (hg : ∀ x, 0 ≤ x → x ≤ 1/2 → g x ≤ w x) {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/2) :
    t.eval g x ≤ L^n*w x := by
  induction t generalizing x with
  | leaf => simpa [PairTree.eval] using hg x hl hu
  | @node n i j hij a b iha ihb =>
    obtain ⟨hil,hiu⟩ := child_mem hl hu i
    obtain ⟨hjl,hju⟩ := child_mem hl hu j
    have ha := mul_le_mul_of_nonneg_left (iha hil hiu) (cost_nonneg hil hiu)
    have hb := mul_le_mul_of_nonneg_left (ihb hjl hju) (cost_nonneg hjl hju)
    have hc := mul_le_mul_of_nonneg_left (pair_contraction hl hu i j hij)
      (pow_nonneg (by norm_num : 0 ≤ L) n)
    simp only [PairTree.eval, pow_succ]
    linarith only [ha,hb,hc]

theorem pair_tree_average {n : ℕ} (t : PairTree n) {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/2) :
    t.eval (fun _ => 1) x ≤ (5/4)*L^n := by
  have h := t.eval_le (fun _ => 1) (fun _ a b => (pair_weight_bounds a b).1) hl hu
  apply h.trans
  rw [mul_comm _ (w x)]
  exact mul_le_mul_of_nonneg_right (pair_weight_bounds hl hu).2 (pow_nonneg (by norm_num : 0 ≤ L) n)

/-- Average with all three children present at each node. -/
def fullTree (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => g x
  | n+1, x => (∑ i : Fin 3, cost (child x i)*fullTree g n (child x i))/3

theorem full_tree_average (n : ℕ) {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 1/2) :
    fullTree (fun _ => 1) n x ≤ (5/4)*S^n := by
  suffices h : ∀ m (y : ℝ), 0 ≤ y → y ≤ 1/2 →
      fullTree (fun _ => 1) m y ≤ ((5/4)*S^m)*E406Sharp.w y by
    simpa only [mul_one] using (h n x hl hu).trans (mul_le_mul_of_nonneg_left
      (full_weight_bounds hl hu).2 (by positivity : 0 ≤ (5/4)*S^n))
  intro m
  induction m with
  | zero =>
    intro y ha hb
    simp only [fullTree, pow_zero, mul_one]
    linarith [(full_weight_bounds ha hb).1]
  | succ m ih =>
    intro y ha hb
    let A := (5/4)*S^m
    have h (i : Fin 3) : cost (child y i)*fullTree (fun _ => 1) m (child y i) ≤
        A * (cost (child y i)*E406Sharp.w (child y i)) := by
      obtain ⟨hil,hiu⟩ := child_mem ha hb i
      simpa only [A, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left (ih _ hil hiu) (cost_nonneg hil hiu)
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun i _ => h i)
    rw [← Finset.mul_sum] at hsum
    have hc := mul_le_mul_of_nonneg_left (full_contraction ha hb) (show 0 ≤ A by
      dsimp [A,S]; positivity)
    simp only [fullTree, pow_succ]
    dsimp [A] at hc hsum
    linarith only [hc,hsum]

end Erdos406.Counting.Transfer
