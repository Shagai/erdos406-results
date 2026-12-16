import Counting.TransferRows

namespace Erdos406.Counting.Transfer
open Finset Erdos406.TransferLimit
noncomputable section

/-- Folded argument determined by the residue at a given depth. -/
def state (j u : ℕ) := fold ((↑(u % 3^j):ℝ)/3^j)

theorem state_mem (j u : ℕ) : 0 ≤ state j u ∧ state j u ≤ 1/2 := by
  apply fold_mem (by positivity)
  apply (div_le_one (by positivity : (0:ℝ) < 3^j)).2
  exact_mod_cast (Nat.mod_lt u (by positivity : 0 < 3^j)).le

def pairMass (j u : ℕ) := R j u * w (state j u)

private theorem lift_term (j u : ℕ) (p : ℕ) (hp : p = u % 3^j) :
    ∃ i : Fin 3, u % 3^(j+1) = p+i.val*3^j ∧
      pairMass (j+1) u = R j p * (cost (child (state j p) (foldPerm ((p:ℝ)/3^j) i)) *
        w (child (state j p) (foldPerm ((p:ℝ)/3^j) i))) := by
  let q := 3^j
  let a := u % 3^(j+1)
  have hq : 0 < q := by dsimp [q]; positivity
  have halt : a < 3*q := by simpa only [a,q,pow_succ'] using Nat.mod_lt u (by positivity : 0 < 3^(j+1))
  let i : Fin 3 := ⟨a/q, (Nat.div_lt_iff_lt_mul hq).mpr halt⟩
  have hrem : a%q = p := by
    dsimp [a,q]
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ _)), hp]
  have he : a = p+i.val*q := by
    rw [← hrem, mul_comm]
    exact (Nat.mod_add_div a q).symm
  refine ⟨i, he, ?_⟩
  have hpl : p < q := hp ▸ Nat.mod_lt _ hq
  have hx : 0 ≤ (p:ℝ)/3^j := by positivity
  have hx' : (p:ℝ)/3^j ≤ 1 := by
    apply (div_le_one (by positivity : (0:ℝ) < 3^j)).2
    exact_mod_cast hpl.le
  have harg : (a:ℝ)/3^(j+1) = rawChild ((p:ℝ)/3^j) i := by
    rw [he]
    dsimp [rawChild,q]
    push_cast
    rw [pow_succ]
    field_simp
  have hR : R (j+1) u = R j p * |Real.cos (Real.pi*((a:ℝ)/3^(j+1)))| := by
    rw [← R_mod (j+1) u, R_succ]
    change R j a * _ = _
    rw [show R j a = R j p by rw [he]; exact R_add_period _ _ _]
  unfold pairMass state
  change R (j+1) u * w (fold ((a:ℝ)/3^(j+1))) = _
  rw [hR, Nat.mod_eq_of_lt hpl, harg, abs_cos_eq_cost_fold (rawChild_mem hx hx' i).1
    (rawChild_mem hx hx' i).2, fold_child hx hx' i, mul_assoc]

/-- Two distinct lifts of one residue obey the same binary contraction even when their
folded arguments happen to coincide. -/
theorem pair_lift_step {j u v : ℕ} (hs : u % 3^j = v % 3^j)
    (hd : u % 3^(j+1) ≠ v % 3^(j+1)) :
    (pairMass (j+1) u + pairMass (j+1) v)/2 ≤ L * pairMass j u := by
  let p := u%3^j
  obtain ⟨i,hei,hmi⟩ := lift_term j u p rfl
  obtain ⟨k,hek,hmk⟩ := lift_term j v p hs
  have hik : i ≠ k := fun h => hd (hei.trans (h ▸ hek.symm))
  let e := foldPerm ((p:ℝ)/3^j)
  have hb := mul_le_mul_of_nonneg_left (pair_contraction (state_mem j p).1
    (state_mem j p).2 (e i) (e k) (e.injective.ne hik)) (R_nonneg j p)
  have hstate : state j p = state j u := by simp [state,p]
  rw [hmi,hmk]
  unfold pairMass
  rw [← R_mod j u, ← hstate]
  dsimp only [e] at hb
  change _ ≤ L * (R j p * w (state j p))
  linarith only [hb]

/-- Pairing the whole sample by a permutation lets the high factors contract while all
lower factors remain inside the conditional expectation. -/
theorem pair_sum_step {D : Type*} [Fintype D] (s : D → ℕ) (j : ℕ) (e : D ≃ D)
    (hs : ∀ d, s d % 3^j = s (e d) % 3^j)
    (hd : ∀ d, s d % 3^(j+1) ≠ s (e d) % 3^(j+1)) :
    ∑ d, pairMass (j+1) (s d) ≤ L * ∑ d, pairMass j (s d) := by
  have hp := sum_le_sum (s := (univ : Finset D)) (fun d _ => pair_lift_step (hs d) (hd d))
  simp_rw [div_eq_mul_inv, ← sum_mul, sum_add_distrib, ← mul_sum] at hp
  rw [Equiv.sum_comp e (fun d => pairMass (j+1) (s d))] at hp
  norm_num [L] at hp ⊢
  linarith only [hp]

theorem pair_sum_iterate {D : Type*} [Fintype D] (s : D → ℕ) (r b : ℕ)
    (pairing : ∀ j, r ≤ j → j < r+b → ∃ e : D ≃ D,
      (∀ d, s d % 3^j = s (e d) % 3^j) ∧ (∀ d, s d % 3^(j+1) ≠ s (e d) % 3^(j+1))) :
    ∑ d, R (r+b) (s d) ≤ ((5/4)*L^b)*∑ d, R r (s d) := by
  have hstep (j : ℕ) (hl : r ≤ j) (hu : j < r+b) :
      ∑ d, pairMass (j+1) (s d) ≤ L*∑ d, pairMass j (s d) := by
    obtain ⟨e,hs,hd⟩ := pairing j hl hu
    exact pair_sum_step s j e hs hd
  have hit : ∀ k, k ≤ b → ∑ d, pairMass (r+k) (s d) ≤ L^k*∑ d, pairMass r (s d) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hle
      rw [pow_succ', mul_assoc]
      exact (hstep (r+k) (by omega) (by omega)).trans
        (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num [L]))
  have hlo : ∑ d, R (r+b) (s d) ≤ ∑ d, pairMass (r+b) (s d) := by
    apply sum_le_sum
    intro d _
    obtain ⟨ha,hb⟩ := state_mem (r+b) (s d)
    simpa only [pairMass, mul_one] using mul_le_mul_of_nonneg_left
      (pair_weight_bounds ha hb).1 (R_nonneg (r+b) (s d))
  have hup : ∑ d, pairMass r (s d) ≤ (5/4)*∑ d, R r (s d) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro d _
    obtain ⟨ha,hb⟩ := state_mem r (s d)
    simpa only [pairMass, mul_comm] using mul_le_mul_of_nonneg_left
      (pair_weight_bounds ha hb).2 (R_nonneg r (s d))
  calc
    _ ≤ _ := hlo.trans (hit b le_rfl)
    _ ≤ L^b*((5/4)*∑ d, R r (s d)) := mul_le_mul_of_nonneg_left hup (by positivity)
    _ = _ := by ring

end
end Erdos406.Counting.Transfer
