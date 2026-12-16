import LocalBounds.Engine

/-!
Elementary facts used throughout. All congruences mean equality of natural
remainders. No powers with enormous exponents need to be expanded in a proof.
-/
namespace LocalBounds

abbrev Cong (m a b : Nat) : Prop := a % m = b % m

namespace Cong

variable {m a b c d : Nat}

theorem add (h : Cong m a b) (k : Cong m c d) : Cong m (a+c) (b+d) := by
  unfold Cong at *
  rw [Nat.add_mod, h, k, ← Nat.add_mod]

theorem mul (h : Cong m a b) (k : Cong m c d) : Cong m (a*c) (b*d) := by
  unfold Cong at *
  rw [Nat.mul_mod, h, k, ← Nat.mul_mod]

theorem pow (h : Cong m a b) (n : Nat) : Cong m (a^n) (b^n) := by
  unfold Cong at *
  rw [Nat.pow_mod, h, ← Nat.pow_mod]

theorem down {l : Nat} (h : Cong m a b) (d : l ∣ m) : Cong l a b := by
  unfold Cong at *
  rw [← Nat.mod_mod_of_dvd a d, h, Nat.mod_mod_of_dvd _ d]

end Cong

theorem mpow_eq (m a n : Nat) : mpow m a n = a^n % m := by
  rw [mpow]
  split
  · subst n; simp
  · rw [mpow_eq, ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
    split
    · rw [show 2 * (n / 2) = n by omega]
    · rw [Nat.mul_mod_mod, ← Nat.pow_succ']
      rw [show (2 * (n / 2)).succ = n by omega]
termination_by n
decreasing_by omega

theorem good_add (k n x : Nat) :
    good (k+n) x = (good k x && good n (x / 3^k)) := by
  induction k generalizing x with
  | zero => simp [good]
  | succ k ih =>
    rw [Nat.succ_add, good.eq_2, good.eq_2 x k, ih, Nat.div_div_eq_div_mul, Nat.pow_succ']
    simp only [Bool.and_assoc]

theorem good_drop {k n x : Nat} (le : k ≤ n) (hx : good n x = true) : good k x = true := by
  have h := good_add k (n-k) x
  rw [Nat.add_sub_of_le le, hx, eq_comm, Bool.and_eq_true] at h
  exact h.1

theorem good_mod (n x : Nat) : good n (x % 3^n) = good n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ', good.eq_2, good.eq_2 x n, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]

theorem good_congr {n a b : Nat} (h : Cong (3^n) a b) : good n a = good n b := by
  rw [← good_mod n a, h, good_mod]

theorem good_iff (n x : Nat) :
    good n x = true ↔ ∀ i < n, x / 3^i % 3 ≤ 1 := by
  induction n generalizing x with
  | zero => simp [good]
  | succ n ih =>
    rw [good, Bool.and_eq_true, bne_iff_ne, ih]
    constructor
    · rintro ⟨h,rest⟩ (_|i) hi
      · simp only [Nat.pow_zero, Nat.div_one]; omega
      · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        exact rest i (by omega)
    · intro h
      have h₀ := h 0 (Nat.zero_lt_succ _)
      simp only [Nat.pow_zero, Nat.div_one] at h₀
      refine ⟨by omega, fun i hi => ?_⟩
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      exact h (i+1) (by omega)

theorem pow4_unit (n : Nat) : 4^n % 3 = 1 := by
  rw [Nat.pow_mod]; simp

theorem subset_size {xs ys : List Nat} (nd : xs.Nodup)
    (incl : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    have ha := incl a (by simp)
    have hp := ih (ys := ys.erase a) ht fun z hz =>
      (List.mem_erase_of_ne (show z ≠ a from fun eq => hn (eq ▸ hz))).mpr (incl z (by simp [hz]))
    rw [List.length_erase_of_mem ha] at hp
    cases ys with
    | nil => simp at ha
    | cons => simp only [List.length_cons] at *; omega

theorem nodup_map {xs : List Nat} {f : Nat → Nat} (nd : xs.Nodup)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
      exact hn (inj x (by simp [hx]) a (by simp) eq ▸ hx)
    · exact ih ht (fun x hx y hy => inj x (by simp [hx]) y (by simp [hy]))

end LocalBounds
