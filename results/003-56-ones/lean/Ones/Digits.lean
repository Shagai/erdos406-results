import Ones.Middle

/-! Ordinary ternary digits and finite sums. Only Lean's built-in Init is
used. Widths can be any upper bounds, so harmless leading zeros are explicit. -/
namespace Ones
set_option autoImplicit false
noncomputable section

theorem total_zero (f : Nat → Nat) : total f 0 = 0 := rfl
theorem total_succ (f : Nat → Nat) (n : Nat) :
    total f (n + 1) = f n + total f n := rfl

theorem total_congr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_succ, total_succ, h n (by omega), ih (fun i hi => h i (by omega))]

theorem total_le {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [total_succ, total_succ]
    exact Nat.add_le_add (h n (by omega)) (ih (fun i hi => h i (by omega)))

theorem total_split (f : Nat → Nat) (u v : Nat) :
    total f (u+v) = total f u + total (fun i => f (u+i)) v := by
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [← Nat.add_assoc u v 1, total_succ, ih, total_succ (fun i => f (u+i))]
    exact Nat.add_left_comm _ _ _

theorem total_add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_succ, ih, total_succ, total_succ]
    omega

theorem total_mul (x : Nat) (f : Nat → Nat) (n : Nat) :
    total (fun i => x * f i) n = x * total f n := by
  induction n with
  | zero => rw [total_zero, total_zero, Nat.mul_zero]
  | succ n ih => rw [total_succ, ih, total_succ, Nat.mul_add]

theorem total_mul_right (x : Nat) (f : Nat → Nat) (n : Nat) :
    total (fun i => f i * x) n = total f n * x := by
  induction n with
  | zero => rw [total_zero, total_zero, Nat.zero_mul]
  | succ n ih => rw [total_succ, ih, total_succ, Nat.add_mul]

theorem total_comm (f : Nat → Nat → Nat) (n m : Nat) :
    total (fun j => total (f j) n) m = total (fun i => total (fun j => f j i) m) n := by
  induction m with
  | zero =>
    change 0 = total (fun _ => 0) n
    induction n with
    | zero => rfl
    | succ n ih => rw [total_succ, ← ih, Nat.zero_add]
  | succ m ih =>
    rw [total_succ, ih, ← total_add]
    rfl

def digit (x i : Nat) : Nat := x / 3^i % 3
def s3 (x N : Nat) : Nat := total (digit x) N
def word (x N : Nat) : List Nat := (List.range N).map (digit x)
def Clean (x h : Nat) : Prop := ∀ i, i < h → digit x i ≠ 2

theorem low_digit (x i N : Nat) (hi : i < N) :
    digit (x % 3^N) i = digit x i := by
  unfold digit
  rw [← Nat.mod_mul_right_div_self, ← Nat.pow_succ, Nat.mod_mod_of_dvd x
    (Nat.pow_dvd_pow 3 hi), Nat.pow_succ, Nat.mod_mul_right_div_self]

theorem digit_shift (x u i : Nat) :
    digit (x / 3^u) i = digit x (u+i) := by
  unfold digit
  rw [Nat.div_div_eq_div_mul, Nat.pow_add]

theorem digit_zero {x n : Nat} (hx : x < 3^n) : digit x n = 0 := by
  rw [digit, Nat.div_eq_of_lt hx, Nat.zero_mod]

theorem s3_cons (x n : Nat) : s3 x (n+1) = digit x n + s3 x n := rfl

theorem s3_extend {x n k : Nat} (hx : x < 3^n) (h : n ≤ k) : s3 x k = s3 x n := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction v with
  | zero => rfl
  | succ v ih =>
    rw [← Nat.add_assoc n v 1, s3_cons, digit_zero (Nat.lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))), Nat.zero_add, ih]

theorem s3_width {x n k : Nat} (h : x < 3^n) (g : x < 3^k) :
    s3 x n = s3 x k := by
  rcases Nat.le_total n k with l|l
  · exact (s3_extend h l).symm
  · exact s3_extend g l

theorem s3_split (x u n : Nat) :
    s3 x (u+n) = s3 (x % 3^u) u + s3 (x / 3^u) n := by
  unfold s3
  rw [total_split]
  congr 1
  · exact total_congr fun i hi => (low_digit x i u hi).symm
  · exact total_congr fun i _ => (digit_shift x u i).symm

theorem s3_remove (x u n : Nat) :
    s3 (x % 3^u) n + s3 (x - x % 3^u) n = s3 x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hx := Nat.mod_add_div x (3^u)
    have ht : x - x % 3^u = 3^u * (x / 3^u) := by omega
    have split : digit (x % 3^u) n + digit (x - x % 3^u) n = digit x n := by
      rw [ht]
      by_cases h : n < u
      · rw [low_digit x n u h, ← low_digit (3^u * (x / 3^u)) n u h,
          Nat.mul_mod_right, digit_zero (Nat.pow_pos (by decide)), Nat.add_zero]
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
        have h0 : x % 3^u < 3^(u+j) := Nat.lt_of_lt_of_le
          (Nat.mod_lt x (Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide)
            (Nat.le_add_right _ _))
        rw [digit_zero h0, Nat.zero_add, ← digit_shift, Nat.mul_div_cancel_left _
          (Nat.pow_pos (by decide)), digit_shift]
    rw [s3_cons,s3_cons,s3_cons]
    omega

theorem s3_parity (x N : Nat) : (s3 x N + x / 3^N) % 2 = x % 2 := by
  induction N with
  | zero => simp [s3, total_zero]
  | succ n ih =>
    rw [s3_cons, digit, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have := Nat.mod_add_div (x / 3^n) 3
    omega

theorem clean_count {x N : Nat} (h : Clean x N) :
    (word x N).count 1 = s3 x N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    have ih' := ih (fun i hi => h i (by omega))
    unfold word at *
    rw [List.range_succ, List.map_append, List.count_append, ih', s3_cons]
    have bd : digit x n < 3 := Nat.mod_lt _ (by decide)
    have ne := h n (by omega)
    rcases show digit x n = 0 ∨ digit x n = 1 by omega with hz|hz
    · simp [hz]
    · simp [hz, Nat.add_comm]

end
end Ones
