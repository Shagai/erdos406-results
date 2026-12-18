import Cantor.ShiftSaving

/-! Leading coefficients of differences of two clean rows. All prefixes
and all digit positions are in the original coordinate. -/
noncomputable section
namespace TritCantor.Delay

variable {x y z : Z3} {i j k : ℕ} {a b : ℤ}

theorem sub_small {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x-y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact (PadicInt.nonarchimedean _ _).trans (max_le hx (by rwa [norm_neg]))

theorem sub_lt {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x-y‖ < r := by
  rw [sub_eq_add_neg]
  exact (PadicInt.nonarchimedean _ _).trans_lt (max_lt hx (by rwa [norm_neg]))

theorem approx (x : Z3) (i : ℕ) : ‖x-(pre x i : Z3)‖ ≤ rad i := by
  rw [← dist_eq_norm,← pre_eq]
  unfold pre
  rw [map_natCast,ZMod.natCast_zmod_val]

def Lead (x : Z3) (i : ℕ) (a : ℤ) := ‖x-3^i*(a:Z3)‖ < rad i

theorem Lead.add (hx : Lead x i a) (hy : Lead y i b) : Lead (x+y) i (a+b) := by
  unfold Lead at *
  rw [Int.cast_add,mul_add,add_sub_add_comm]
  exact (PadicInt.nonarchimedean _ _).trans_lt (max_lt hx hy)

theorem Lead.sub (hx : Lead x i a) (hy : Lead y i b) : Lead (x-y) i (a-b) := by
  unfold Lead at *
  rw [Int.cast_sub,mul_sub,sub_sub_sub_comm]
  exact sub_lt hx hy

theorem Lead.shift (hx : Lead x i a) (j : ℕ) : Lead (3^j*x) (i+j) a := by
  unfold Lead at *
  rw [Nat.add_comm,pow_add,mul_assoc,← mul_sub,PadicInt.norm_mul,three_norm,rad_add]
  exact mul_lt_mul_of_pos_left hx (rad_pos _)

theorem Lead.zero_iff (h : Lead x i a) : ‖x‖ < rad i ↔ a % 3 = 0 := by
  have eq : ‖(a:Z3)‖ < 1 ↔ a % 3 = 0 := by
    have e := @next_lt (x:=(a:Z3)) (y:=0) (i:=0)
    rw [dist_zero_right,rad_zero] at e
    have he := PadicInt.norm_int_le_pow_iff_dvd (p:=3) (k:=a) (n:=1)
    norm_num [rad, zpow_neg] at e he
    exact e.trans (he.trans (Int.dvd_iff_emod_eq_zero _ _))
  unfold Lead at h
  rw [← eq]
  have aux : ‖(3:Z3)^i*a‖ < rad i ↔ ‖(a:Z3)‖ < 1 := by
    rw [PadicInt.norm_mul,three_norm]
    exact (mul_lt_iff_lt_one_right (rad_pos i))
  rw [← aux]
  constructor
  · intro hx
    simpa using sub_lt hx h
  intro hx
  have hz := sub_lt hx (show ‖3^i*(a:Z3)-x‖ < rad i by rwa [norm_sub_rev])
  simpa using hz

def digit (g f : Form) (x : Z3) (i : ℕ) : ℤ :=
  (trit (g x) i:ℤ) - trit (f x) i

def pref (g f : Form) (x y : Z3) (i : ℕ) : Z3 :=
  (pre (g x) i : Z3) - pre (f x) i - (pre (g y) i - (pre (f y) i:Z3))

variable {g f : Form} {X : Set Z3}

theorem pref_succ (g f : Form) (x y : Z3) (i : ℕ) :
    pref g f x y (i+1) = pref g f x y i +
      3^i*((digit g f x i - digit g f y i : ℤ):Z3) := by
  unfold pref digit
  simp only [pre_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.cast_sub,
    Int.cast_natCast]
  ring

theorem pref_error (g f : Form) (x y : Z3) (i : ℕ) :
    ‖(x-y)*(g.slope-f.slope)-pref g f x y i‖ ≤ rad i := by
  have h := sub_small (sub_small (approx (g x) i) (approx (f x) i))
    (sub_small (approx (g y) i) (approx (f y) i))
  unfold pref
  unfold Form.atPoint at h ⊢
  convert h using 2
  ring

theorem pref_zero (hg : Works g X) (hf : Works f X) (hx : x ∈ X) (hy : y ∈ X)
    (hgf : Gap g f k) (h : dist x y ≤ rad i) : pref g f x y (i+k) = 0 := by
  have e : dist (g x + f y) (g y + f x) ≤ rad (i+k) := by
    rw [cross_dist hgf,rad_add]
    exact mul_le_mul_of_nonneg_right h (rad_pos _).le
  have he := pre_eq.mpr e
  rw [pre_sum (hg x hx) (hf y hy),pre_sum (hg y hy) (hf x hx)] at he
  have hh := congrArg (Nat.cast (R:=Z3)) he
  rw [Nat.cast_add,Nat.cast_add] at hh
  rw [pref,sub_eq_zero,sub_eq_sub_iff_add_eq_add]
  exact hh

theorem digit_lead (hg : Works g X) (hf : Works f X) (hx : x ∈ X) (hy : y ∈ X)
    (hgf : Gap g f k) (h : dist x y ≤ rad i) :
    Lead ((x-y)*(g.slope-f.slope)) (i+k) (digit g f x (i+k)-digit g f y (i+k)) := by
  have he := pref_error g f x y (i+k+1)
  rw [pref_succ,pref_zero hg hf hx hy hgf h,zero_add] at he
  exact he.trans_lt (rad_decreasing (by omega))

theorem digit_same (hg : Works g X) (hf : Works f X) (hx : x ∈ X) (hy : y ∈ X)
    (hgf : Gap g f k) (h : dist x y < rad i) :
    digit g f x (i+k) = digit g f y (i+k) := by
  have hh := (digit_lead hg hf hx hy hgf h.le).zero_iff.mp (by
    rw [PadicInt.norm_mul,← dist_eq_norm,← dist_eq_norm,hgf,rad_add]
    exact mul_lt_mul_of_pos_right h (rad_pos _))
  have := hg x hx (i+k)
  have := hg y hy (i+k)
  have := hf x hx (i+k)
  have := hf y hy (i+k)
  unfold digit at *
  omega

theorem below_zero (hg : Works g X) (hf : Works f X) (hx : x ∈ X) (hy : y ∈ X)
    (hgf : Gap g f k) (h : dist x y ≤ rad i) (hj : j < i+k) :
    digit g f x j = digit g f y j := by
  have e : dist (g x + f y) (g y + f x) < rad j := by
    rw [cross_dist hgf]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (rad_pos _).le) ?_
    rw [← rad_add]
    exact rad_decreasing hj
  have he := trit_eq e
  rw [digit_sum (hg x hx) (hf y hy),digit_sum (hg y hy) (hf x hx)] at he
  unfold digit
  omega

theorem digit_ne (hg : Works g X) (hf : Works f X) (hx : x ∈ X) (hy : y ∈ X)
    (hgf : Gap g f k) (h : dist x y = rad i) :
    digit g f x (i+k) ≠ digit g f y (i+k) := by
  have := change hg hf hgf hx hy h
  unfold digit
  omega

end TritCantor.Delay
