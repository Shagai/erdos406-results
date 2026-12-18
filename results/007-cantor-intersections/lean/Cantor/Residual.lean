import Cantor.Leading

/-! Exact prediction of a later difference using a record of exceptional
coefficients. The record bit separates ±2 from the three balanced digits. -/
noncomputable section
namespace TritCantor.Delay

def residual (f g h : Form) (k : ℕ) (s : ℤ) : Z3 :=
  3^(2*k)*(g.slope-f.slope) - s*(h.slope-f.slope)

structure Sys where
  f : Form
  g : Form
  h : Form
  k : ℕ
  s : ℤ
  m : ℕ

def Sys.R (D : Sys) : Z3 := residual D.f D.g D.h D.k D.s
def Sys.P (D : Sys) (x : Z3) (i : ℕ) := digit D.g D.f x (i+D.k)
def Sys.Q (D : Sys) (x : Z3) (i : ℕ) := digit D.h D.f x (i+3*D.k)
def Sys.L (D : Sys) (x : Z3) (i : ℕ) := digit D.h D.f x (i+D.k)
def Sys.r (D : Sys) (x : Z3) (i : ℕ) := D.P x i - D.s * D.Q x i
def Sys.partialSum (D : Sys) (x y : Z3) (i : ℕ) :=
  3^(2*D.k)*pref D.g D.f x y (i+D.k) - D.s*pref D.h D.f x y (i+3*D.k)

structure Valid (D : Sys) (X : Set Z3) : Prop where
  f : Works D.f X
  g : Works D.g X
  h : Works D.h X
  k : 0 < D.k
  gf : Gap D.g D.f D.k
  hf : Gap D.h D.f (3*D.k)
  sign : D.s = 1 ∨ D.s = -1
  m : 0 < D.m
  order : ‖D.R‖ = rad (D.m+3*D.k)
  tie : D.m = 2*D.k →
    ‖D.R + 3^(2*D.k)*(D.h.slope-D.f.slope)‖ < rad (D.m+3*D.k)

variable {D : Sys} {X : Set Z3} {x y : Z3} {p i : ℕ}

theorem sum_step (D : Sys) (x y : Z3) (i : ℕ) :
    D.partialSum x y (i+1) = D.partialSum x y i +
      3^(i+3*D.k)*((D.r x i - D.r y i : ℤ):Z3) := by
  unfold Sys.partialSum Sys.r Sys.P Sys.Q
  rw [show i+1+D.k=i+D.k+1 by omega,show i+1+3*D.k=i+3*D.k+1 by omega,
    pref_succ,pref_succ,show 3^(i+3*D.k)=(3:Z3)^(2*D.k)*3^(i+D.k) by rw [← pow_add]; congr 1;omega]
  simp only [Int.cast_sub,Int.cast_mul]
  ring

theorem sum_error (D : Sys) (x y : Z3) (i : ℕ) :
    ‖(x-y)*D.R-D.partialSum x y i‖ ≤ rad (i+3*D.k) := by
  have h₁ := pref_error D.g D.f x y (i+D.k)
  have h₂ := pref_error D.h D.f x y (i+3*D.k)
  have hl : ‖(3:Z3)^(2*D.k)*((x-y)*(D.g.slope-D.f.slope)-
      pref D.g D.f x y (i+D.k))‖ ≤ rad (i+3*D.k) := by
    rw [PadicInt.norm_mul,three_norm]
    apply le_trans (mul_le_mul_of_nonneg_left h₁ (rad_pos _).le)
    rw [← rad_add,show 2*D.k+(i+D.k)=i+3*D.k by omega]
  have hr : ‖(D.s:Z3)*((x-y)*(D.h.slope-D.f.slope)-
      pref D.h D.f x y (i+3*D.k))‖ ≤ rad (i+3*D.k) := by
    rw [PadicInt.norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans h₂
  unfold Sys.R residual Sys.partialSum
  convert sub_small hl hr using 2
  ring

theorem sum_lead (e : D.partialSum x y i = 0) :
    Lead ((x-y)*D.R) (i+3*D.k) (D.r x i-D.r y i) := by
  have h := sum_error D x y (i+1)
  rw [sum_step,e,zero_add] at h
  exact h.trans_lt (rad_decreasing (by omega))

def large (r : ℤ) : Prop := r < -1 ∨ 1 < r

theorem Valid.r_range (v : Valid D X) (hx : x ∈ X) (i : ℕ) :
    -2 ≤ D.r x i ∧ D.r x i ≤ 2 := by
  have := v.f x hx (i+D.k)
  have := v.g x hx (i+D.k)
  have := v.f x hx (i+3*D.k)
  have := v.h x hx (i+3*D.k)
  unfold Sys.r Sys.P Sys.Q digit
  rcases v.sign with hs|hs <;> rw [hs] <;> omega

theorem Valid.r_start (v : Valid D X) (hx : x ∈ X) (hy : y ∈ X) (hp : dist x y ≤ rad p) :
    D.partialSum x y p = 0 := by
  rw [Sys.partialSum,pref_zero v.g v.f hx hy v.gf hp,pref_zero v.h v.f hx hy v.hf hp]
  ring

theorem Valid.advance (v : Valid D X) (hx : x ∈ X) (hy : y ∈ X) (hp : dist x y ≤ rad p)
    (he : D.partialSum x y i = 0) (hi : i < p+D.m)
    (hr : large (D.r x i) ↔ large (D.r y i)) :
    D.partialSum x y (i+1) = 0 ∧ D.r x i = D.r y i := by
  have ho : ‖(x-y)*D.R‖ < rad (i+3*D.k) := by
    rw [PadicInt.norm_mul,← dist_eq_norm,v.order]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hp (rad_pos _).le)
    rw [← rad_add]
    exact rad_decreasing (by omega)
  have := (sum_lead he).zero_iff.mp ho
  have := v.r_range hx i
  have := v.r_range hy i
  unfold large at hr
  have hh : D.r x i = D.r y i := by omega
  exact ⟨by simp [sum_step,he,hh],hh⟩

theorem Valid.through (v : Valid D X) (hx : x ∈ X) (hy : y ∈ X) (hp : dist x y = rad p)
    (recEq : ∀ j, p ≤ j → j < p+D.m → (large (D.r x j) ↔ large (D.r y j))) :
    D.partialSum x y (p+D.m) = 0 := by
  suffices h : ∀ u ≤ D.m, D.partialSum x y (p+u) = 0 from h _ le_rfl
  intro u hu
  induction u with
  | zero => exact v.r_start hx hy hp.le
  | succ u ih =>
    exact (v.advance (i:=p+u) hx hy hp.le (ih (by omega)) (by omega)
      (recEq (p+u) (by omega) (by omega))).1

theorem Valid.predict (v : Valid D X) (hx : x ∈ X) (hy : y ∈ X) (hp : dist x y = rad p)
    (recEq : ∀ j, p ≤ j → j < p+D.m → (large (D.r x j) ↔ large (D.r y j))) :
    D.r x (p+D.m) ≠ D.r y (p+D.m) := by
  have hs := (sum_lead (v.through hx hy hp recEq)).zero_iff
  rw [PadicInt.norm_mul,← dist_eq_norm,hp,v.order,← rad_add,← Nat.add_assoc] at hs
  intro he
  rw [he,sub_self] at hs
  exact lt_irrefl _ (hs.mpr rfl)

theorem Valid.congruent (v : Valid D X) (hx : x ∈ X) (hy : y ∈ X) (hp : dist x y = rad p) :
    (D.r x p-D.r y p)%3 = 0 := by
  apply (sum_lead (v.r_start hx hy hp.le)).zero_iff.mp
  rw [PadicInt.norm_mul,← dist_eq_norm,hp,v.order,← rad_add]
  exact rad_decreasing (by have := v.m; omega)

theorem Valid.tied (v : Valid D X) (hx : x ∈ X) (hy : y ∈ X) (hp : dist x y = rad p)
    (recEq : ∀ j, p ≤ j → j < p+D.m → (large (D.r x j) ↔ large (D.r y j)))
    (hm : D.m = 2*D.k) :
    (D.r x (p+D.m)-D.r y (p+D.m)+(D.Q x p-D.Q y p))%3 = 0 := by
  have he := sum_lead (v.through hx hy hp recEq)
  have h := (digit_lead v.h v.f hx hy v.hf hp.le).shift (2*D.k)
  rw [show p+3*D.k+2*D.k=p+D.m+3*D.k by omega] at h
  apply (he.add h).zero_iff.mp
  rw [show (x-y)*D.R+3^(2*D.k)*((x-y)*(D.h.slope-D.f.slope)) =
    (x-y)*(D.R+3^(2*D.k)*(D.h.slope-D.f.slope)) by ring]
  rw [PadicInt.norm_mul,← dist_eq_norm,hp,Nat.add_assoc,rad_add]
  exact mul_lt_mul_of_pos_left (v.tie hm) (rad_pos _)

theorem Valid.lock (v : Valid D X) (hx : x ∈ X) (hy : y ∈ X) (hp : dist x y < rad p)
    (recEq : ∀ j, p ≤ j → j ≤ p+D.m → (large (D.r x j) ↔ large (D.r y j))) :
    D.r x (p+D.m) = D.r y (p+D.m) := by
  have h (u : ℕ) (hu : u ≤ D.m) : D.partialSum x y (p+1+u) = 0 := by
    induction u with
    | zero => exact v.r_start hx hy (next_lt.mp hp)
    | succ u ih =>
      exact (v.advance (i:=p+1+u) hx hy (next_lt.mp hp) (ih (by omega)) (by omega)
        (recEq (p+1+u) (by omega) (by omega))).1
  have := v.m
  have he := h (D.m-1) (by omega)
  rw [show p+1+(D.m-1)=p+D.m by omega] at he
  exact (v.advance hx hy (next_lt.mp hp) he (by omega) (recEq _ (by omega) le_rfl)).2

end TritCantor.Delay
