import Cantor.Mask

/-! Relating actual ternary digits to the local certificate. -/
noncomputable section
namespace TritCantor.Delay

def nz (a : ℤ) := decide (a ≠ 0)

@[simp] theorem nz_t {a : ℤ} : nz a = true ↔ a ≠ 0 := by simp [nz]
@[simp] theorem nz_f {a : ℤ} : nz a = false ↔ a = 0 := by simp [nz]

def Sys.mask (D : Sys) (x : Z3) (i : ℕ) : Bits :=
  (nz (digit D.g D.f x i) || nz (digit D.h D.f x i),
   nz (D.L x i), nz (digit D.h D.f x (i+2*D.k)))

def Sys.ok (D : Sys) (x : Z3) (i : ℕ) :=
  (D.r x i = 0 ∨ D.r x i = D.L x i) ∧
    ((D.mask x i).1 = false ∨ D.Q x i = 0)

open scoped Classical in
noncomputable def Sys.row (D : Sys) (x : Z3) (i : ℕ) : Bits :=
  (nz (D.P x i),nz (D.Q x i),decide (D.ok x i))

variable {D : Sys} {x y : Z3} {i : ℕ} {X : Set Z3}

@[simp] theorem row_ok : (D.row x i).2.2 = true ↔ D.ok x i := by simp [Sys.row]

theorem step_mask (D : Sys) (x : Z3) (i : ℕ) :
    move (D.mask x i) (D.row x i) = D.mask x (i+D.k) := by
  unfold Sys.mask Sys.row move Sys.L Sys.P Sys.Q
  dsimp only
  rw [show i+D.k+D.k=i+2*D.k by omega,show i+D.k+2*D.k=i+3*D.k by omega,Bool.or_comm]

theorem Valid.same (v : Valid D X) (hx : x ∈ X) (hy : y ∈ X) (h : dist x y ≤ rad i) :
    D.mask x i = D.mask y i ∧ D.L x i = D.L y i := by
  have := v.k
  have ha := below_zero v.g v.f hx hy v.gf h (show i < i+D.k by omega)
  have hb := below_zero v.h v.f hx hy v.hf h (show i < i+3*D.k by omega)
  have hc := below_zero v.h v.f hx hy v.hf h (show i+D.k < i+3*D.k by omega)
  have hd := below_zero v.h v.f hx hy v.hf h (show i+2*D.k < i+3*D.k by omega)
  simp only [Sys.mask,Sys.L,ha,hb,hc,hd,and_self]

theorem Valid.open_at (v : Valid D X) (hx : x ∈ X) (hy : y ∈ X) (h : dist x y = rad i) :
    (D.mask x i).1 = false := by
  have := v.k
  have ha := forced_equal v.g v.f v.k v.gf hx hy h
  have hb := forced_equal v.h v.f (by omega) v.hf hx hy h
  simp [Sys.mask,digit,ha,hb]

theorem Valid.ranges (v : Valid D X) (hx : x ∈ X) (i : ℕ) :
    -1 ≤ D.P x i ∧ D.P x i ≤ 1 ∧ -1 ≤ D.Q x i ∧ D.Q x i ≤ 1 ∧
    -1 ≤ D.L x i ∧ D.L x i ≤ 1 ∧
    (D.L x i = 0 ∨ D.P x i = 0 ∨ D.P x i = D.L x i) := by
  have := v.f x hx (i+D.k)
  have := v.g x hx (i+D.k)
  have := v.h x hx (i+D.k)
  have := v.f x hx (i+3*D.k)
  have := v.h x hx (i+3*D.k)
  unfold Sys.P Sys.Q Sys.L digit
  omega

theorem Valid.one (v : Valid D X) (hx : x ∈ X) (i : ℕ) :
    oneRow (D.mask x i) (D.row x i) := by
  change ((D.row x i).2.2 = true ∨ nz (D.Q x i) = true ∨
    nz (D.P x i) = true ∧ nz (D.L x i) = false) ∧
    ((D.row x i).2.2 = true → ((D.mask x i).1 = false ∨ nz (D.Q x i) = false) ∧
      (nz (D.L x i) = true ∨ nz (D.P x i) = nz (D.Q x i)))
  simp only [nz_t,nz_f,row_ok,Sys.ok]
  have := v.ranges hx i
  constructor
  · by_cases hq : D.Q x i = 0
    · simp only [Sys.r,hq,mul_zero,sub_zero,or_true,and_true,ne_eq,not_true_eq_false,false_or]
      omega
    exact Or.inr (Or.inl hq)
  rintro ⟨hr,hm⟩
  refine ⟨hm,or_iff_not_imp_left.mpr ?_⟩
  intro h
  have hl : D.L x i = 0 := by omega
  rw [hl,or_self,Sys.r] at hr
  unfold nz
  apply decide_eq_decide.mpr
  rcases v.sign with h|h <;> rw [h] at hr <;> omega

theorem Valid.both (v : Valid D X) (hx : x ∈ X) (hy : y ∈ X) (h : dist x y = rad i)
    (hQ : nz (D.Q x i) ≠ nz (D.Q y i))
    (he : nz (D.L x i) = true ∨ nz (D.P x i) = nz (D.Q x i) ∧
      nz (D.P y i) = nz (D.Q y i)) :
    D.ok x i ∧ D.ok y i := by
  have e := (v.same hx hy h.le).2
  have ax := v.ranges hx i
  have ay := v.ranges hy i
  have hp : D.P x i ≠ D.P y i := digit_ne v.g v.f hx hy v.gf h
  have hr := v.congruent hx hy h
  have hm := v.open_at hx hy h
  have hn := v.open_at hy hx ((dist_comm _ _).trans h)
  have heq : D.Q x i = 0 ∨ D.Q y i = 0 := by
    by_contra! heq
    exact hQ ((nz_t.mpr heq.1).trans (nz_t.mpr heq.2).symm)
  have hP : D.L x i ≠ 0 ∨ (D.P x i = 0 ∧ D.Q x i = 0) ∨
      (D.P y i = 0 ∧ D.Q y i = 0) := by
    rcases he with e|⟨ex,ey⟩
    · exact Or.inl (nz_t.mp e)
    rcases heq with e|e
    · exact Or.inr (Or.inl ⟨nz_f.mp (ex.trans (nz_f.mpr e)),e⟩)
    · exact Or.inr (Or.inr ⟨nz_f.mp (ey.trans (nz_f.mpr e)),e⟩)
  have same : D.r x i = D.r y i := by
    unfold Sys.r at hr ⊢
    rcases v.sign with hs|hs <;> rw [hs] at hr ⊢ <;> omega
  have key : D.r x i = 0 ∨ D.r x i = D.L x i := by
    unfold Sys.r at same ⊢
    rcases v.sign with hs|hs <;> rw [hs] at same ⊢ <;> omega
  refine ⟨⟨key,Or.inl hm⟩,?_,Or.inl hn⟩
  rwa [← same,← e]

theorem Valid.two (v : Valid D X) (hx : x ∈ X) (hy : y ∈ X) (h : dist x y = rad i) :
    twoRows (D.mask x i) (D.row x i) (D.row y i) := by
  have he := (v.same hx hy h.le).1
  refine ⟨v.one hx _,he.symm ▸ v.one hy _,v.open_at hx hy h,?_,?_,?_⟩
  · have hp : D.P x i ≠ D.P y i := digit_ne v.g v.f hx hy v.gf h
    change nz (D.P x i) = true ∨ nz (D.P y i) = true
    simp only [nz_t]
    omega
  · have hq : D.Q x i ≠ D.Q y i := digit_ne v.h v.f hx hy v.hf h
    change nz (D.Q x i) = true ∨ nz (D.Q y i) = true
    simp only [nz_t]
    omega
  intro hQ hs
  rw [row_ok,row_ok]
  exact v.both hx hy h hQ hs

end TritCantor.Delay
