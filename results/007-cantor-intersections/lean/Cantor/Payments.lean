import Cantor.Mass

/-! Two normalized sums. The first prices defects in the whole tree.
The second uses the more precise charges available with a fixed record. -/
noncomputable section
namespace TritCantor.Delay
open Finset
open scoped Classical

theorem posW (j : Bits) : (0:ℝ) < W j := by
  exact_mod_cast lt_of_lt_of_le (by decide : 0 < 1000000) (scales j).1

theorem posU (j : Bits) : (0:ℝ) < U j := by
  exact_mod_cast lt_of_lt_of_le (by decide : 0 < 10000000) (scales j).2.2.1

def pay (j a : Bits) : ℝ := fee j a * (100000:ℝ) / (W j * (151288:ℝ) * 10)
def price (j a : Bits) (d c : Bool) : ℝ :=
  stepCost j a d c * (53*100000:ℝ) / (U j * (50*151288*12:ℝ))

def Sys.first (D : Sys) (x : Z3) (i : ℕ) := pay (D.mask x i) (D.row x i)
def Sys.second (D : Sys) (S : Finset Z3) (N : ℕ) (x : Z3) (i : ℕ) :=
  price (D.mask x i) (D.row x i) (decide (D.debit S N x i)) (decide (D.credit S x i))

variable {D : Sys} {x y : Z3} {i b N : ℕ} {X : Set Z3} {S : Finset Z3}

theorem Valid.first_sum (v : Valid D X) (hs : ↑S ⊆ X) (hp : Within S (Ico b N)) :
    (∑ x ∈ S, ∏ i ∈ Ico b N, D.first x i) ≤ 1 := by
  apply mass v.f hs hp
  · intro x hx j _
    unfold Sys.first pay
    have := posW (D.mask x j)
    refine ⟨by positivity,?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast (single_check _ _ (v.one (hs hx) j)).1
  intro x hx y hy j _ h
  unfold Sys.first pay
  rw [← (v.same (hs hx) (hs hy) h.le).1,← add_div,← add_mul]
  have := posW (D.mask x j)
  rw [div_le_one (by positivity)]
  exact_mod_cast (pair_check _ _ _ (v.two (hs hx) (hs hy) h)).1

theorem price_single {j a : Bits} (ho : oneRow j a) (d c : Bool)
    (h : c = true → freeRow j a) : 0 ≤ price j a d c ∧ price j a d c ≤ 1 := by
  have := posU j
  have le : stepCost j a d c ≤ stepCost j a false c := by
    unfold stepCost
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    cases d <;> decide
  have ht := (Nat.mul_le_mul_right (53*100000) le).trans ((single_check j a ho).2 c h)
  unfold price
  refine ⟨by positivity,?_⟩
  rw [div_le_one (by positivity)]
  exact_mod_cast ht

theorem price_pair {j a b : Bits} {d e c g : Bool}
    (h : (stepCost j a d c + stepCost j b e g)*(53*100000) ≤ U j * (50*151288*12)) :
    price j a d c + price j b e g ≤ 1 := by
  have := posU j
  unfold price
  rw [← add_div,← add_mul,div_le_one (by positivity)]
  exact_mod_cast h

theorem Valid.second_pair (v : Valid D X) (hs : ↑S ⊆ X)
    (hc : Common D S (Ico b N)) (hx : x ∈ S) (hy : y ∈ S) (hi : i ∈ Ico b N)
    (h : dist x y = rad i) : D.second S N x i+D.second S N y i ≤ 1 := by
  have eq : (D.row x i).2.2 = (D.row y i).2.2 := by
    rw [Bool.eq_iff_iff,row_ok,row_ok]
    exact (hc hx hy hi).1
  have pair := (pair_check _ _ _ (v.two (hs hx) (hs hy) h)).2 eq
  have fx : fork S x i := ⟨y,hy,h⟩
  have fy : fork S y i := ⟨x,hx,(dist_comm _ _).trans h⟩
  unfold Sys.second
  rw [← (v.same (hs hx) (hs hy) h.le).1]
  by_cases ho : D.ok x i
  · have hf : D.free x i := ⟨v.open_at (hs hx) (hs hy) h,ho⟩
    have hg : D.free y i := ⟨v.open_at (hs hy) (hs hx) ((dist_comm _ _).trans h),
      (hc hx hy hi).1.mp ho⟩
    have checks := pair.1 (row_ok.mpr ho)
    by_cases m : D.m ≤ 2*D.k
    · have hcx : decide (D.credit S x i) = (D.row x i).2.1 := by
        change _ = nz (D.Q x i)
        simp [Sys.credit,hf,m,nz,fx]
      have hcy : decide (D.credit S y i) = (D.row y i).2.1 := by
        change _ = nz (D.Q y i)
        simp [Sys.credit,hg,m,nz,fy]
      rw [decide_eq_true (show D.debit S N x i from ⟨hf,fx,Or.inl m⟩),hcx,
        decide_eq_true (show D.debit S N y i from ⟨hg,fy,Or.inl m⟩),hcy]
      exact price_pair checks.1
    have hcx : ¬D.credit S x i := by simp [Sys.credit,m,fx]
    have hcy : ¬D.credit S y i := by simp [Sys.credit,m,fy]
    rw [decide_eq_false hcx,decide_eq_false hcy]
    apply price_pair
    apply checks.2
    simp only [decide_eq_true_eq]
    exact v.debit_pair hs hc hx hy (mem_Ico.mp hi).1 h hf hg
  have hn : ¬D.ok y i := mt (hc hx hy hi).1.mpr ho
  have h₁ : ¬D.free x i := mt And.right ho
  have h₂ : ¬D.free y i := mt And.right hn
  rw [decide_eq_false (show ¬D.debit S N x i from mt And.left h₁),
    decide_eq_false (show ¬D.debit S N y i from mt And.left h₂),
    decide_eq_false (show ¬D.credit S x i from mt And.left h₁),
    decide_eq_false (show ¬D.credit S y i from mt And.left h₂)]
  exact price_pair (pair.2 (Bool.eq_false_iff.mpr (mt row_ok.mp ho)))

theorem Valid.second_sum (v : Valid D X) (hs : ↑S ⊆ X) (hp : Within S (Ico b N))
    (hc : Common D S (Ico b N)) :
    (∑ x ∈ S, ∏ i ∈ Ico b N, D.second S N x i) ≤ 1 := by
  apply mass v.f hs hp
  · intro x hx i _
    apply price_single (v.one (hs hx) i)
    intro h
    have hf := (of_decide_eq_true h : D.credit S x i).1
    exact ⟨hf.1,row_ok.mpr hf.2⟩
  exact fun _ hx _ hy _ hi h => v.second_pair hs hc hx hy hi h

end TritCantor.Delay
