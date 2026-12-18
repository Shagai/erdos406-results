import Cantor.SixSharp
import Cantor.Quartets

/-! Any prescribed pattern of four, five or six distinct exponents. -/
noncomputable section
namespace TritCantor.Prescribed
open Finset Orbit Erdos406Lab.Pressure
open scoped Classical ENNReal

def starts (S : Finset ℕ) (x : Z3) (B N : ℕ) :=
  (Ico B (B+N)).filter (fun e => ∀ s ∈ S, Clean (atTime x (e+s)))

def times (J : ℕ) := {x : Z3 | ∃ S : Finset ℕ, J ≤ S.card ∧ ∀ e ∈ S, Clean (atTime x e)}

variable {S : Finset ℕ} {j e : ℕ} {t : ℝ} {x : Z3}

theorem fixed (hj : 3 ≤ j) (hu : j ≤ 5) (size : j+1 ≤ S.card)
    (ht : DistanceRate j 1 t) : ∃ C, Growth (family S powerForm) t C := by
  by_cases he : j=3
  · subst j
    exact Paired.four_growth (power_valid _) size ht
  exact Extra.sharp_growth (power_valid _) (by omega) hu size ht

theorem to_form (hx : x ≠ 0) (he : Clean (atTime x e)) {s : ℕ}
    (h : Clean (atTime x (e+s))) : Clean (powerForm (s/2) (atTime x e)) := by
  have h' : Clean (atTime x (e+2*(s/2))) := by rwa [← Orbit.even hx he h]
  simpa only [step4,Form.atPoint,powerForm,add_zero] using h'

set_option maxHeartbeats 800000 in
theorem scales (hj : 3 ≤ j) (hu : j ≤ 5) (anchor : 0 ∈ S) (size : j+1 ≤ S.card)
    (ht : DistanceRate j 1 t) : ∃ C : ℝ, 0 < C ∧ ∀ (x : Z3) (B N n : ℕ),
    x ≠ 0 → N ≤ 2*3^n → ((starts S x B N).card : ℝ) ≤ t^n * C := by
  by_cases h : ∃ (x : Z3) (B N : ℕ), x ≠ 0 ∧ (starts S x B N).Nonempty
  · obtain ⟨x,B,N,hx,e,he⟩ := h
    obtain ⟨_,clean⟩ := mem_filter.mp he
    have h₀ : Clean (atTime x e) := clean 0 anchor
    let U := S.image (· / 2)
    have same : U.card = S.card := by
      apply card_image_iff.mpr
      intro a ha b hb eq
      have := Orbit.even hx h₀ (clean a ha)
      have := Orbit.even hx h₀ (clean b hb)
      change a/2=b/2 at eq
      omega
    obtain ⟨C,hg⟩ := fixed hj hu (S:=U) (same.symm ▸ size) ht
    refine ⟨C,hg.1,?_⟩
    intro y A M n hy hlen
    refine le_trans ?_ (hg.2 (y.valuation.toNat+1) (3^y.valuation.toNat) n)
    apply Nat.cast_le.mpr
    have sub : (↑(starts S y A M) : Set ℕ) ⊆ ↑(Orbit.indices y A M 0 0) := by
      intro r hr
      obtain ⟨hm,i⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hm,i 0 anchor,i 0 anchor,i 0 anchor⟩
    apply card_le_card_of_injOn _ _ ((Orbit.inj hy hlen).mono sub)
    intro r hr
    obtain ⟨_,i⟩ := mem_filter.mp hr
    refine mem_boxes.mpr ⟨_,⟨?_,start_prefix (e:=r) hy (i 0 anchor)⟩,rfl⟩
    intro a ha
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    exact to_form (e:=r) (s:=s) hy (i 0 anchor) (i s hs)
  refine ⟨1,zero_lt_one,?_⟩
  intro x B N n hx _
  have hem : ¬ (starts S x B N).Nonempty := fun e => h ⟨x,B,N,hx,e⟩
  rw [not_nonempty_iff_eq_empty.mp hem,card_empty,Nat.cast_zero,mul_one]
  exact pow_nonneg ht.2.1.le n

open Real in
theorem uniform (hj : 3 ≤ j) (hu : j ≤ 5) (anchor : 0 ∈ S) (size : j+1 ≤ S.card)
    (ht : DistanceRate j 1 t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Z3) (B N : ℕ), x ≠ 0 → 0 < N →
      ((starts S x B N).card : ℝ) ≤ C * (((N+1)/2 : ℕ) : ℝ) ^ (logb 3 t) := by
  obtain ⟨C,hC,hg⟩ := scales hj hu anchor size ht
  have hi := rate_one ht
  have ht' := ht.2.1
  refine ⟨t*C,mul_pos ht' hC,?_⟩
  intro x B N hx hn
  let m := (N+1)/2
  let k := Nat.log 3 m
  have h₁ : (3:ℝ)^k ≤ m := by exact_mod_cast Nat.pow_log_le_self 3 (show m ≠ 0 by dsimp [m]; omega)
  have h₂ : m < 3^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) m
  have hl : N ≤ 2*3^(k+1) := by dsimp [m] at h₂; omega
  have eq : ((3:ℝ)^k)^(logb 3 t) = t^k := by
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3),mul_comm,rpow_mul_natCast (by norm_num),
      rpow_logb (by norm_num) (by norm_num) ht']
  have he : t^k ≤ (m:ℝ)^(logb 3 t) := by
    rw [← eq]
    exact rpow_le_rpow (by positivity) h₁ (logb_pos (by norm_num) hi).le
  refine (hg x B N _ hx hl).trans ?_
  rw [pow_succ,mul_assoc,mul_comm (t^k)]
  exact mul_le_mul_of_nonneg_left he (mul_pos ht' hC).le

theorem reduce_times (hx : x ∈ times (j+1)) :
    ∃ (e : ℕ) (S : Finset ℕ), j+1 ≤ S.card ∧ atTime x e ∈ family S powerForm := by
  obtain ⟨T,hT,h⟩ := hx
  have ht := card_pos.mp (show 0 < T.card by omega)
  let e := T.min' ht
  have he := h e (min'_mem _ _)
  by_cases hz : x = 0
  · subst x
    refine ⟨0,T,hT,?_⟩
    intro a _
    simpa [Form.atPoint,powerForm,atTime] using he
  have shift (a : ℕ) (ha : a ∈ T) : Clean (atTime x (e+(a-e))) := by
    rw [Nat.add_sub_of_le (min'_le T a ha)]
    exact h a ha
  let U := T.image (fun a => (a-e)/2)
  have same : U.card = T.card := by
    apply card_image_iff.mpr
    intro a ha b hb eq
    have aa : e ≤ a := min'_le T a ha
    have bb : e ≤ b := min'_le T b hb
    have := Orbit.even hz he (shift a ha)
    have := Orbit.even hz he (shift b hb)
    change (a-e)/2=(b-e)/2 at eq
    omega
  refine ⟨e,U,same.symm ▸ hT,?_⟩
  intro k hk
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
  exact to_form hz he (shift a ha)

theorem dyadic (hj : 3 ≤ j) (hu : j ≤ 5) (ht : DistanceRate j 1 t) :
    packDim (times (j+1)) ≤ exponent t := by
  let A := ℕ × {S : Finset ℕ // j+1 ≤ S.card}
  let U := fun i : A => {x : Z3 | atTime x i.1 ∈ family i.2.val powerForm}
  have h : times (j+1) ⊆ ⋃₀ Set.range U := by
    rw [Set.sUnion_range]
    intro x hx
    obtain ⟨e,S,hS,hy⟩ := reduce_times hx
    exact Set.mem_iUnion.mpr ⟨(e,⟨S,hS⟩),hy⟩
  refine iInf_le_of_le (Set.range U) (iInf_le_of_le (Set.countable_range U) (iInf_le_of_le h ?_))
  refine iSup_le ?_
  rintro ⟨Y,i,rfl⟩
  obtain ⟨C,hg⟩ := fixed hj hu i.2.property ht
  exact pull hg (rate_one ht) i.1

end TritCantor.Prescribed
