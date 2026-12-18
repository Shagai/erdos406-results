import Ternary.Signed.Normalize
import Ternary.Signed.Scales
import Ternary.Weighted.Integer

/-! The indexing variable is an integer. No integrality or positivity
assumption on the common nonzero real multiplier is needed. -/
namespace Ternary.Signed
open Finset Scale Weighted

def Represents (u : ℝ) (W : ℕ) (n : ℤ) (k : ℕ) : Prop :=
  0 < k ∧ ∃ (B : ℕ) (c : Fin k → ℤ) (e : Fin k → ℕ),
    0 < B ∧ B ≤ 3^W ∧ (∀ i, (c i).natAbs ≤ 3^W) ∧
    ((∑ i, c i * 3^(e i) : ℤ) : ℝ) = B*u*(2:ℝ)^n

def orbit (u : ℝ) (W : ℕ) : Set ℤ := {n | ∃ k, Represents u W n k}
def few (u : ℝ) (W K : ℕ) : Set ℤ := {n | ∃ k ≤ K, Represents u W n k}

noncomputable def least (u : ℝ) (W : ℕ) (n : ℤ) : ℕ := by
  classical
  exact if h : ∃ k, Represents u W n k then Nat.find h else 0

theorem least_spec {u : ℝ} {W : ℕ} {n : ℤ} (hn : n ∈ orbit u W) :
    Represents u W n (least u W n) ∧ ∀ k, Represents u W n k → least u W n ≤ k := by
  classical
  rw [least,dite_eq_left (show ∃ k, Represents u W n k from hn)]
  exact ⟨Nat.find_spec hn,fun _ hk => Nat.find_min' hn hk⟩

theorem unit_decomposition (B : ℕ) (hb : 0 < B) :
    ∃ C d : ℕ, 0 < C ∧ ¬3 ∣ C ∧ C * 3^d = B := by
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    by_cases hd : 3 ∣ B
    · obtain ⟨C,d,hc,hu,he⟩ := ih (B/3) (by omega) (by omega)
      exact ⟨C,d+1,hc,hu,by rw [pow_succ,← mul_assoc,he];omega⟩
    exact ⟨B,0,hb,hd,by simp⟩

def Model (u : ℝ) (W : ℕ) (n : ℤ) (k C : ℕ) (P : Finset ℕ) (f : ℕ → ℤ) : Prop :=
  0 < C ∧ C ≤ 3^W ∧ ¬3 ∣ C ∧ Uniform P f 1 ∧ P.Nonempty ∧
  profile P (256*W) ≤ k ∧ (total P f : ℝ) = C*(3:ℝ)^W*u*(2:ℝ)^n

variable {u : ℝ} {W k : ℕ} {n : ℤ}

theorem make_model (hu : u ≠ 0) (hw : 0 < W) (hr : Represents u W n k) :
    ∃ C P f, Model u W n k C P f := by
  obtain ⟨_,B,c,e,hB,hBu,hc,he⟩ := hr
  obtain ⟨C,d,hC,hnd,hd⟩ := unit_decomposition B hB
  have hCu : C ≤ 3^W := le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^d))
    (hd.le.trans hBu)
  have hdW : d ≤ W := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 3)).mp
    ((Nat.le_mul_of_pos_left _ hC).trans (hd.le.trans hBu))
  let e' := fun i => e i + (W-d)
  obtain ⟨P,f,hf,hp⟩ := balanced (∑ i, c i * 3^(e' i))
  have ht : (total P f : ℝ) = C*(3:ℝ)^W*u*(2:ℝ)^n := by
    have hz : total P f = (∑ i, c i*3^(e i)) * 3^(W-d) := by
      rw [hp,sum_mul]
      apply sum_congr rfl
      intro i _
      unfold e'
      rw [pow_add, mul_assoc]
    have hx : (C:ℝ)*3^W = B * (3:ℝ)^(W-d) := by
      exact_mod_cast (show C*3^W = B*3^(W-d) by rw [← hd,mul_assoc,← pow_add,Nat.add_sub_of_le hdW])
    rw [hz,Int.cast_mul,he,Int.cast_pow,Int.cast_ofNat,hx]
    ring
  refine ⟨C,P,f,hC,hCu,hnd,hf,?_,?_,ht⟩
  · by_contra! hem
    rw [hem,total,sum_empty,Int.cast_zero] at ht
    exact (show (C:ℝ)*3^W*u*2^n ≠ 0 by positivity) ht.symm
  · apply normalization hf hp hc
    apply Nat.le_floor
    have hw' : (1:ℝ) ≤ W := by exact_mod_cast hw
    push_cast
    linarith

theorem model_pair {X Y : ℕ} {P Q : Finset ℕ} {f g : ℕ → ℤ} {k' v : ℕ} {m : ℤ}
    (hp : Model u W n k X P f) (hq : Model u W m k' Y Q g) (hv : m = n+v) :
    ∃ a b, Admissible W P a ∧ Admissible W Q b ∧ total Q b = 2^v * total P a := by
  obtain ⟨hx,hx',hx3,hf,_,_,he⟩ := hp
  obtain ⟨hy,hy',hy3,hg,_,_,he'⟩ := hq
  obtain ⟨ha,hav⟩ := cleared hf hy hy' hy3
  obtain ⟨hb,hbv⟩ := cleared hg hx hx' hx3
  refine ⟨_,_,ha,hb,?_⟩
  rw [hav,hbv]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul,Int.cast_mul,Int.cast_mul,he,he',hv,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]
  push_cast
  ring

end Ternary.Signed
