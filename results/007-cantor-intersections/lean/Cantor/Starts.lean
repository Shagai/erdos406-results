import Cantor.Powers

/-! A consequence for Erdős 406. The shifts and interval are arbitrary.
The digit test here is literally the list inclusion in the conjecture. -/
noncomputable section
namespace TritCantor
open Finset Erdos406Lab.Pressure
open scoped Classical

def hit (e : ℕ) : Prop := Nat.digits 3 (2^e) ⊆ [0,1]
def starts (B N u v : ℕ) : Finset ℕ :=
  (Ico B (B+N)).filter (fun e => hit e ∧ hit (e+u) ∧ hit (e+v))
def depth (a b : ℕ) := 1 + max (padicValNat 3 a)
    (max (padicValNat 3 b) (padicValNat 3 (b-a)))

theorem hit_even {e : ℕ} (he : hit e) : e = 2*(e/2) := by
  by_contra h
  have eq : e = 2*(e/2)+1 := by omega
  have hb := digit_bridge _ |>.mpr he
  have hd := hb 0
  rw [nat_trit,pow_zero,Nat.div_one,eq,pow_succ,pow_mul,show (2:ℕ)^2 = 4 by rfl] at hd
  have hr : 4^(e/2) % 3 = 1 := by
    have h' := four_pre (e/2)
    rw [← Nat.cast_ofNat (n:=4), ← Nat.cast_pow, nat_pre, pow_one] at h'
    exact h'
  rw [Nat.mul_mod, hr] at hd
  contradiction

theorem hit_four {e d : ℕ} (he : hit e) (hd : e = 2*d) : Clean ((4:Z3)^d) := by
  have h := (digit_bridge _).mpr he
  rw [hd, pow_mul,show (2:ℕ)^2 = 4 by rfl,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

theorem period_injection (B N u v n : ℕ) (hlen : N ≤ 2*3^n) :
    Set.InjOn (fun e => pre ((4:Z3)^(e/2)) (1+n)) (↑(starts B N u v) : Set ℕ) := by
  intro x hx y hy eq
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  obtain ⟨hy,hh'⟩ := mem_filter.mp hy
  have := hit_even hh.1
  have := hit_even hh'.1
  rw [mem_Ico] at hx hy
  rcases lt_trichotomy (x/2) (y/2) with h|h|h
  · exact False.elim (four_injective h (by omega) eq)
  · omega
  · exact False.elim (four_injective h (by omega) eq.symm)

theorem gap_power {a b : ℕ} (hab : a < b) :
    Gap (powerForm a) (powerForm b) (1+padicValNat 3 (b-a)) := four_dist hab

theorem starts_even_bound {t : ℝ} (ht : DistanceRate 2 1 t)
    {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (B N n : ℕ) (hlen : N ≤ 2*3^n) :
    ((starts B N (2*a) (2*b)).card : ℝ) ≤ t^n * 2^(depth a b) := by
  let X := triple (powerForm 0) (powerForm a) (powerForm b)
  have hd : Growth X t (2^depth a b) :=
    triple_upper (by omega) (by omega) (by omega)
      (gap_power ha) (gap_power (ha.trans hab)) (gap_power hab)
      (by unfold depth; rw [Nat.sub_zero]; omega)
      (by unfold depth; rw [Nat.sub_zero]; omega) (by unfold depth; omega) ht
  refine le_trans ?_ (hd.2 1 1 n)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn _ _ (period_injection B N _ _ n hlen)
  intro e he
  obtain ⟨_,h0,ha,hb⟩ := mem_filter.mp he
  have hp := hit_even h0
  refine mem_boxes.mpr ⟨(4:Z3)^(e/2),⟨?_,four_pre _⟩,rfl⟩
  simp only [X, mem_triple, Form.atPoint, powerForm, pow_zero, one_mul, add_zero]
  rw [← pow_add, ← pow_add]
  exact ⟨hit_four h0 hp, hit_four ha (by omega), hit_four hb (by omega)⟩

/-- All fixed nonzero ordered shifts. The factor also covers the empty
case of an odd shift. No maximum starting exponent is assumed. -/
theorem starts_bound {t : ℝ} (ht : DistanceRate 2 1 t)
    {u v : ℕ} (hu : 0 < u) (huv : u < v)
    (B N n : ℕ) (hlen : N ≤ 2*3^n) :
    ((starts B N u v).card : ℝ) ≤ t^n * 2^(depth (u/2) (v/2)) := by
  by_cases h : (starts B N u v).Nonempty
  · obtain ⟨e,he⟩ := h
    obtain ⟨_,h0,h1,h2⟩ := mem_filter.mp he
    have := hit_even h0
    have := hit_even h1
    have := hit_even h2
    have heq : starts B N u v = starts B N (2*(u/2)) (2*(v/2)) := by
      congr 1 <;> omega
    rw [heq]
    exact starts_even_bound ht (by omega) (by omega) B N n hlen
  rw [not_nonempty_iff_eq_empty.mp h, card_empty,Nat.cast_zero]
  have := ht.2.1
  positivity

end TritCantor
