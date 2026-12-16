import Manuscript.Order

/-!
All-digit bounds for every nonzero 3-adic multiplier and ordinary realizations
of the table entries. These observations apply without any external search.
-/

namespace LocalBounds
set_option autoImplicit false

namespace Adic

/-- All ternary digits of the product, including any initial zeroes. -/
def CleanProduct (u : Adic) (n : Nat) : Prop := ∀ i, u.productDigit n i ≤ 1

open Classical in
noncomputable def allHits (u : Adic) (a W : Nat) : List Nat :=
  (List.range' a W).filter fun n => decide (u.CleanProduct n)

open Classical in
theorem mem_allHits {u : Adic} {a W n : Nat} :
    n ∈ u.allHits a W ↔ (a ≤ n ∧ n < a+W) ∧ u.CleanProduct n := by
  rw [allHits,List.mem_filter,List.mem_range'_1,decide_eq_true_eq]

theorem natural (x n i : Nat) : (ofNat x).productDigit n i = x*2^n/3^i%3 := by
  simp only [ofNat,productDigit,Nat.pow_succ]
  rw [← Nat.mod_mul_right_div_self _ (3^i) 3, Nat.mod_mul_mod,Nat.mod_mul_right_div_self]

theorem all_ordinary (a W : Nat) : (ofNat 1).allHits a W = fullHits a W := by
  classical
  have he : (ofNat 1).CleanProduct = CleanPower := by
    funext n
    simp only [CleanProduct,CleanPower,natural,Nat.one_mul]
  simp only [allHits,he,fullHits]

theorem all_le {u : Adic} {v : Nat} (hv : u.Order v) (a W L : Nat) :
    (u.allHits a W).length ≤ (u.passing v a W L).length := by
  apply subset_size (List.Nodup.sublist List.filter_sublist (List.nodup_range' 1))
  intro n hn
  obtain ⟨pos,h⟩ := mem_allHits.mp hn
  exact (mem_passing hv).mpr ⟨pos,fun i _ => h (v+i)⟩

end Adic

theorem Sharp.all_digits {W L c : Nat} (h : Sharp W L c)
    (u : Adic) (hu : u.Nonzero) (a : Nat) : (u.allHits a W).length ≤ c := by
  obtain ⟨v,hv⟩ := u.order_exists hu
  exact Nat.le_trans (Adic.all_le hv a W L) (h.adic u v a hv)

/-- Raising the precision cannot lose the upper bound, even beyond the
widths where equality has been witnessed. -/
theorem Sharp.higher {W L c : Nat} (h : Sharp W L c)
    {u : Adic} {v : Nat} (hv : u.Order v) {d : Nat} (le : L ≤ d) (a : Nat) :
    (u.passing v a W d).length ≤ c := by
  refine Nat.le_trans ?_ (h.adic u v a hv)
  apply subset_size (hit_distinct _ _ _ _)
  intro n hn
  obtain ⟨pos,g⟩ := (Adic.mem_passing hv).mp hn
  exact (Adic.mem_passing hv).mpr ⟨pos,fun i hi => g i (Nat.lt_of_lt_of_le hi le)⟩

namespace Certificates
open Manuscript

/-- The same starting exponent works simultaneously for every stored
offset. The modulus is for the exact width of the page. -/
def Realized (d : Nat) (e : Entry) : Prop :=
  ∃ s < 3^(d-1), ∀ j : Nat, let a := 2*s + 2*j*3^(d-1)
    2^a % 3^d = e.x ∧ ∀ t ∈ e.offsets, good d (2^(a+2*t)) = true

theorem realized {b m k : Nat} {e : Entry} (h : validRow b m (k+1) e = true) :
    Realized (k+1) e := by
  obtain ⟨lt,hx,_,_,_,_,all⟩ := validRow_sound h
  obtain ⟨s,hs,eq⟩ := power_rep k e.x hx
  refine ⟨s,hs,fun j => ?_⟩
  have rep := exact_recurrence k s j 0
  simp only [Nat.mul_zero,Nat.add_zero,Nat.pow_zero,Nat.mul_one] at rep
  refine ⟨rep.trans (eq.symm.trans (Nat.mod_eq_of_lt lt)),?_⟩
  intro t ht
  rw [Nat.add_sub_cancel, good_congr (exact_recurrence k s j t),
    ← good_congr (Cong.mul eq (show Cong (3^(k+1)) (4^t) (4^t) from rfl))]
  exact (all t ht).2

theorem terminal_realizations :
    (∀ e ∈ small62, Realized 62 e) ∧ (∀ e ∈ short84, Realized 84 e) ∧
    (∀ e ∈ long62, Realized 62 e) :=
  ⟨fun _ he => realized (k:=61) (row small62_valid he),
   fun _ he => realized (k:=83) (row short84_valid he),
   fun _ he => realized (k:=61) (row long62_valid he)⟩

theorem shifted_carry (x t d j : Nat) :
    (x+j*3^d)*4^t / 3^d % 3 = (x*4^t / 3^d + j) % 3 := by
  rw [Nat.mul_comm j,Nat.add_mul,Nat.mul_assoc (3^d),Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
  apply Cong.add (show Cong 3 (x*4^t/3^d) (x*4^t/3^d) from rfl)
  unfold Cong
  rw [Nat.mul_mod, pow4_unit, Nat.mul_one,Nat.mod_mod]

end Certificates
end LocalBounds
