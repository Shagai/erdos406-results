import Manuscript.Words

/-!
Sections 3 and 4. Method A, the affine digit step, the partition identity
and integer bounds. The partition identity is an arithmetic check only.
-/
namespace LocalBounds.Manuscript
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem multiplier_digits (k p i u : Nat) (hk : k ≤ 18) :
    let a := 4^p % 3^57
    let b := a * (1+3^(k+1)*i)
    let q := (b/3^19)%3^38
    let w := a%3^38
    let x := (1+3^(k+1)*(i+3^(18-k)*u))*4^p
    w%3 = 1 ∧ good 57 x = (good 19 b && good 38 (q+w*u)) := by
  let a := 4^p % 3^57
  let b := a*(1+3^(k+1)*i)
  dsimp only
  constructor
  · rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 3^38),
      Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 3^57),pow4_unit]
  have factor : 3^(k+1)*3^(18-k) = 3^19 := by
    rw [← Nat.pow_add,show k+1+(18-k)=19 by omega]
  have prod : (1+3^(k+1)*(i+3^(18-k)*u))*a = b+3^19*(a*u) := by
    unfold b
    rw [←factor]
    grind
  rw [← good_congr (show Cong (3^57)
      ((1+3^(k+1)*(i+3^(18-k)*u))*a) ((1+3^(k+1)*(i+3^(18-k)*u))*4^p)
      from Nat.mul_mod_mod ..),prod,good_affine 19 38]
  have eq := Cong.add (show Cong (3^38) (b/3^19%3^38) (b/3^19) from Nat.mod_mod ..)
    (show Cong (3^38) (a%3^38*u) (a*u) from Nat.mod_mul_mod ..)
  rw [← good_congr eq]

theorem step_digits (n q w i u : Nat) :
    good (n+1) (q+w*(i+3*u)) =
      ((q+w*i)%3 != 2 && good n ((q+w*i)/3+w*u)) := by
  rw [Nat.add_comm n,show q+w*(i+3*u) = q+w*i+3^1*(w*u) by grind,good_affine]
  simp [good]

theorem two_choices (q w : Nat) (hw : w%3=1) :
    ([0,1,2].filter (fun i => (q+w*i)%3 != 2)).length = 2 := by
  have h : ∀ i, (q+w*i)%3=(q%3+i)%3 := by
    intro i
    rw [Nat.add_mod, Nat.mul_mod, hw,Nat.one_mul, ← Nat.add_mod]
    rw [Nat.add_mod_mod,Nat.mod_add_mod]
  simp only [List.filter_cons,h,List.filter_nil]
  rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with t|t|t <;> rw [t] <;> decide

/-- Sum of rejected classes, each weighted by its remaining descendants. -/
def removed (V A : Nat → Nat) (d : Nat) : Nat → Nat
  | 0 => V d - A d
  | n+1 => (V d - A d)*3^(n+1) + removed V A (d+1) n

theorem partition (V A : Nat → Nat) (d n : Nat)
    (le : ∀ i, d ≤ i → i ≤ d+n → A i ≤ V i)
    (step : ∀ i, d ≤ i → i < d+n → V (i+1) = 3*A i) :
    removed V A d n + A (d+n) = V d*3^n := by
  induction n generalizing d with
  | zero =>
    simpa [removed] using Nat.sub_add_cancel (le d (by omega) (by omega))
  | succ n ih =>
    rw [removed, Nat.add_assoc,show d+(n+1)=d+1+n by omega,ih (d+1)
      (fun i a b => le i (by omega) (by omega)) (fun i a b => step i (by omega) (by omega)),
      step d (by omega) (by omega),Nat.pow_succ']
    have eq := Nat.sub_add_cancel (le d (by omega) (by omega))
    rw [Nat.mul_comm 3 (A d),Nat.mul_assoc,← Nat.add_mul,eq]

theorem coverage_total (k : Nat) (hk : k ≤ 18) (V A : Nat → Nat)
    (roots : V 19 = 3^(18-k))
    (le : ∀ i, 19 ≤ i → i ≤ 57 → A i ≤ V i)
    (step : ∀ i, 19 ≤ i → i < 57 → V (i+1) = 3*A i) :
    removed V A 19 38 + A 57 = 3^(56-k) := by
  rw [partition V A 19 38 le step, roots, ← Nat.pow_add,show 18-k+38=56-k by omega]

theorem lift_size {q w i : Nat} (hq : q < 3^38) (hw : w < 3^38) (hi : i ≤ 2) :
    q+w*i < 3^39 ∧ q+w*i < 2^64 ∧ (q+w*i)/3 < 3^38 := by
  have le := Nat.mul_le_mul_left w hi
  omega

theorem init_size {k a b i : Nat} (hk : k=11 ∨ k=14)
    (ha : a < 3^(56-k)) (hb : b < 3^(56-k)) (hi : i < 3^(18-k)) :
    b+i*a < 3^52 ∧ b+i*a < 2^128 := by
  have le := Nat.mul_le_mul_left i (Nat.le_of_lt ha)
  have bound := Nat.mul_le_mul_right (3^(56-k)) hi
  rcases hk with rfl|rfl <;> omega

theorem top_size {c q r h t g : Nat} (hc : c < block) (hq : q < block)
    (hr : r < block) (hh : h < block) (ht : t < block) (hg : g < block) :
    c+q+r*h+t*g < 3*block^2 ∧ c+q+r*h+t*g < 2^64 := by
  have a := Nat.mul_le_mul (Nat.le_of_lt hr) (Nat.le_of_lt hh)
  have b := Nat.mul_le_mul (Nat.le_of_lt ht) (Nat.le_of_lt hg)
  unfold block at *
  omega

theorem word_sizes : 3*block < 2^32 ∧ 3*block^2 < 2^64 ∧
    4*block^3 < 2^128 ∧ 3^52 < 2^128 ∧ 3^39 < 2^64 := by decide

end LocalBounds.Manuscript
