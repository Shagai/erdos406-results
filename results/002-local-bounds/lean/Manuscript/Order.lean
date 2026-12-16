import LocalBounds

/-!
Section 2. The search needs only existence of a representative.
Here we prove the exact order and uniqueness claims in the manuscript,
including the permutation relating exponent labels to multiplier labels.
The parameters k and d denote K-1 and the number of digits above K.
-/
namespace LocalBounds.Manuscript
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem one_lt (k : Nat) : 1 < 3^(k+1) := by
  have h := Nat.pow_lt_pow_right (by decide : 1 < 3) (Nat.zero_lt_succ k)
  exact h

theorem periods {k n : Nat} (h : 3^k ∣ n) :
    Cong (3^(k+1)) (4^n) 1 := by
  obtain ⟨j,rfl⟩ := h
  rw [Nat.pow_mul]
  simpa only [Nat.one_pow] using Cong.pow (period_congr k) j

theorem exact_order (k n : Nat) : Cong (3^(k+1)) (4^n) 1 ↔ 3^k ∣ n := by
  refine ⟨?_, periods⟩
  intro h
  induction k with
  | zero => simp
  | succ k ih =>
    have h' := Cong.down h (Nat.pow_dvd_pow 3 (Nat.le_succ (k+1)))
    obtain ⟨j,rfl⟩ := ih h'
    rw [Nat.pow_succ 3 (k+1)] at h
    have step := shift_digit 0 k j
    simp only [Nat.zero_add,Nat.pow_zero] at step
    have eq := congrArg (· / 3^(k+1)) (step.symm.trans h)
    change (1+3^(k+1)*j)%(3^(k+1)*3)/3^(k+1) = 1%(3^(k+1)*3)/3^(k+1) at eq
    rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt (one_lt k),Nat.zero_add,Nat.zero_mod] at eq
    rw [Nat.pow_succ]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero eq)

/-- Divisibility form of the valuation formula, also valid when n is zero. -/
theorem valuation (k n : Nat) : 3^(k+1) ∣ 4^n-1 ↔ 3^k ∣ n := by
  rw [← exact_order k n]
  let m := 3^(k+1)
  have lt : 1 < m := one_lt k
  have pos : 1 ≤ 4^n := Nat.pow_pos (by decide)
  constructor
  · rintro ⟨b,hb⟩
    have eq : 4^n = 1+m*b := by unfold m; omega
    rw [eq]
    exact Nat.add_mul_mod_self_left ..
  · intro h
    have eq : 4^n % m = 1 := h.trans (Nat.mod_eq_of_lt lt)
    have parts := Nat.mod_add_div (4^n) m
    rw [eq] at parts
    exact ⟨4^n/m,show 4^n-1 = m*(4^n/m) by omega⟩

theorem cancel_four {a b k p : Nat} (h : Cong (3^(k+1)) (a*4^p) (b*4^p)) :
    Cong (3^(k+1)) a b := by
  have le : p ≤ 3^k*p := Nat.le_mul_of_pos_left p (Nat.pow_pos (by decide))
  let s := 3^k*p-p
  have unit : Cong (3^(k+1)) (4^p*4^s) 1 := by
    rw [← Nat.pow_add,show p+s = 3^k*p by unfold s; omega]
    exact periods (Nat.dvd_mul_right _ _)
  have eq := Cong.mul h (show Cong (3^(k+1)) (4^s) (4^s) from rfl)
  rw [Nat.mul_assoc,Nat.mul_assoc b] at eq
  have left := Cong.mul (show Cong (3^(k+1)) a a from rfl) unit
  have right := Cong.mul (show Cong (3^(k+1)) b b from rfl) unit
  simpa only [Nat.mul_one] using left.symm.trans (eq.trans right)

theorem unique_small {k a b : Nat} (h : Cong (3^(k+1)) (4^a) (4^b))
    (ha : a < 3^k) (hb : b < 3^k) : a = b := by
  have aux : ∀ {x y}, Cong (3^(k+1)) (4^x) (4^y) → y ≤ x → x < 3^k → x = y := by
    intro x y he le lt
    have u : Cong (3^(k+1)) (4^(x-y)) 1 := by
      apply cancel_four (p:=y)
      rwa [← Nat.pow_add,Nat.sub_add_cancel le,Nat.one_mul]
    have := Nat.eq_zero_of_dvd_of_lt ((exact_order _ _).mp u) (show x-y < 3^k by omega)
    omega
  rcases Nat.le_total b a with le|le
  · exact aux h le ha
  · exact (aux h.symm le hb).symm

theorem exact_recurrence (k s j t : Nat) :
    Cong (3^(k+1)) (2^(2*s + 2*j*3^k + 2*t)) (4^s * 4^t) := by
  rw [show 2*s+2*j*3^k+2*t=2*(s+3^k*j+t) by grind,
      Nat.pow_mul,show (2:Nat)^2=4 by decide,Nat.pow_add 4, Nat.pow_add 4]
  have h := Cong.mul (show Cong (3^(k+1)) (4^s) (4^s) from rfl)
    (periods (k:=k) (Nat.dvd_mul_right _ j))
  rw [Nat.mul_one] at h
  exact Cong.mul h (show Cong (3^(k+1)) (4^t) (4^t) from rfl)

def label (k d j : Nat) := (4^(3^k*j)/3^(k+1))%3^d

theorem label_eq (k d j : Nat) :
    4^(3^k*j)%3^(k+1+d) = 1+3^(k+1)*label k d j := by
  have v := periods (k:=k) (Nat.dvd_mul_right _ j)
  rw [Nat.pow_add,Nat.mod_mul,v,Nat.mod_eq_of_lt (one_lt k)]
  rfl

theorem label_reduced (k d j : Nat) :
    (4^(j*3^k)%3^(k+1+d)-1)/3^(k+1) = label k d j := by
  rw [Nat.mul_comm j,label_eq,Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

theorem code_eq {k d x p z : Nat}
    (h : Cong (3^(k+1+d)) x ((1+3^(k+1)*z)*4^p)) :
    Cong (3^(k+1)) x (4^p) := by
  have h' := Cong.down h (Nat.pow_dvd_pow 3 (show k+1 ≤ k+1+d by omega))
  have eq : Cong (3^(k+1)) (1+3^(k+1)*z) 1 := Nat.add_mul_mod_self_left ..
  have tail := Cong.mul eq (show Cong (3^(k+1)) (4^p) (4^p) from rfl)
  rw [Nat.one_mul] at tail
  exact h'.trans tail

theorem code_unique {k d x p q z v : Nat} (hp : p < 3^k) (hq : q < 3^k)
    (hz : z < 3^d) (hv : v < 3^d)
    (f : Cong (3^(k+1+d)) x ((1+3^(k+1)*z)*4^p))
    (g : Cong (3^(k+1+d)) x ((1+3^(k+1)*v)*4^q)) : p=q ∧ z=v := by
  have eq := unique_small ((code_eq f).symm.trans (code_eq g)) hp hq
  subst q
  refine ⟨rfl,?_⟩
  have h := f.symm.trans g
  rw [show k+1+d=k+d+1 by omega] at h
  have u := cancel_four h
  rw [show k+d+1 = k+1+d by omega,Nat.pow_add] at u
  have v' := congrArg (· / 3^(k+1)) u
  simp only [Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0<3)),
    Nat.div_eq_of_lt (one_lt k), Nat.zero_add,Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt hv] at v'
  exact v'

theorem code_exists (k d x : Nat) (hx : x%3=1) :
    ∃ p < 3^k, ∃ z < 3^d, Cong (3^(k+1+d)) x ((1+3^(k+1)*z)*4^p) := by
  obtain ⟨s,_,h⟩ := power_rep (k+d) x hx
  let p := s%3^k
  let j := s/3^k
  refine ⟨p,Nat.mod_lt _ (Nat.pow_pos (by decide)),label k d j,
    Nat.mod_lt _ (Nat.pow_pos (by decide)),?_⟩
  have v : Cong (3^(k+1+d)) (4^(3^k*j)) (1+3^(k+1)*label k d j) := by
    rw [← label_eq]
    exact (Nat.mod_mod ..).symm
  have a := Cong.mul v (show Cong (3^(k+1+d)) (4^p) (4^p) from rfl)
  rw [← Nat.pow_add,show 3^k*j+p=s from Nat.div_add_mod ..] at a
  rw [show k+d+1=k+1+d by omega] at h
  exact h.trans a

theorem label_bijection (k d z : Nat) (hz : z < 3^d) :
    ∃ j < 3^d, label k d j = z ∧ ∀ i < 3^d, label k d i = z → i = j := by
  have one : (1+3^(k+1)*z)%3 = 1 := by
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.add_mul_mod_self_left]
  obtain ⟨s,hs,he⟩ := power_rep (k+d) _ one
  rw [show k+d+1=k+1+d by omega] at he
  have hs' : 3^k ∣ s := by
    apply (exact_order k s).mp
    exact (Cong.down he.symm (Nat.pow_dvd_pow 3 (by omega : k+1 ≤ k+1+d))).trans
      (Nat.add_mul_mod_self_left ..)
  obtain ⟨j,rfl⟩ := hs'
  rw [Nat.pow_add] at hs
  have pos : 0 < 3^k := Nat.pow_pos (by decide)
  refine ⟨j,Nat.lt_of_mul_lt_mul_left hs,?_,?_⟩
  · rw [Nat.pow_add 3 (k+1)] at he
    have h := congrArg (· / 3^(k+1)) he
    dsimp only at h
    rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt (one_lt k),Nat.zero_add,Nat.mod_eq_of_lt hz] at h
    exact h.symm
  · intro i hi eq
    have test : Cong (3^(k+1+d)) (4^(3^k*i)) (4^(3^k*j)) := by
      unfold Cong
      rw [label_eq,eq,← he]
      exact Nat.mod_eq_of_lt (by
        rw [Nat.pow_add 3 (k+1)]
        have t := Nat.mul_le_mul_left (3^(k+1)) hz
        rw [Nat.mul_succ] at t
        have := one_lt k
        omega) |>.symm
    rw [show k+1+d=k+d+1 by omega] at test
    apply Nat.eq_of_mul_eq_mul_left pos
    apply unique_small test
    · rw [Nat.pow_add]; exact (Nat.mul_lt_mul_left pos).mpr hi
    · rwa [Nat.pow_add]

end LocalBounds.Manuscript
