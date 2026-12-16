import Wide.Search

/-!
Simultaneous coverage of eleven ternary digits. Bit r records a possible
label r. A mask for a fixed slope is constructed by doubling from the
one available empty word. The shifts add one allowed power of three at a time.
-/
namespace LocalBounds.Wide
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev At (v i : Nat) := v.testBit i = true

theorem at_and {a b i : Nat} : At (Nat.land a b) i ↔ At a i ∧ At b i := by
  change (a &&& b).testBit i = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true]

theorem at_or {a b i : Nat} : At (Nat.lor a b) i ↔ At a i ∨ At b i := by
  change (a ||| b).testBit i = true ↔ _
  rw [Nat.testBit_or, Bool.or_eq_true]

theorem at_one {a i : Nat} : At (Nat.shiftLeft 1 a) i ↔ a = i := by
  change ((1:Nat) <<< a).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq]

theorem at_zero {i : Nat} (h : At 0 i) : False := by
  simp [At] at h

theorem at_left {a i : Nat} (delta : Nat) (h : At a i) :
    At (Nat.shiftLeft a delta) (delta+i) := by
  change (a <<< delta).testBit (delta+i) = true
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_cancel_left]
  exact ⟨by omega,h⟩

theorem at_top {w i : Nat} : At (top w) i ↔ i < w := by
  change (((1:Nat) <<< w)-1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

theorem at_rot {v i w delta : Nat} (hi : i < w) (h : At v (delta+i)) :
    At (rot v w delta) i := by
  refine at_and.mpr ⟨?_,at_top.mpr hi⟩
  change (v >>> delta).testBit i = true
  rw [Nat.testBit_shiftRight]
  exact h

theorem at_dbl {a i w delta : Nat} (hi : i < w) (hd : delta < w)
    (h : At a ((delta+i)%w)) : At (rot (dbl a w) w delta) i := by
  apply at_rot hi
  apply at_or.mpr
  by_cases lt : delta+i < w
  · left; rwa [Nat.mod_eq_of_lt lt] at h
  · right
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt lt),Nat.mod_eq_of_lt (by omega)] at h
    simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt lt)] using at_left w h

theorem add_trit {a w v j : Nat} (hw : 0 < w) (hv : v < w)
    (h : At a ((v*j)%w)) (n : Nat) :
    At (rot (dbl a w) w (((w-v)*3^n)%w)) ((v*(j+3^n))%w) := by
  apply at_dbl (Nat.mod_lt _ hw) (Nat.mod_lt _ hw)
  rw [Nat.mod_add_mod, Nat.add_mod_mod]
  have eq : (w-v)*3^n + v*(j+3^n) = w*3^n + v*j := by
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_right_comm, ← Nat.add_mul,
        Nat.sub_add_cancel (Nat.le_of_lt hv)]
  rwa [eq, Nat.mul_add_mod]

theorem build_sound {n x w v : Nat} (hw : 0 < w) (hv : v < w) (h : good n x = true) :
    At (build w v n) (v*(x % 3^n)%w) := by
  induction n with
  | zero =>
    simp only [Nat.pow_zero,Nat.mod_one,Nat.mul_zero,Nat.zero_mod]
    change At 1 0
    decide
  | succ n ih =>
    have sub := ih (good_drop (Nat.le_succ _) h)
    have hd := (good_iff _ _).mp h n (Nat.lt_succ_self _)
    change At (Nat.lor (build w v n)
      (rot (dbl (build w v n) w) w (((w-v)*3^n)%w))) _
    rw [Nat.pow_succ, Nat.mod_mul, at_or]
    rcases (show x / 3^n % 3 = 0 ∨ x / 3^n % 3 = 1 by omega) with e|e
    · left; rwa [e,Nat.mul_zero,Nat.add_zero]
    · right; rw [e,Nat.mul_one]
      exact add_trit hw hv sub n

theorem roll_sound {n m iw w q r : Nat} (hi : r < 3^n) (hinv : Cong (3^n) (iw*w) 1)
    (eq : m = dbl (build (3^n) (iw%3^n) n) (3^n))
    (g : good n (q+w*r) = true) : At (roll (3^n) m iw q) r := by
  have pos := Nat.pow_pos (n:=n) (by decide : 0 < 3)
  have h := build_sound pos (Nat.mod_lt iw pos) g
  rw [Nat.mod_mul_mod,Nat.mul_mod_mod,Nat.mul_add,← Nat.mul_assoc] at h
  have eq₂ : Cong (3^n) (iw*q + (iw*w)*r) (iw*q + r) := by
    have eq₁ := Cong.mul hinv (show Cong (3^n) r r from rfl)
    rw [Nat.one_mul] at eq₁
    exact Cong.add (Eq.refl _) eq₁
  rw [eq₂] at h
  rw [eq]
  apply at_dbl hi (Nat.mod_lt (iw*q) pos)
  rwa [Nat.mod_add_mod]

def Valid (w : Nat) (m : Masks) : Prop :=
  Cong 177147 (m.inv*w) 1 ∧
  m.big = dbl (build 177147 (m.inv%177147) 11) 177147 ∧
  m.small = dbl (build 243 (m.inv%243) 5) 243

theorem mask_sound {q w r : Nat} {m : Masks} (valid : Valid w m)
    (h : good 11 (q+w*r) = true) : At (mask q m) (r%177147) := by
  apply roll_sound (n:=11) (Nat.mod_lt _ (by decide)) valid.1 valid.2.1
  rw [good_congr (Cong.add (Eq.refl (q%3^11)) (show Cong (3^11) (w*(r%177147)) (w*r) from
    Nat.mul_mod_mod w r (3^11)))]
  exact h

theorem part_sound {q w r s : Nat} {m : Masks} (slots : Nat)
    (valid : Valid w m) (h : good 5 ((q+r*w)/177147+w*s) = true) :
    At (part r q w m slots) (key r slots + s%243) := by
  apply at_left
  have v : Cong (3^5) (m.inv*w) 1 := Cong.down valid.1 (by decide)
  apply roll_sound (n:=5) (Nat.mod_lt _ (by decide)) v valid.2.2
  change good 5 ((q+r*w)/177147+w*(s%243)) = true
  rw [good_congr (Cong.add (Eq.refl (((q+r*w)/177147)%3^5))
    (show Cong (3^5) (w*(s%243)) (w*s) from Nat.mul_mod_mod w s (3^5)))]
  exact h

end LocalBounds.Wide
