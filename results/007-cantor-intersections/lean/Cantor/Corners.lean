import Cantor.Residues

/-! A rectangle of hit times has no collisions of its two time coordinates
at any prefix depth, after time residues have been identified. -/
noncomputable section
namespace TritCantor.Residues
open Finset Orbit Erdos406Lab.Pressure
open scoped Classical

variable {x : Z3} {e f s t i m : ℕ}

theorem same_time (hx : x ≠ 0) (he : Clean (atTime x e)) (hf : Clean (atTime x f))
    (eq : pre (atTime x e) (x.valuation.toNat+1+m) =
      pre (atTime x f) (x.valuation.toNat+1+m)) :
    e ≡ f [MOD 2*3^m] := by
  have aux {a b : ℕ} (h : a < b) (ha : Clean (atTime x a)) (hb : Clean (atTime x b))
      (p : pre (atTime x a) (x.valuation.toNat+1+m) =
        pre (atTime x b) (x.valuation.toNat+1+m)) : a ≡ b [MOD 2*3^m] := by
    let d := (b-a)/2
    have hd : b-a = 2*d := Orbit.even (u:=b-a) hx ha (by rwa [Nat.add_sub_of_le h.le])
    have hu := pre_eq.mp p
    rw [show b=a+2*d by omega,step4,dist_eq_norm,
      show atTime x a - 4^d*atTime x a = (1-4^d)*atTime x a by ring,
      PadicInt.norm_mul,size,norm_scale hx,mul_comm,← dist_eq_norm,add_assoc,rad_add] at hu
    have hw := le_of_mul_le_mul_left hu (rad_pos _)
    have z := four_dist (by omega : 0 < d)
    rw [pow_zero,Nat.sub_zero] at z
    rw [z,rad_decreasing.le_iff_le] at hw
    have z' : 3^m ∣ d := (padicValNat_dvd_iff m d).mpr (.inr (by omega))
    rw [Nat.modEq_iff_dvd' h.le,hd]
    exact Nat.mul_dvd_mul_left 2 z'
  rcases lt_trichotomy e f with h|h|h
  · exact aux h he hf eq
  · rw [h]
  exact (aux h hf he eq.symm).symm

theorem agrees (hx : x ≠ 0) (he : Clean (atTime x e)) (hf : Clean (atTime x f))
    (a : Clean (atTime x (e+s))) (b : Clean (atTime x (f+s)))
    (hi : dist (atTime x e) (atTime x f) = rad i) :
    trit (atTime x e) i = trit (atTime x (e+s)) i := by
  have es := Orbit.even hx he a
  by_cases hs : s=0
  · rw [hs,Nat.add_zero]
  let U := powerForm (s/2)
  let X := {y : Z3 | Clean y ∧ Clean (U y)}
  have w : Works identityForm X := by
    intro y hy
    simpa only [Form.atPoint,identityForm,one_mul,add_zero] using (hy.1 : Clean y)
  have u : Works U X := fun _ hy => hy.2
  have h : 0 < s/2 := by omega
  have g : Gap identityForm U (1+padicValNat 3 (s/2)) := by
    simpa only [Gap,identityForm,U,powerForm,pow_zero,Nat.sub_zero] using four_dist h
  have q := forced_equal w u (by omega) g (x:=atTime x e) (z:=atTime x f)
    ⟨he,Prescribed.to_form hx he a⟩ ⟨hf,Prescribed.to_form hx hf b⟩ hi
  rw [show e+s=e+2*(s/2) by omega,step4]
  simpa only [Form.atPoint,identityForm,U,powerForm,one_mul,add_zero] using q

theorem corner (hx : x ≠ 0) (he : Clean (atTime x e)) (hf : Clean (atTime x f))
    (a : Clean (atTime x (e+s))) (b : Clean (atTime x (f+s)))
    (c : Clean (atTime x (e+t))) (d : Clean (atTime x (f+t)))
    (eq : pre (atTime x (e+s)) m = pre (atTime x (f+t)) m) :
    pre (atTime x e) m = pre (atTime x f) m := by
  by_contra ne
  obtain ⟨k,hk⟩ := level (show atTime x e ≠ atTime x f from fun h => ne (congrArg (fun u => pre u m) h))
  have q : k < m := by rw [pre_eq,hk,rad_decreasing.le_iff_le] at ne;omega
  apply (split_iff hk.le).mp hk
  exact (agrees hx he hf a b hk).trans ((trit_eq ((pre_eq.mp eq).trans_lt
    (rad_decreasing q))).trans (agrees hx hf he d c ((dist_comm _ _).trans hk)).symm)

theorem rectangle (hx : x ≠ 0) (he : Clean (atTime x e)) (hf : Clean (atTime x f))
    (a : Clean (atTime x (e+s))) (b : Clean (atTime x (f+s)))
    (c : Clean (atTime x (e+t))) (d : Clean (atTime x (f+t)))
    (eq : pre (atTime x (e+s)) (x.valuation.toNat+1+m) =
      pre (atTime x (f+t)) (x.valuation.toNat+1+m)) :
    e ≡ f [MOD 2*3^m] ∧ s ≡ t [MOD 2*3^m] := by
  have p := same_time hx he hf (corner hx he hf a b c d eq)
  exact ⟨p,p.add_left_cancel (same_time hx a d eq)⟩

end TritCantor.Residues
