import Spacing

/- Direct digit obstruction for Theorem N. No time table is imported.
   Test the six products directly, using the shared input at every lift. -/
noncomputable section
open TritCantor TritCantor.Orbit TritCantor.Blocks
namespace Boundary

theorem modular {k a m : ℕ} (small : a < 2^k)
    (h : m ≡ Spacing.power (3^42) k 2 a 1 [MOD 3^42]) :
    m ≡ 2^a [MOD 3^42] := by
  have u := Spacing.power_spec (3^42) k 2 a 1 small
  rw [one_mul] at u
  exact h.trans u

theorem periodic {p g d m : ℕ} (hp : 1 ≡ 2^p [MOD 3^42])
    (hg : m ≡ 2^g [MOD 3^42]) (hm : d % p = g) :
    m ≡ 2^d [MOD 3^42] := by
  have h := Nat.mod_add_div d p
  rw [hm] at h
  have mul := hg.mul (hp.pow (d/p))
  rw [one_pow,mul_one,← pow_mul,← pow_add,h] at mul
  exact mul

theorem power_mod {d : ℕ} (hd : d ≡ 158750992638 [MOD 2*3^41]) :
    15911259063453425035 ≡ 2^d [MOD 3^42] := by
  exact periodic (p:=2*3^41) (g:=158750992638)
    (modular (k:=68) (by decide) (by decide))
    (modular (k:=38) (by decide) (by decide)) (Eq.trans hd (by decide))

noncomputable def clears (m i a : ℕ) : Bool :=
  decide (m*a % 3^(i+1) / 3^i ≤ 1)

theorem clears_of_clean {y : Z3} {b m : ℕ} (hb : m ≡ b [MOD 3^42])
    (hc : Clean ((b : Z3)*y)) {i : ℕ} (hi : i < 42) :
    clears m i (pre y (i+1)) = true := by
  have u := hc i
  rw [trit,pre,map_mul,map_natCast,ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod] at u
  have e := (Nat.ModEq.of_dvd (pow_dvd_pow 3 hi) hb).mul_right (pre y (i+1))
  unfold Nat.ModEq at e
  rw [clears,decide_eq_true_eq,e]
  exact u

noncomputable def ok (i a : ℕ) : Bool :=
  let m := 15911259063453425035
  clears 4 i a && clears 256 i a && clears m i a &&
    clears (4*m) i a && clears (256*m) i a

theorem ok_of_pair {y : Z3} {d : ℕ} (hd : d ≡ 158750992638 [MOD 2*3^41])
    (hy : y ∈ X) (hz : (2:Z3)^d*y ∈ X) {i : ℕ} (hi : i < 42) :
    ok i (pre y (i+1)) = true := by
  have m := power_mod hd
  simp only [ok,Bool.and_eq_true]
  refine ⟨⟨⟨⟨clears_of_clean (Nat.ModEq.refl 4) ?_ hi,
    clears_of_clean (Nat.ModEq.refl 256) ?_ hi⟩,clears_of_clean m ?_ hi⟩,
    clears_of_clean (m.mul_left 4) ?_ hi⟩,clears_of_clean (m.mul_left 256) ?_ hi⟩
  · simpa only [Nat.cast_ofNat] using hy.2.1
  · simpa only [Nat.cast_ofNat] using hy.2.2
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz.1
  · simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using hz.2.1
  · simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using hz.2.2

noncomputable def live : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1,i,a =>
    (ok i a && live k (i+1) a) ||
    (ok i (3^i+a) && live k (i+1) (3^i+a))

theorem survives {y : Z3} {d : ℕ} (hd : d ≡ 158750992638 [MOD 2*3^41])
    (hy : y ∈ X) (hz : (2:Z3)^d*y ∈ X) {k i : ℕ} (h : i+k ≤ 42) :
    live k i (pre y i) = true := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have good := ok_of_pair hd hy hz (i:=i) (by omega)
    have next := ih (i:=i+1) (by omega)
    rw [live,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true]
    have ht := hy.1 i
    rcases (show trit y i = 0 ∨ trit y i = 1 by omega) with a|a
    · left
      simpa only [pre_succ y i,a,mul_zero,zero_add] using And.intro good next
    · right
      simpa only [pre_succ y i,a,mul_one] using And.intro good next

set_option maxHeartbeats 0 in
theorem last : live 35 6 1 = true ∧ live 36 6 1 = false := by decide

theorem cannot (x : ℤ_[3]) (hx : x ≠ 0) (e d : ℕ)
    (hd : d ≡ 158750992638 [MOD 2*3^41])
    (h : Clean (2^e*x) ∧ Clean (2^(e+2)*x) ∧ Clean (2^(e+8)*x)) :
    ¬ (Clean (2^(e+d)*x) ∧ Clean (2^(e+d+2)*x) ∧ Clean (2^(e+d+8)*x)) := by
  intro h'
  obtain ⟨y,hy,py,eq⟩ := Spacing.strip hx ((visit x e).mpr h)
  obtain ⟨z,hz,_,eq'⟩ := Spacing.strip hx ((visit x (e+d)).mpr h')
  have yz : z = 2^d*y := by
    apply mul_left_cancel₀ (pow_ne_zero x.valuation.toNat (by norm_num : (3:Z3) ≠ 0))
    rw [← eq',show atTime x (e+d)=2^d*atTime x e by unfold atTime; rw [pow_add]; ring,eq]
    ring
  rw [yz] at hz
  have u := survives hd hy hz (k:=36) (i:=6) (by decide)
  rw [py,last.2] at u
  contradiction

end Boundary
#print axioms Boundary.cannot
