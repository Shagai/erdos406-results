import Cantor.Templates

/-! A necessary slope ratio in the isolation theorem is
impossible for three distinct powers of four. -/
namespace TritCantor

def sep (x y : ℕ) : ℕ := x-y+(y-x)

theorem sep_symm (x y : ℕ) : sep x y = sep y x := by
  rw [sep,sep,Nat.add_comm]

theorem sep_ordered {x y : ℕ} (h : y ≤ x) : sep x y = x-y := by
  unfold sep; omega

theorem val_sep {a c : ℕ} (h : a ≠ c) : padicValNat 2 (sep (4^a) (4^c)) = 2 * min a c := by
  have aux (i j : ℕ) (hij : i < j) :
      padicValNat 2 (sep (4^j) (4^i)) = 2*i := by
    have he : sep (4^j) (4^i) = (4^(j-i)-1)*4^i := by
      rw [sep_ordered (Nat.pow_le_pow_right (by decide : 0 < 4) hij.le),
        Nat.sub_mul, Nat.pow_sub_mul_pow _ hij.le, one_mul]
    have hp : 1 < 4^(j-i) := Nat.one_lt_pow (by omega) (by decide)
    have hn : ¬ 2 ∣ 4^(j-i)-1 := by
      have hd : 2 ∣ 4^(j-i) := dvd_trans (by decide : 2 ∣ 4) (dvd_pow_self _ (by omega))
      omega
    rw [he,padicValNat.mul (by omega) (by positivity),padicValNat.eq_zero_of_not_dvd hn,
      zero_add,show (4:ℕ) = 2^2 by rfl, ← pow_mul,padicValNat.pow _ (by decide),
      padicValNat.self (by decide),mul_one]
  rcases lt_or_gt_of_ne h with l|l
  · rw [min_eq_left l.le,sep_symm]
    exact aux _ _ l
  rw [min_eq_right l.le]
  exact aux _ _ l

theorem no_quotient {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) :
    4^m-1 ≠ 3^k * (4^n-1) := by
  intro he
  have hn' : 1 < (4:ℕ)^n := Nat.one_lt_pow hn.ne' (by decide)
  have hm' : 1 < (4:ℕ)^m := Nat.one_lt_pow hm.ne' (by decide)
  have hk' : 1 < (3:ℕ)^k := Nat.one_lt_pow hk.ne' (by decide)
  have hmn : n < m := by
    have := Nat.mul_lt_mul_of_pos_right hk' (show 0 < 4^n-1 by omega)
    rw [one_mul,← he] at this
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 4)).mp (by omega)
  have hm3 : 3^k ≤ m := by
    have v := padicValNat.pow_sub_pow (x:=4) (y:=1) (p:=3)
      (by exact ⟨1,rfl⟩) (by decide) (by decide) (by decide) hm.ne'
    have u := padicValNat.pow_sub_pow (x:=4) (y:=1) (p:=3)
      (by exact ⟨1,rfl⟩) (by decide) (by decide) (by decide) hn.ne'
    rw [one_pow] at u
    rw [one_pow,he,padicValNat.mul (by positivity) (by omega), u,
      padicValNat.pow _ (by decide),padicValNat.self (by decide)] at v
    exact Nat.le_of_dvd hm ((padicValNat_dvd_iff k m).mpr (Or.inr (by omega)))
  have split : 4^m-1 = 4^(m-n)*(4^n-1) + (4^(m-n)-1) := by
    have := Nat.one_lt_pow (show m-n ≠ 0 by omega) (by decide : 1 < 4)
    have h := Nat.pow_sub_mul_pow 4 hmn.le
    have hle : 4^(m-n) ≤ 4^m := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.mul_sub, h,mul_one]
    omega
  have hd : 4^n-1 ∣ 4^(m-n)-1 := by
    apply (Nat.dvd_add_iff_right (dvd_mul_left (4^n-1) (4^(m-n)))).mpr
    rw [← split,he]
    exact dvd_mul_left _ _
  have hp := Nat.one_lt_pow (show m-n ≠ 0 by omega) (by decide : 1 < 4)
  have hle := Nat.le_of_dvd (by omega) hd
  have hlen : n ≤ m-n := by
    by_contra! l
    have := Nat.pow_lt_pow_right (by decide : 1 < 4) l
    omega
  have hu : m < 4^(m-n) := by
    rw [show (4:ℕ) = 2^2 by rfl,← pow_mul]
    exact (Nat.lt_two_pow m).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have := Nat.mul_lt_mul_of_pos_right (hm3.trans_lt hu) (show 0 < 4^n-1 by omega)
  omega

theorem power_ratio {a b c k : ℕ} (ac : a ≠ c) (bc : b ≠ c)
    (ab : a ≠ b) (hk : 0 < k) : sep (4^b) (4^c) ≠ 3^k * sep (4^a) (4^c) := by
  intro he
  have hn : sep (4^a) (4^c) ≠ 0 := by
    unfold sep
    rcases lt_or_gt_of_ne ac with h|h <;>
      have := Nat.pow_lt_pow_right (by decide : 1 < 4) h <;> omega
  have v := val_sep bc
  rw [he,padicValNat.mul (by positivity) hn, val_sep ac,
    padicValNat.pow _ (by decide),padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)] at v
  have ha : c < a := by omega
  have hb : c < b := by omega
  have e (i : ℕ) (hi : c < i) : sep (4^i) (4^c) = 4^c * (4^(i-c)-1) := by
    rw [sep_ordered (Nat.pow_le_pow_right (by decide : 0 < 4) hi.le),
      Nat.mul_sub,mul_one,Nat.mul_comm _ (4^(i-c)),Nat.pow_sub_mul_pow _ hi.le]
  rw [e a ha,e b hb,mul_left_comm (3^k)] at he
  exact no_quotient (by omega : 0 < b-c) (by omega : 0 < a-c) hk
    (Nat.eq_of_mul_eq_mul_left (by positivity) he)

end TritCantor
