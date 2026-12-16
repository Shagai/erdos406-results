import Manuscript.Order

/-!
Section 3, method B. Derive the three base-M words in natural arithmetic.
Retain both the middle-word carry and the quotient of the slope product.
This proof concerns the formulas, independently of the C++ implementation.
-/
namespace LocalBounds.Manuscript
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + n

theorem twice_tri (n : Nat) : 2*tri n+n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri,Nat.mul_add]
    grind

theorem tri_eq (n : Nat) : tri n = n*(n-1)/2 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [Nat.add_sub_cancel]
    have h := twice_tri (n+1)
    rw [Nat.mul_add _ n 1,Nat.mul_one] at h
    omega

theorem tri_odd (m : Nat) : tri (2*m+1) = (2*m+1)*m := by
  rw [tri_eq,Nat.add_sub_cancel,Nat.mul_left_comm,Nat.mul_div_cancel_left _ (by decide)]

def word (M a b c : Nat) := a + M*b + M^2*c

theorem drop_top (M x z : Nat) : Cong (M^3) (x+M^3*z) x := Nat.add_mul_mod_self_left ..

theorem word_mul (M a b c l h : Nat) :
    Cong (M^3) (word M a b c * word M 1 l h)
      (word M a (b+a*l) (c+b*l+a*h)) := by
  rw [show word M a b c * word M 1 l h =
    word M a (b+a*l) (c+b*l+a*h)+M^3*(b*h+c*l+M*c*h) by unfold word; grind]
  exact drop_top ..

theorem word_pow (M l h r : Nat) :
    Cong (M^3) ((word M 1 l h)^r) (word M 1 (r*l) (r*h+tri r*l^2)) := by
  induction r with
  | zero => simp [word,tri,Cong]
  | succ r ih =>
    rw [Nat.pow_succ (word M 1 l h),tri]
    refine (Cong.mul ih (show Cong (M^3) (word M 1 l h) (word M 1 l h) from rfl)).trans ?_
    refine (word_mul ..).trans ?_
    rw [show r*l+1*l = (r+1)*l by grind,
      show r*h+tri r*l^2 + r*l*l + 1*h = (r+1)*h+(tri r+r)*l^2 by grind]

theorem high_stride {M : Nat} (odd : ∃ k, M=2*k+1) (l h : Nat) :
    Cong (M^3) ((word M 1 l h)^M) (word M 1 0 l) := by
  obtain ⟨k,hk⟩ := odd
  refine (word_pow ..).trans ?_
  have ht : tri M=M*k := by rw [hk,tri_odd]
  rw [ht,show word M 1 (M*l) (M*h+M*k*l^2) = word M 1 0 l + M^3*(h+k*l^2) by
    unfold word; grind]
  exact drop_top ..

theorem word_extend {G M l h : Nat} (odd : ∃ k, M=2*k+1)
    (rep : Cong (M^3) G (word M 1 l h)) (r s : Nat) :
    Cong (M^3) (G^(r+M*s)) (word M 1 (r*l) (r*h+tri r*l^2+s*l)) := by
  have initial := (Cong.pow rep r).trans (word_pow M l h r)
  have step := (Cong.pow rep M).trans (high_stride odd l h)
  have high := (Cong.pow step s).trans (word_pow M 0 l s)
  rw [Nat.pow_add,Nat.pow_mul]
  refine (Cong.mul initial high).trans ((word_mul ..).trans ?_)
  simp only [Nat.mul_zero,Nat.add_zero,Nat.one_mul,Nat.pow_two]

theorem normalize (M a b c r l : Nat) :
    word M a (b+a*(r*l)) c =
      word M a ((b+r*(a*l%M))%M) (c+(b+r*(a*l%M))/M+r*(a*l/M)) := by
  let w := a*l%M
  let t := a*l/M
  have pit : w+M*t=a*l := Nat.mod_add_div ..
  have carry := Nat.mod_add_div (b+r*w) M
  change word M a (b+a*(r*l)) c = word M a ((b+r*w)%M) (c+(b+r*w)/M+r*t)
  rw [show b+a*(r*l) = (b+r*w)%M + M*((b+r*w)/M) + M*r*t by
        rw [carry,show a*(r*l) = r*(a*l) by grind, ← pit]
        grind]
  unfold word
  grind

theorem words_read {a b c x M : Nat} (ha : a < M) (hb : b < M)
    (hx : Cong (M^3) x (word M a b c)) :
    x%M = a ∧ x/M%M = b ∧ x/M^2%M = c%M := by
  have pos : 0 < M := by omega
  have hm : a+M*b < M^2 := by
    rw [Nat.pow_two]
    have le := Nat.mul_le_mul_left M hb
    rw [Nat.mul_succ] at le
    omega
  have base := Cong.down hx (Nat.pow_dvd_pow M (by decide : 2 ≤ 3))
  unfold Cong at base
  rw [word, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm] at base
  have low := congrArg (· % M) base
  have mid := congrArg (· / M) base
  dsimp only at low mid
  rw [Nat.pow_two,Nat.mod_mul_right_mod,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha] at low
  rw [Nat.pow_two,Nat.mod_mul_right_div_self,Nat.add_mul_div_left _ _ pos,
    Nat.div_eq_of_lt ha,Nat.zero_add] at mid
  have hi := congrArg (· / M^2) hx
  dsimp only at hi
  rw [Nat.pow_succ M 2, word,Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
    Nat.add_mul_div_left _ _ (Nat.pow_pos pos),Nat.div_eq_of_lt hm,Nat.zero_add] at hi
  exact ⟨low,mid,hi⟩

/-- For M odd, the three words are unchanged low digits, the affine
middle word, and the top word in Section 3 including both carries. -/
theorem method_b {M V G a b c l h : Nat} (odd : ∃ k, M=2*k+1)
    (ha : a < M) (hv : Cong (M^3) V (word M a b c))
    (hg : Cong (M^3) G (word M 1 l h)) (r s : Nat) :
    let w := a*l % M
    let q := (b+r*w)/M
    let X := V*G^(r+M*s)
    X%M = a ∧ X/M%M = (b+r*w)%M ∧
      X/M^2%M = (c+q+r*(a*l/M+b*l+a*h)+tri r*w*l+s*w)%M := by
  let w := a*l%M
  let q := (b+r*w)/M
  have eq := (Cong.mul hv (word_extend odd hg r s)).trans (word_mul ..)
  rw [normalize] at eq
  obtain ⟨lo,mid,hi⟩ := words_read ha (Nat.mod_lt _ (by omega)) eq
  refine ⟨lo,mid,hi.trans ?_⟩
  let t := a*l/M
  have eq' : w+M*t = a*l := Nat.mod_add_div ..
  have form :
      c+b*(r*l)+a*(r*h+tri r*l^2+s*l)+q+r*t =
      c+q+r*(t+b*l+a*h)+tri r*w*l+s*w+M*(tri r*t*l+s*t) := by
    calc
      _ = c+q+r*(t+b*l+a*h)+tri r*(a*l)*l+s*(a*l) := by grind
      _ = _ := by rw [← eq']; grind
  exact (congrArg (· % M) form).trans (Nat.add_mul_mod_self_left ..)

/-- The actual block size in the two traversals. -/
abbrev block := 3^19

theorem block_odd : ∃ k, block=2*k+1 := ⟨581130733,by decide⟩

theorem block_digits {V a b c : Nat} (ha : a < block) (hb : b < block) (hc : c < block)
    (hv : Cong (3^57) V (word block a b c)) :
    V%block = a ∧ V/block%block = b ∧ V/block^2%block = c := by
  have eq : block^3 = (3:Nat)^57 := by decide
  have rep := words_read ha hb (show Cong (block^3) V (word block a b c) from eq.symm ▸ hv)
  rwa [Nat.mod_eq_of_lt hc] at rep

theorem exponent_word {V G a b c l h : Nat} (ha : a < block)
    (hv : Cong (3^57) V (word block a b c))
    (hg : Cong (3^57) G (word block 1 l h)) (r s : Nat) :
    let w := a*l % block
    let q := (b+r*w)/block
    let X := V*G^(r+block*s)
    X%block = a ∧ X/block%block = (b+r*w)%block ∧
      X/block^2%block = (c+q+r*(a*l/block+b*l+a*h)+tri r*w*l+s*w)%block :=
  method_b block_odd ha hv hg r s

theorem period_slope (k : Nat) (hk : k ≤ 18) :
    4^(3^(18-k)*3^k) / block % 3 = 1 := by
  rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  obtain ⟨v,hv,p⟩ := period_expansion 18
  rw [p]
  change (1+block*v)/block % 3 = 1
  rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (by decide),
    Nat.zero_add,hv]

theorem word_decomposition (M x : Nat) :
    Cong (M^3) x (word M (x%M) (x/M%M) (x/M^2%M)) := by
  have eq : x%M^3 = word M (x%M) (x/M%M) (x/M^2%M) := by
    rw [Nat.pow_succ M 2,Nat.mod_mul,Nat.pow_two,Nat.mod_mul,word,Nat.pow_two]
  rw [← eq]
  exact (Nat.mod_mod ..).symm

theorem period_low (k : Nat) (hk : k ≤ 18) :
    4^(3^(18-k)*3^k) % block = 1 := by
  rw [← Nat.pow_add,Nat.sub_add_cancel hk]
  obtain ⟨v,_,p⟩ := period_expansion 18
  rw [p,Nat.add_mul_mod_self_left]

theorem exponent_index (k p j r s : Nat) :
    4^((j+3^(18-k)*(r+block*s))*3^k+p) =
    4^(j*3^k+p) * (4^(3^(18-k)*3^k))^(r+block*s) := by
  rw [← Nat.pow_mul, ← Nat.pow_add]
  congr 1
  grind

/-- Method B specialized to the actual exponent, for either period.
Here k = K-1, j is the root index, and p is the position within the
period and its overlap. No assumption about the output of a program. -/
theorem exponent_digits (k p j r s : Nat) (hk : k ≤ 18) :
    let V := 4^(j*3^k+p)
    let G := 4^(3^(18-k)*3^k)
    let a := V%block
    let b := V/block%block
    let c := V/block^2%block
    let l := G/block%block
    let h := G/block^2%block
    let w := a*l%block
    let X := 4^((j+3^(18-k)*(r+block*s))*3^k+p)
    l%3 = 1 ∧ w%3 = 1 ∧
      X%block = a ∧ X/block%block = (b+r*w)%block ∧
      X/block^2%block =
       (c+(b+r*w)/block+r*(a*l/block+b*l+a*h)+r*(r-1)/2*w*l+s*w)%block := by
  let V := 4^(j*3^k+p)
  let G := 4^(3^(18-k)*3^k)
  have low : G%block=1 := period_low k hk
  have hG := word_decomposition block G
  rw [low] at hG
  have dv : 3 ∣ block := by decide
  have slope : G/block%block%3 = 1 :=
    (Nat.mod_mod_of_dvd _ dv).trans (period_slope k hk)
  have wone : (V%block * (G/block%block))%block%3=1 := by
    rw [Nat.mod_mod_of_dvd _ dv,Nat.mul_mod,Nat.mod_mod_of_dvd _ dv,
      slope,pow4_unit]
  have result := method_b block_odd (Nat.mod_lt V (by decide))
    (word_decomposition block V) hG r s
  dsimp only
  rw [exponent_index, ← tri_eq]
  exact ⟨slope,wone,result⟩

end LocalBounds.Manuscript
