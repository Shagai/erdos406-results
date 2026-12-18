import Cantor.Paired

/-! Five local factors. The two intermediate offsets a and b are the
short gap and the complementary delay, in either order. -/
noncomputable section
namespace TritCantor.Paired
open Finset


def A (x : Bool) : ℕ := if x then 1000 else 702
def B (x : Bool) : ℕ := if x then 1000 else 800
def C (x : Bool) : ℕ := if x then 1000 else 838
def D (x y : Bool) : ℕ := if x || y then 1000 else 877

def E (x y : Bool) : ℕ := if x || y then 1000 else 955

def old (c x y : Bool) := A c * B x * C y * D c x * E c y
def next (p q z : Bool) := A p * B q * C z * D q z * E p z

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem single : ∀ c x y p q z : Bool, (p = true → x = true) →
    (q = true → y = true) → 250 * next p q z ≤ 357 * old c x y := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem double : ∀ x y p q z u v w : Bool, (p = true → x = true) →
    (q = true → y = true) → (u = true → x = true) → (v = true → y = true) →
    (z = true → w ≠ true) →
    (((p = true → u ≠ true) ∧ (z = true → v ≠ true) ∧ (w = true → q ≠ true)) ∨
     ((q = true → v ≠ true) ∧ (z = true → u ≠ true) ∧ (w = true → p ≠ true))) →
    250 * (next p q z + next u v w) ≤ 357 * old true x y := by
  intro x y
  cases x <;> cases y <;> decide

abbrev Scorer := Finset Z3 → ℕ → ℕ
def increasing (g : Scorer) : Prop :=
  ∀ (T S : Finset Z3) (i : ℕ), T ⊆ S → g T i ≤ g S i
def valid (g : Scorer) : Prop := increasing g ∧ ∀ S i, 1 ≤ g S i ∧ g S i ≤ 1000
def aScore (S : Finset Z3) (i : ℕ) := A (live S i)
def bScore (S : Finset Z3) (i : ℕ) := B (live S i)
def cScore (S : Finset Z3) (i : ℕ) := C (live S i)
def dScore (a : ℕ) (S : Finset Z3) (i : ℕ) := D (live S i) (live S (i+a))

def eScore (b : ℕ) (S : Finset Z3) (i : ℕ) := E (live S i) (live S (i+b))

theorem mono_one {V : Bool → ℕ} (hv : V false ≤ V true)
    (hl : 1 ≤ V false) (hu : V true ≤ 1000) :
    valid (fun S i => V (live S i)) := by
  constructor
  · intro T S i ht
    change V (live T i) ≤ V (live S i)
    cases e : live T i with
    | false => cases live S i <;> first | exact le_rfl | exact hv
    | true => rw [available ht e]
  · intro S i
    change 1 ≤ V (live S i) ∧ V (live S i) ≤ 1000
    cases live S i <;> omega

theorem goodA : valid aScore := mono_one (V:=A) (by decide) (by decide) (by decide)
theorem goodB : valid bScore := mono_one (V:=B) (by decide) (by decide) (by decide)
theorem goodC : valid cScore := mono_one (V:=C) (by decide) (by decide) (by decide)

theorem goodD (a) : valid (dScore a) := by
  constructor
  · intro T S i ht
    have H : ∀ x y z w : Bool, (x = true → z = true) → (y = true → w = true) →
        D x y ≤ D z w := by decide
    exact H _ _ _ _ (available ht) (available ht)
  · intro S i
    exact (by decide : ∀ x y : Bool, 1 ≤ D x y ∧ D x y ≤ 1000) _ _

theorem goodE (a) : valid (eScore a) := by
  constructor
  · intro T S i ht
    have H : ∀ x y z w : Bool, (x = true → z = true) → (y = true → w = true) →
        E x y ≤ E z w := by decide
    exact H _ _ _ _ (available ht) (available ht)
  · intro S i
    exact (by decide : ∀ x y : Bool, 1 ≤ E x y ∧ E x y ≤ 1000) _ _

noncomputable def seg (g : Scorer) (S : Finset Z3) (i n : ℕ) :=
  ∏ j ∈ range n, (g S (i+j) : ℝ)

variable {g : Scorer} {S T : Finset Z3} {a b i n : ℕ}

theorem left_end (hn : 0 < n) : seg g S i n = seg g S (i+1) (n-1) * g S i := by
  cases n with
  | zero => omega
  | succ n =>
    rw [seg,seg,prod_range_succ',Nat.succ_sub_one,Nat.add_zero]
    congr 1
    apply prod_congr rfl
    intro j _
    rw [show i + (j+1) = i+1+j by omega]

theorem right_end (hn : 0 < n) : seg g S (i+1) n = seg g S (i+1) (n-1) * g S (i+n) := by
  cases n with
  | zero => omega
  | succ n => simp only [seg,prod_range_succ,Nat.succ_sub_one,show i+1+n=i+n.succ by omega]

theorem seg_pos (g : Scorer) (S i n) : 0 ≤ seg g S i n :=
  prod_nonneg fun _ _ => Nat.cast_nonneg _

theorem seg_mono (hv : valid g) (h : T ⊆ S) (i n) : seg g T i n ≤ seg g S i n :=
  prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_le.mpr (hv.1 _ _ _ h))

theorem seg_bound (hv : valid g) (S i n) : 1 ≤ seg g S i n ∧ seg g S i n ≤ 1000^n := by
  constructor
  · have h : (∏ _j ∈ range n, (1:ℝ)) ≤ seg g S i n :=
      prod_le_prod (fun _ _ => zero_le_one) (fun _ _ => by exact_mod_cast (hv.2 S _).1)
    simpa using h
  · have h : seg g S i n ≤ (∏ _j ∈ range n, (1000:ℝ)) :=
      prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun _ _ => by exact_mod_cast (hv.2 S _).2)
    simpa using h

def weight (a b : ℕ) (S : Finset Z3) (i : ℕ) :=
  seg aScore S i a * seg bScore S (i+a) (b-a) * seg cScore S (i+b) a * seg (dScore a) S i b *
    seg (eScore b) S i a

def rest (a b : ℕ) (S : Finset Z3) (i : ℕ) :=
  seg aScore S (i+1) (a-1) * seg bScore S (i+a+1) (b-a-1) *
    seg cScore S (i+b+1) (a-1) * seg (dScore a) S (i+1) (b-1) *
    seg (eScore b) S (i+1) (a-1)

theorem start (ha : 0 < a) (hb : a < b) (S i) :
    weight a b S i = rest a b S i * old (live S i) (live S (i+a)) (live S (i+b)) := by
  unfold weight
  rw [left_end ha,left_end (show 0 < b-a by omega),left_end (g:=cScore) ha,
    left_end (g:=dScore a) (show 0 < b by omega), left_end (g:=eScore b) ha]
  unfold rest old aScore bScore cScore dScore eScore
  push_cast
  ring

theorem finish (ha : 0 < a) (hb : a < b) (S i) :
    weight a b S (i+1) = rest a b S i *
      next (live S (i+a)) (live S (i+b)) (live S (i+(a+b))) := by
  unfold weight
  rw [show i+1+a=i+a+1 by omega,show i+1+b=i+b+1 by omega,
    right_end ha,right_end (g:=bScore) (show 0 < b-a by omega), right_end (g:=cScore) ha,
    right_end (g:=dScore a) (show 0 < b by omega), right_end (g:=eScore b) ha]
  unfold rest next aScore bScore cScore dScore eScore
  rw [show i+a+(b-a)=i+b by omega,show i+b+a=i+(a+b) by omega,show i+a+b=i+(a+b) by omega]
  push_cast
  ring

theorem rest_pos (a b S i) : 0 ≤ rest a b S i :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (seg_pos _ _ _ _) (seg_pos _ _ _ _))
    (seg_pos _ _ _ _)) (seg_pos _ _ _ _)) (seg_pos _ _ _ _)

theorem rest_mono (h : T ⊆ S) (a b i) : rest a b T i ≤ rest a b S i := by
  have h1 := seg_mono goodA h (i+1) (a-1)
  have h2 := seg_mono goodB h (i+a+1) (b-a-1)
  have h3 := seg_mono goodC h (i+b+1) (a-1)
  have h4 := seg_mono (goodD a) h (i+1) (b-1)
  have h5 := seg_mono (goodE b) h (i+1) (a-1)
  refine mul_le_mul ?_ h5 (seg_pos _ _ _ _) (mul_nonneg (mul_nonneg (mul_nonneg
    (seg_pos _ _ _ _) (seg_pos _ _ _ _)) (seg_pos _ _ _ _)) (seg_pos _ _ _ _))
  exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (seg_pos _ _ _ _) (seg_pos _ _ _ _)) h3
    (seg_pos _ _ _ _) (mul_nonneg (seg_pos _ _ _ _) (seg_pos _ _ _ _))) h4 (seg_pos _ _ _ _)
    (mul_nonneg (mul_nonneg (seg_pos _ _ _ _) (seg_pos _ _ _ _)) (seg_pos _ _ _ _))

theorem bounds (a b S i) :
    1 ≤ weight a b S i ∧ weight a b S i ≤ (1000:ℝ)^a*1000^(b-a)*1000^a*1000^b*1000^a := by
  obtain ⟨p,q⟩ := seg_bound goodA S i a
  obtain ⟨l,r⟩ := seg_bound goodB S (i+a) (b-a)
  obtain ⟨u,v⟩ := seg_bound goodC S (i+b) a
  obtain ⟨m,n⟩ := seg_bound (goodD a) S i b
  obtain ⟨j,k⟩ := seg_bound (goodE b) S i a
  unfold weight
  refine ⟨one_le_mul_of_one_le_of_one_le ?_ j, mul_le_mul ?_ k (seg_pos _ _ _ _) (by positivity)⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le p l) u) m
  · exact mul_le_mul (mul_le_mul (mul_le_mul q r (seg_pos _ _ _ _) (by positivity)) v
      (seg_pos _ _ _ _) (by positivity)) n (seg_pos _ _ _ _) (by positivity)

end TritCantor.Paired
