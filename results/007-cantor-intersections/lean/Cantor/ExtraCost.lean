import Cantor.FourSharp

/-! A finite causal weight for forbidden distances r, 2r and any third distance.
The extra two tests are observations. They need not be forbidden distances. -/
noncomputable section
namespace TritCantor.Extra
open Finset Erdos406Lab.Pressure

def L : ℝ := 357/250
def P (m : Bool) : ℝ := if m then 11/10 else 27/25
def Q (m : Bool) : ℝ := if m then 11/10 else 28/25
def U (m : Bool) : ℝ := if m then 11/10 else 1
def bit (z : ℝ) (a : Bool) : ℝ := if a then z else 1

theorem bpos {z : ℝ} (hz : 0 < z) (a) : 0 < bit z a := by
  cases a <;> simp [bit,hz]

theorem lpos : 0 < L := by norm_num [L]
theorem ppos (m) : 0 < P m := by cases m <;> norm_num [P]
theorem qpos (m) : 0 < Q m := by cases m <;> norm_num [Q]
theorem upos (m) : 0 < U m := by cases m <;> norm_num [U]

def raw (m a b c p q y : Bool) : ℝ :=
  (bit L a * bit L b * bit L c / bit L y ^ 3) *
  (bit L (y && p) * bit L (y && q) / (bit L (c && a) * bit L (c && b))) *
  (bit (P m) y / bit (P m) p) * (bit (Q m) y / bit (Q m) q) *
  (bit (Q m) (a && q) / bit (Q m) (y && p)) *
  (bit (U m) (a && p) / bit (U m) (y && q))

def bad (m a b c p q y : Bool) : Bool :=
  (a && b) || (!m && p && q) || (y && (a || b || c))

def cost (m a b c p q y : Bool) : ℝ :=
  if bad m a b c p q y then 0 else raw m a b c p q y

theorem nonneg (m a b c p q y) : 0 ≤ cost m a b c p q y := by
  unfold cost
  split
  · exact le_rfl
  unfold raw
  repeat' first | apply mul_nonneg | apply div_nonneg | apply pow_nonneg | apply inv_nonneg.mpr
  all_goals exact (bpos (by first | exact lpos | apply ppos | apply qpos | apply upos) _).le

set_option maxHeartbeats 0 in
theorem fork (m a b c p q : Bool) :
    cost m a b c p q false + cost m a b c p q true ≤ L := by
  cases m <;> cases a <;> cases b <;> cases c <;> cases p <;> cases q <;>
    norm_num [cost,bad,raw,bit,P,Q,L,U]

/-- All lags are strictly positive. s is twice r. -/
structure Plan where
  r : ℤ
  s : ℤ
  k : ℤ
  u : ℤ
  v : ℤ
  m : Bool
  hr : 0 < r
  hs : r+r=s
  hk : 0 < k
  hu : 0 < u
  hv : 0 < v
  pairs : (|k-r| = u ∧ |k-s| = v) ∨ (|k-r| = v ∧ |k-s| = u)
  near : |v-r| = u
  middle : m = true → |u-r| = v
  outer : m = false → v-u = r

def hit (A : Finset ℤ) (i d : ℤ) : Bool := decide (i - d ∈ A)

def W (h : Plan) (A : Finset ℤ) (i : ℤ) :=
  cost h.m (hit A i h.r) (hit A i h.s) (hit A i h.k) (hit A i h.u) (hit A i h.v)
    (hit A i 0)

theorem hit_insert {i j d : ℤ} (h : i-d < j) (A : Finset ℤ) :
    hit (insert j A) i d = hit A i d := by simp [hit,h.ne]

theorem past (h : Plan) (A : Finset ℤ) (i j : ℕ) (hi : i < j) :
    W h (insert (j : ℤ) A) i = W h A i := by
  have := h.hr
  have := h.hs
  have := h.hk
  have := h.hu
  have := h.hv
  unfold W
  repeat' rw [hit_insert (by omega)]

theorem split_cost (h : Plan) (A : Finset ℤ) (i : ℕ) (hi : (i : ℤ) ∉ A) :
    W h A i + W h (insert (i : ℤ) A) i ≤ L := by
  have := h.hr
  have := h.hs
  have := h.hk
  have := h.hu
  have := h.hv
  unfold W
  rw [show hit A i 0 = false by simp [hit,hi],
      show hit (insert (i:ℤ) A) i 0 = true by simp [hit]]
  repeat' rw [hit_insert (by omega)]
  exact fork _ _ _ _ _ _

theorem total (h : Plan) (n M : ℕ) :
    (∑ A ∈ (sites n).powerset, ∏ i ∈ sites (n+M), W h A i) ≤ L ^ n * L ^ M := by
  have he (A : Finset ℤ) :
      (∏ i ∈ sites (n+M), W h A i) = ∏ i ∈ range (n+M), W h A i :=
    prod_image (fun _ _ _ _ e => Int.ofNat_injective e)
  simp_rw [he]
  exact bound_tree (fun A i => W h A i) L L lpos.le lpos.le
    (fun _ _ => nonneg _ _ _ _ _ _ _) (past h) (split_cost h)
    (fun A i hi => (le_add_of_nonneg_right (nonneg _ _ _ _ _ _ _)).trans (split_cost h A i hi))
    n M

end TritCantor.Extra
