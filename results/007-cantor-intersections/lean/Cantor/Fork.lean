import Cantor.Digits

/-! A form pair rules out a later split on at least one side.
A three-way slope split rules it out on both sides. -/
noncomputable section
namespace TritCantor

structure Form where
  slope : Z3
  offset : Z3
  unit : ‖slope‖ = 1

def Form.atPoint (f : Form) (x : Z3) : Z3 := f.slope*x + f.offset
instance : CoeFun Form (fun _ => Z3 → Z3) := ⟨Form.atPoint⟩
def Works (f : Form) (X : Set Z3) : Prop := ∀ x ∈ X, Clean (f x)
def triple (f g h : Form) : Set Z3 := {x | Clean (f x) ∧ Clean (g x) ∧ Clean (h x)}
def Gap (f g : Form) (k : ℕ) : Prop := dist f.slope g.slope = rad k

/-- If two points split at i, they cannot both have partners splitting from
them at exactly i+k. The two later prefixes may otherwise be unrelated. -/
def Block (X : Set Z3) (k : ℕ) : Prop :=
  ∀ ⦃x y z w⦄, x ∈ X → y ∈ X → z ∈ X → w ∈ X → ∀ ⦃i : ℕ⦄, dist x y = rad i →
    dist x z = rad (i+k) → dist y w ≠ rad (i+k)

def Both (X : Set Z3) (k : ℕ) : Prop :=
  ∀ ⦃x y z⦄, x ∈ X → y ∈ X → z ∈ X → ∀ ⦃i : ℕ⦄, dist x y = rad i →
    dist x z ≠ rad (i+k)

variable {f g h : Form} {X : Set Z3} {x y z w : Z3} {i k : ℕ}

theorem mem_triple : x ∈ triple f g h ↔ Clean (f x) ∧ Clean (g x) ∧ Clean (h x) := by
  simp only [triple,Set.mem_setOf_eq]

theorem Form.iso (f : Form) (x y : Z3) : dist (f x) (f y) = dist x y := by
  simp only [Form.atPoint, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub,
    PadicInt.norm_mul, f.unit, one_mul]

theorem cross_dist (fg : Gap f g k) (x y : Z3) :
    dist (f x + g y) (f y + g x) = dist x y * rad k := by
  have eq : f x + g y - (f y + g x) = (x-y)*(f.slope - g.slope) := by
    unfold Form.atPoint; ring
  rw [dist_eq_norm, eq, PadicInt.norm_mul, ← dist_eq_norm, ← dist_eq_norm, fg]

theorem change (hf : Works f X) (hg : Works g X) (fg : Gap f g k)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : dist x y = rad i) :
    trit (f x) (i+k) + trit (g y) (i+k) ≠ trit (f y) (i+k) + trit (g x) (i+k) := by
  have e : dist (f x + g y) (f y + g x) = rad (i+k) := by
    rw [cross_dist fg, hxy, rad_add]
  exact (crossed (hf x hx) (hf y hy) (hg x hx) (hg y hy) e.le).mp e

theorem forced_equal (hf : Works f X) (hg : Works g X)
    (hk : 0 < k) (fg : Gap f g k)
    (hx : x ∈ X) (hz : z ∈ X) (hxz : dist x z = rad i) :
    trit (f x) i = trit (g x) i := by
  have hd : dist (f x + g z) (f z + g x) < rad i := by
    rw [cross_dist fg, hxz, ← rad_add]
    exact rad_decreasing (by omega)
  have eq := trit_eq hd
  rw [digit_sum (hf x hx) (hg z hz), digit_sum (hf z hz) (hg x hx)] at eq
  have u : dist (f x) (f z) = rad i := (f.iso _ _).trans hxz
  have ne := (split_iff u.le).mp u
  have := hf x hx i
  have := hf z hz i
  have := hg x hx i
  have := hg z hz i
  omega

theorem block_pair (hf : Works f X) (hg : Works g X) (hk : 0 < k) (fg : Gap f g k) :
    Block X k := by
  intro x y z w hx hy hz hw i hxy hxz hyw
  have e := change hf hg fg hx hy hxy
  rw [forced_equal hf hg hk fg hx hz hxz, forced_equal hf hg hk fg hy hw hyw] at e
  exact e (Nat.add_comm _ _)

theorem both_triple (hf : Works f X) (hg : Works g X) (hh : Works h X)
    (hk : 0 < k) (fg : Gap f g k) (fh : Gap f h k) (gh : Gap g h k) :
    Both X k := by
  intro x y z hx hy hz i hxy hxz
  have a := change hf hg fg hx hy hxy
  have b := change hf hh fh hx hy hxy
  have c := change hg hh gh hx hy hxy
  have := forced_equal hf hg hk fg hx hz hxz
  have := forced_equal hf hh hk fh hx hz hxz
  have := hf y hy (i+k)
  have := hg y hy (i+k)
  have := hh y hy (i+k)
  omega

end TritCantor
