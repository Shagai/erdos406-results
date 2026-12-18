import Cantor.Orbit

/-! The component with shifts 2 and 8, whose Hausdorff dimension
was identified in Abram and Lagarias, Theorem 5.2. We use an exact
prefix recurrence to count starts, including nonunit multipliers. -/
noncomputable section
namespace TritCantor.Blocks
open Finset
open scoped Classical

def X := {x : Z3 | Clean x ∧ Clean (4*x) ∧ Clean (256*x)}

variable {x y : Z3} {d a n i : ℕ}

theorem remove (x : Z3) (d : ℕ) : ∃ y : Z3, x = ↑(pre x d) + 3^d*y := by
  have h : (↑(3:ℕ):Z3)^d ∣ x-↑(pre x d) := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,
      map_sub,map_natCast,pre,ZMod.natCast_zmod_val,sub_self]
  obtain ⟨y,hy⟩ := h
  rw [Nat.cast_ofNat] at hy
  exact ⟨y,by rw [← hy,add_sub_cancel]⟩

theorem join_pre (ha : a < 3^d) (y : Z3) (i : ℕ) :
    pre (↑a+3^d*y) (d+i) = a+3^d*pre y i := by
  have h : pre (↑a+3^d*y) (d+i) = pre (↑(a+3^d*pre y i) : Z3) (d+i) := by
    rw [pre_eq,dist_eq_norm,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      add_sub_add_left_eq_sub,← mul_sub,PadicInt.norm_mul,three_norm,rad_add,← dist_eq_norm]
    refine mul_le_mul_of_nonneg_left (pre_eq.mp ?_) (rad_pos _).le
    rw [nat_pre,Nat.mod_eq_of_lt (pre_lt y i)]
  rw [h,nat_pre,Nat.mod_eq_of_lt]
  have h' := Nat.mul_le_mul_left (3^d) (show pre y i + 1 ≤ 3^i from pre_lt y i)
  rw [pow_add]
  rw [Nat.mul_add,mul_one] at h'
  omega

theorem high (ha : a < 3^d) (y : Z3) (i : ℕ) :
    trit (↑a+3^d*y) (d+i) = trit y i := by
  rw [trit,add_assoc,join_pre ha,pow_add,← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ha,zero_add]
  rfl

theorem low (ha : a < 3^d) (y : Z3) (hi : i < d) :
    trit (↑a+3^d*y) i = a/3^i%3 := by
  rw [← nat_trit]
  refine digits_of_pre (n:=d) ?_ hi
  have h := join_pre ha y 0
  rw [Nat.add_zero,pre_zero,mul_zero,add_zero] at h
  rw [h,nat_pre,Nat.mod_eq_of_lt ha]

theorem clear_above (ha : a < 3^d) (h : Clean (↑a+3^d*y)) : Clean y := by
  intro i
  rw [← high ha]
  exact h _

theorem clear_join (ha : a < 3^d) (h : ∀ i : Fin d, a/3^i.val%3 ≤ 1)
    (hy : Clean y) : Clean (↑a+3^d*y) := by
  intro i
  rcases lt_or_ge i d with he|he
  · rw [low ha _ he]
    exact h ⟨i,he⟩
  · rw [← Nat.add_sub_of_le he,high ha]
    exact hy _

theorem clean_mul (m : ℕ) (ha : m*a < 3^d) (h : ∀ i : Fin d, m*a/3^i.val%3 ≤ 1) :
    Clean (↑m*(↑a+3^d*y)) ↔ Clean (↑m*y) := by
  rw [show (↑m:Z3)*(↑a+3^d*y)=↑(m*a)+3^d*(↑m*y) by rw [Nat.cast_mul]; ring]
  exact ⟨clear_above ha,clear_join ha h⟩

theorem inside (y : Z3) (ha : a < 3^d) (hb : 4*a < 3^d) (hc : 256*a < 3^d)
    (h : ∀ i : Fin d, a/3^i.val%3 ≤ 1) (g : ∀ i : Fin d, 4*a/3^i.val%3 ≤ 1)
    (f : ∀ i : Fin d, 256*a/3^i.val%3 ≤ 1) : ↑a+3^d*y ∈ X ↔ y ∈ X := by
  have u := clean_mul (y:=y) 4 hb g
  have v := clean_mul (y:=y) 256 hc f
  rw [Nat.cast_ofNat] at u v
  change Clean _ ∧ Clean _ ∧ Clean _ ↔ Clean _ ∧ Clean _ ∧ Clean _
  rw [u,v]
  exact and_congr ⟨clear_above ha,clear_join ha h⟩ Iff.rfl

theorem zero (y : Z3) : 3*y ∈ X ↔ y ∈ X := by
  simpa using inside (a:=0) (d:=1) y (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem one (y : Z3) : 1+3^6*y ∈ X ↔ y ∈ X := by
  simpa using inside (a:=1) (d:=6) y (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- A low-order test needs a seventh trit. The word 271 passes the
first six tests but cannot be extended. -/
def sixBits (b c d e f g : Fin 2) : ℕ :=
  1+3*b.val+9*c.val+27*d.val+81*e.val+243*f.val+729*g.val

set_option maxHeartbeats 1000000 in
theorem table : ∀ b c d e f g : Fin 2,
    (∀ i : Fin 7, 4*sixBits b c d e f g/3^i.val%3 ≤ 1) →
    (∀ i : Fin 7, 256*sixBits b c d e f g/3^i.val%3 ≤ 1) →
    1+3*b.val+9*c.val+27*d.val+81*e.val+243*f.val = 1 := by decide

theorem low_test (m : ℕ) (hm : Clean (↑m*x)) (i : Fin n) :
    m*pre x n /3^i.val%3 ≤ 1 := by
  rw [← nat_trit]
  have he : pre (↑(m*pre x n) : Z3) n = pre (↑m*x) n := by
    unfold pre
    rw [Nat.cast_mul,map_mul,map_natCast,map_natCast,ZMod.natCast_zmod_val,map_mul,map_natCast]
  rw [digits_of_pre he i.isLt]
  exact hm _

theorem forced (hx : x ∈ X) (h : pre x 1 = 1) : pre x 6 = 1 := by
  let bit (i : ℕ) : Fin 2 := ⟨trit x i,Nat.lt_succ_of_le (hx.1 i)⟩
  have h₆ : pre x 6 = 1+3*(bit 1).val+9*(bit 2).val+27*(bit 3).val+
      81*(bit 4).val+243*(bit 5).val := by
    rw [pre_succ x 5,pre_succ x 4,pre_succ x 3,pre_succ x 2,pre_succ x 1,h]
    dsimp [bit]
    ring
  have h₇ : pre x 7 = sixBits (bit 1) (bit 2) (bit 3) (bit 4) (bit 5) (bit 6) := by
    rw [pre_succ x 6,h₆,sixBits]
    dsimp [bit]
    ring
  rw [h₆]
  apply table (g:=bit 6)
  · rw [← h₇]
    exact low_test 4 (by rw [Nat.cast_ofNat]; exact hx.2.1)
  · rw [← h₇]
    exact low_test 256 (by rw [Nat.cast_ofNat]; exact hx.2.2)

theorem alternatives (hx : x ∈ X) :
    (∃ y ∈ X, x = 3*y) ∨ (∃ y ∈ X, x = 1+3^6*y) := by
  rcases eq_or_ne (pre x 1) 0 with he|he
  · obtain ⟨y,hy⟩ := remove x 1
    rw [he,Nat.cast_zero,zero_add,pow_one] at hy
    exact Or.inl ⟨y,(zero _).mp (hy ▸ hx),hy⟩
  · have h₀ := hx.1 0
    rw [trit,pow_zero,Nat.div_one] at h₀
    change pre x 1 ≤ 1 at h₀
    have h := forced hx (by omega)
    obtain ⟨y,hy⟩ := remove x 6
    rw [h,Nat.cast_one] at hy
    exact Or.inr ⟨y,(one _).mp (hy ▸ hx),hy⟩

theorem contains_zero : (0:Z3) ∈ X := by simp [X,Clean,trit,pre]

theorem isCompact : IsCompact X := by
  change IsCompact (cantorSet ∩ ((fun x : Z3 => 4*x) ⁻¹' cantorSet ∩
    (fun x : Z3 => 256*x) ⁻¹' cantorSet))
  exact (closed_clean.inter ((closed_clean.preimage (continuous_const.mul continuous_id)).inter
    (closed_clean.preimage (continuous_const.mul continuous_id)))).isCompact

end TritCantor.Blocks
