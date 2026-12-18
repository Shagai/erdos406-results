import Ternary.Local
import Ternary.Prefix

/-! Reflect positions at the leading trit. Reserve both leading trits
and the common lowest trit of the product before counting interior bands. -/
namespace Ternary.Scale
open Word Finset

def dist (P : Finset ℕ) (u : ℕ) := P.image (u-·)
def inside (P : Finset ℕ) (u a x : ℕ) := (dist P u).filter (fun b => a < b ∧ b < x)

variable {a u w x v : ℕ} {P Q : Finset ℕ} {f g : ℕ → ℕ}

theorem reflect (hp : Top P u) (a : ℕ) : packing (dist P u) a ≤ packing P a := by
  obtain ⟨S,hs,hd,he⟩ := packing_attained (dist P u) a
  have bound (i) (hi : i ∈ S) : i ≤ u ∧ u-i ∈ P := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (hs hi)
    have hh := hp.2 k hk
    rw [Nat.sub_sub_self hh]
    exact ⟨by omega,hk⟩
  have inj : Set.InjOn (u-·) (↑S : Set ℕ) := by
    intro i hi j hj heq
    have := (bound i hi).1
    have := (bound j hj).1
    dsimp at heq
    omega
  rw [he,← card_image_of_injOn inj]
  apply card_le_packing
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (bound i hi).2
  intro i hi j hj hij
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hj
  have := (bound b hb).1
  have := (bound c hc).1
  have := hd c hc b hb (by omega)
  omega

theorem zero_dist (hp : Top P u) : 0 ∈ dist P u :=
  mem_image.mpr ⟨u,hp.1,Nat.sub_self u⟩

theorem reserve_one (hp : Top P u) (a x : ℕ) :
    1 + packing (inside P u a x) a ≤ packing P a := by
  apply le_trans _ (reflect hp a)
  exact prepend (zero_dist hp) (filter_subset _ _) fun i hi => by
    simpa using (mem_filter.mp hi).2.1

theorem reserve_two (hq : Top Q w) {r : ℕ} (hr : r ∈ Q) (hfar : x+a+1 ≤ w-r) :
    1 + packing (inside Q w a x) a + 1 ≤ packing Q a := by
  let T := insert 0 (inside Q w a x)
  have ht : T ⊆ dist Q w := insert_subset (zero_dist hq) (filter_subset _ _)
  have h1 : 1 + packing (inside Q w a x) a ≤ packing T a :=
    prepend (mem_insert_self 0 _) (subset_insert _ _) fun i hi => by
      simpa using (mem_filter.mp hi).2.1
  have h2 : packing T a + 1 ≤ packing (dist Q w) a := by
    apply append (mem_image.mpr ⟨r,hr,rfl⟩) ht
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · omega
    have := (mem_filter.mp hi).2.2
    omega
  exact (Nat.add_le_add_right h1 _).trans (h2.trans (reflect hq _))

theorem far_top (hf : Good P f) (hg : Good Q g) (he : val Q g = 2^v * val P f)
    (hp : Top P u) (hq : Top Q w) (hx : 2*x ≤ v) (ha : 10*(a+1) ≤ v) :
    ∃ r ∈ Q, x+a+1 ≤ w-r := by
  obtain ⟨r,hr,hr',-⟩ := common_low hf hg he (mem_union_left _ hp.1)
  have hratio : (3:ℕ)^(x+a+1) ≤ 2^v := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (5:ℕ) ≠ 0 by decide)).mp
    rw [← pow_mul,← pow_mul, mul_comm v]
    apply le_trans (Nat.pow_le_pow_right (by decide) (show (x+a+1)*5 ≤ 3*v by omega))
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hh : (3:ℕ)^(x+a+1+r) < 3^(w+1) := by
    rw [pow_add]
    apply lt_of_le_of_lt _ (hq.bounds hg).2
    rw [he]
    exact Nat.mul_le_mul hratio (lower hf hr)
  have := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<3)).mp hh
  exact ⟨r,hr',by omega⟩

end Ternary.Scale
