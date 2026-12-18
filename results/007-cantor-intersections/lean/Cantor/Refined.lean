import Cantor.Packing

/-! Apply the common prefactor separately in each possible initial class. -/
noncomputable section
namespace TritCantor.Residues
open Finset Orbit Erdos406Lab.Pressure
open scoped Classical

variable {x : Z3} {S : Finset ℕ} {m n B N j : ℕ} {t : ℝ}

theorem fibers (lo : 0 < j) (hi : j ≤ 5) (anchor : 0 ∈ S)
    (size : j+1 ≤ (reduced S m).card) (ht : DistanceRate j 1 t)
    (hx : x ≠ 0) (hlen : N ≤ 2*3^(m+n)) (B : ℕ) :
    ((Prescribed.starts S x B N).card : ℝ) ≤
      ((2^m / (reduced S m).card : ℕ) : ℝ) * (t^n * 2^m) := by
  let T := Prescribed.starts S x B N
  have all (e : ℕ) (he : e ∈ T) := (mem_filter.mp he).2
  have mass := pack (m:=m) hx anchor all (key x m) (fun _ _ _ _ e => e)
  have bound := (Nat.le_div_iff_mul_le (by omega : 0 < (reduced S m).card)).mpr mass
  have byClass (a) : ((T.filter fun e => key x m e = a).card : ℝ) ≤ t^n * 2^m := by
    by_cases h : T.Nonempty
    · obtain ⟨e,he⟩ := h
      have evenS (s) (hs : s ∈ S) : s = 2*(s/2) :=
        Orbit.even (e:=e) hx (all _ he 0 anchor) (all _ he s hs)
      obtain ⟨F,val,ceil,maps⟩ := classes evenS m
      have hg := Normalized.prefactor val lo hi size ht ceil
      refine le_trans ?_ (hg.2 (x.valuation.toNat+1+m) a n)
      rw [Nat.add_assoc (x.valuation.toNat+1) m n]
      apply Nat.cast_le.mpr
      have sub : (↑(T.filter fun e => key x m e = a) : Set ℕ) ⊆ ↑(Orbit.indices x B N 0 0) := by
        intro r hr
        obtain ⟨hm,i⟩ := mem_filter.mp (mem_filter.mp hr).1
        exact mem_filter.mpr ⟨hm,i 0 anchor,i 0 anchor,i 0 anchor⟩
      apply card_le_card_of_injOn _ _ ((Orbit.inj hx hlen).mono sub)
      intro r hr
      obtain ⟨hr',eq⟩ := mem_filter.mp hr
      exact mem_boxes.mpr ⟨_,⟨maps x hx r (all _ hr') (all _ hr' 0 anchor),eq⟩,rfl⟩
    rw [not_nonempty_iff_eq_empty.mp h,filter_empty,card_empty,Nat.cast_zero]
    have := ht.2.1
    positivity
  change (T.card : ℝ) ≤ _
  rw [card_eq_sum_card_image (key x m) T,Nat.cast_sum]
  refine (sum_le_sum (fun a _ => byClass a)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have := ht.2.1
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) (by positivity)

theorem single_class (hx : x ≠ 0) (anchor : 0 ∈ S)
    (dense : 2^m < 2*(reduced S m).card) (B N : ℕ) :
    (reduced (Prescribed.starts S x B N) m).card ≤ 1 := by
  have q := product_bound (T:=Prescribed.starts S x B N) hx anchor
    (fun _ he => (mem_filter.mp he).2) m
  by_contra! lt
  have p := Nat.mul_le_mul_right (reduced S m).card (show 2 ≤
    (reduced (Prescribed.starts S x B N) m).card by omega)
  exact (not_le.mpr dense) (p.trans q)

end TritCantor.Residues
