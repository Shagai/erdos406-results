import Cantor.Explicit
import Cantor.Prescribed

/-! Shift sizes can be arbitrarily large. Only the number of different
residues modulo 2 times 3^m appears in this uniform estimate. -/
noncomputable section
namespace TritCantor.Residues
open Finset Erdos406Lab.Pressure Orbit
open scoped Classical

variable {a b m n j B N : ℕ} {x : Z3} {S : Finset ℕ} {t : ℝ}

theorem mult {a b : ℕ} (h : dist ((4:Z3)^a) (4^b) ≤ rad (m+1)) :
    (2*a) % (2*3^m) = (2*b) % (2*3^m) := by
  have aux {c d : ℕ} (lt : c < d) (le : dist ((4:Z3)^c) (4^d) ≤ rad (m+1)) :
      (2*c) % (2*3^m) = (2*d) % (2*3^m) := by
    rw [four_dist lt,rad_decreasing.le_iff_le] at le
    have div : 3^m ∣ d-c := (padicValNat_dvd_iff m _).mpr (.inr (by omega))
    apply (Nat.modEq_iff_dvd' (by omega : 2*c ≤ 2*d)).mpr
    rw [← Nat.mul_sub]
    exact Nat.mul_dvd_mul_left _ div
  rcases lt_trichotomy a b with lt|eq|gt
  · exact aux lt h
  · rw [eq]
  exact (aux gt (by rwa [dist_comm])).symm

noncomputable def reduced (S : Finset ℕ) (m : ℕ) : Finset ℕ := S.image (· % (2*3^m))

theorem classes (evenS : ∀ s ∈ S, s = 2*(s/2)) (m : ℕ) :
    ∃ F : ℕ → Form, Valid (reduced S m) F ∧ (∀ k ∈ Levels (reduced S m) F, k ≤ m) ∧
      ∀ y : Z3, y ≠ 0 → ∀ e, (∀ s ∈ S, Clean (atTime y (e+s))) → Clean (atTime y e) →
      atTime y e ∈ family (reduced S m) F := by
  let I := reduced S m
  have pick (i : ℕ) : ∃ s : ℕ, i ∈ I → s ∈ S ∧ s % (2*3^m) = i := by
    by_cases hi : i ∈ I
    · obtain ⟨s,hs,eq⟩ := mem_image.mp hi
      exact ⟨s,fun _ => ⟨hs,eq⟩⟩
    exact ⟨0,fun h => False.elim (hi h)⟩
  choose u hu using pick
  let F := fun i => powerForm (u i/2)
  have close (a) (ha : a ∈ I) (b) (hb : b ∈ I)
      (he : dist (F a).slope (F b).slope ≤ rad (m+1)) : a = b := by
    have p := mult (a:=u a/2) (b:=u b/2) he
    rwa [← evenS _ (hu _ ha).1,← evenS _ (hu _ hb).1,(hu _ ha).2,(hu _ hb).2] at p
  have val : Valid I F := by
    refine ⟨?_,fun i _ => four_pre _⟩
    intro a ha b hb he
    change (F a).slope = (F b).slope at he
    exact close a ha b hb (by rw [he,dist_self]; exact (rad_pos _).le)
  refine ⟨F,val,?_,?_⟩
  · intro k hk
    obtain ⟨_,a,ha,b,hb,h⟩ := (level_data val).2 k hk
    by_contra! lt
    have h' : dist (F a).slope (F b).slope ≤ rad (m+1) :=
      h.le.trans (rad_decreasing.antitone lt)
    have eq := close a ha b hb h'
    unfold Gap at h
    rw [eq,dist_self] at h
    exact (rad_pos _).ne h
  intro y hy e all hc i hi
  exact Prescribed.to_form (s:=u i) hy hc (all _ (hu _ hi).1)

theorem scales (lo : 0 < j) (hi : j ≤ 5) (anchor : 0 ∈ S)
    (size : j+1 ≤ (reduced S m).card) (ht : DistanceRate j 1 t)
    (hx : x ≠ 0) (hlen : N ≤ 2*3^n) (B : ℕ) :
    ((Prescribed.starts S x B N).card : ℝ) ≤ t^n * 2^m := by
  by_cases h : (Prescribed.starts S x B N).Nonempty
  · obtain ⟨e,he⟩ := h
    have clean := (mem_filter.mp he).2
    have evenS (s) (hs : s ∈ S) : s = 2*(s/2) :=
      Orbit.even (e:=e) hx (clean 0 anchor) (clean s hs)
    obtain ⟨F,val,ceil,maps⟩ := classes evenS m
    have hg := Normalized.prefactor val lo hi size ht ceil
    refine le_trans ?_ (hg.2 (x.valuation.toNat+1) (3^x.valuation.toNat) n)
    apply Nat.cast_le.mpr
    have sub : (↑(Prescribed.starts S x B N) : Set ℕ) ⊆ ↑(Orbit.indices x B N 0 0) := by
      intro r hr
      obtain ⟨hm,i⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hm,i 0 anchor,i 0 anchor,i 0 anchor⟩
    apply card_le_card_of_injOn _ _ ((Orbit.inj hx hlen).mono sub)
    intro r hr
    obtain ⟨_,all⟩ := mem_filter.mp hr
    exact mem_boxes.mpr ⟨_,⟨maps x hx r all (all 0 anchor),
      start_prefix (e:=r) hx (all 0 anchor)⟩,rfl⟩
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
  have := ht.2.1
  positivity

open Real in
theorem interval (lo : 0 < j) (hi : j ≤ 5) (anchor : 0 ∈ S)
    (size : j+1 ≤ (reduced S m).card) (ht : DistanceRate j 1 t)
    (hx : x ≠ 0) (hn : 0 < N) (B : ℕ) :
    ((Prescribed.starts S x B N).card : ℝ) ≤
      (t * 2^m) * (((N+1)/2 : ℕ) : ℝ) ^ (logb 3 t) := by
  let p := (N+1)/2
  let k := Nat.log 3 p
  have h₁ : (3:ℝ)^k ≤ p := by exact_mod_cast Nat.pow_log_le_self 3 (show p ≠ 0 by dsimp [p]; omega)
  have h₂ : p < 3^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) p
  have hl : N ≤ 2*3^(k+1) := by dsimp [p] at h₂; omega
  have eq : ((3:ℝ)^k)^(logb 3 t) = t^k := by
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3),mul_comm,rpow_mul_natCast (by norm_num),
      rpow_logb (by norm_num) (by norm_num) ht.2.1]
  have he : t^k ≤ (p:ℝ)^(logb 3 t) := by
    rw [← eq]
    exact rpow_le_rpow (by positivity) h₁ (logb_pos (by norm_num) (rate_one ht)).le
  refine (scales lo hi anchor size ht hx hl B).trans ?_
  rw [pow_succ,mul_assoc,mul_comm (t^k)]
  exact mul_le_mul_of_nonneg_left he (mul_pos ht.2.1 (by positivity)).le

end TritCantor.Residues
