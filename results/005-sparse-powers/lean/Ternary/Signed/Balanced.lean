import Ternary.Signed.Word

/-! Existence of a finite balanced word, without a uniqueness assumption. -/
namespace Ternary.Signed
open Finset

theorem append_digit {P : Finset ℕ} {f : ℕ → ℤ} {d : ℤ}
    (hf : Uniform P f 1) (hd : d.natAbs ≤ 1) :
    ∃ Q g, Uniform Q g 1 ∧ total Q g = d + 3*total P f := by
  let Q := P.image Nat.succ
  let g := fun i : ℕ => if i = 0 then d else f (i-1)
  have hz : 0 ∉ Q := by simp [Q]
  have hg : Uniform Q g 1 := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    simpa [g] using hf x hx
  have he : total Q g = 3 * total P f := by
    unfold total Q
    rw [sum_image Nat.succ_injective.injOn, mul_sum]
    apply sum_congr rfl
    intro i _
    simp [g, pow_succ, mul_comm, mul_left_comm]
  by_cases h : d = 0
  · exact ⟨Q,g,hg,by simpa [h] using he⟩
  refine ⟨insert 0 Q,g,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · have := Int.natAbs_pos.mpr h
      simp [g]; omega
    exact hg i hi
  · unfold total
    rw [sum_insert hz]
    simpa only [total, g, ite_true, pow_zero, mul_one] using congrArg (d + ·) he

theorem balanced_nat (n : ℕ) : ∃ P f, Uniform P f 1 ∧ total P f = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · exact ⟨∅,fun _ => 0,by simp [Uniform],by simp [total,hz]⟩
    have hstep : ∃ q : ℕ, q < n ∧ ∃ d : ℤ, d.natAbs ≤ 1 ∧ (n:ℤ) = d + 3*q := by
      by_cases hr : n%3 = 2
      · exact ⟨n/3+1,by omega,-1,by decide,by omega⟩
      exact ⟨n/3,by omega,↑(n%3),by omega,by omega⟩
    obtain ⟨q,hq,d,hd,he⟩ := hstep
    obtain ⟨P,f,hf,hp⟩ := ih q hq
    obtain ⟨Q,g,hg,h⟩ := append_digit hf hd
    exact ⟨Q,g,hg,by rw [h,hp,← he]⟩

theorem balanced (n : ℤ) : ∃ P f, Uniform P f 1 ∧ total P f = n := by
  obtain ⟨P,f,hf,hp⟩ := balanced_nat n.natAbs
  rcases le_total 0 n with h|h
  · exact ⟨P,f,hf,hp.trans (Int.natAbs_of_nonneg h)⟩
  refine ⟨P,fun i => -f i,fun i hi => by simpa using hf i hi,?_⟩
  simp only [total,neg_mul,sum_neg_distrib]
  change -total P f = n
  rw [hp]
  omega

theorem cleared {P : Finset ℕ} {f : ℕ → ℤ} {W c : ℕ}
    (hf : Uniform P f 1) (hc : 0 < c) (hu : c ≤ 3^W) (hn : ¬3 ∣ c) :
    Admissible W P (fun i => (c:ℤ)*f i) ∧
    total P (fun i => (c:ℤ)*f i) = (c:ℤ)*total P f := by
  refine ⟨⟨c,hc,hu,hn,?_⟩,?_⟩
  · intro i hi
    simp [Int.natAbs_mul,hf i hi]
  · simp [total,mul_sum,mul_assoc]

end Ternary.Signed
