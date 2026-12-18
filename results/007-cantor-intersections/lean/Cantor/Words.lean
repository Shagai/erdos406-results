import Cantor.Powers
import Erdos406Lab.Pressure.Sharp

/-! Finite supports give actual infinite points, by appending zero trits. -/
noncomputable section
namespace TritCantor
open Finset Erdos406Lab.Pressure
open scoped Classical

def word (A : Finset ℤ) : Z3 := ∑ i ∈ A, (3:Z3)^i.toNat
def shape (D : Finset ℤ) : Set Z3 :=
  {x | Clean x ∧ ∀ k ∈ D, Clean ((1+(3:Z3)^k.toNat)*x)}

theorem single_trit (i j : ℕ) : trit ((3:Z3)^i) j = if j = i then 1 else 0 := by
  rw [← show ((↑(3^i : ℕ)):Z3) = 3^i by norm_cast,nat_trit]
  rcases lt_trichotomy j i with h|rfl|h
  · rw [Nat.pow_div h.le (by decide),if_neg h.ne]
    exact Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
  · rw [Nat.div_self (by positivity), if_pos rfl]
  rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) h), if_neg h.ne']

theorem single_clean (i : ℕ) : Clean ((3:Z3)^i) := by
  intro j
  rw [single_trit]
  split <;> decide

variable {A B D : Finset ℤ} {n : ℕ}

theorem word_digits (hn : ∀ j ∈ A, 0 ≤ j) :
    Clean (word A) ∧ ∀ i : ℕ, trit (word A) i = if (i:ℤ) ∈ A then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty =>
    have hz (i : ℕ) : trit 0 i = 0 := by simpa using nat_trit 0 i
    simp [Clean,word,hz]
  | @insert j A hj ih =>
    obtain ⟨hc,he⟩ := ih (fun a ha => hn a (mem_insert_of_mem ha))
    have hj' := hn j (mem_insert_self _ _)
    have eq (i : ℕ) :
        trit (word (insert j A)) i = if (i:ℤ) ∈ insert j A then 1 else 0 := by
      rw [show word (insert j A) = (3:Z3)^j.toNat + word A from sum_insert hj,
        digit_sum (single_clean _) hc, single_trit, he]
      by_cases hi : i = j.toNat
      · rw [hi,Int.toNat_of_nonneg hj',if_pos rfl,if_neg hj,if_pos (mem_insert_self _ _)]
      have hne : (i:ℤ) ≠ j := by intro h; rw [← h,Int.toNat_natCast] at hi; exact hi rfl
      simp [hi, hne]
    refine ⟨fun i => ?_,eq⟩
    rw [eq]
    split <;> decide

theorem shift_word (hn : ∀ j ∈ A, 0 ≤ j) {k : ℤ} (hk : 0 < k) :
    word (A.image (·+k)) = (3:Z3)^k.toNat * word A := by
  rw [word,word, sum_image (show Set.InjOn (·+k) (↑A : Set ℤ) from
    fun _ _ _ _ e => add_right_cancel e), mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [Int.toNat_add (hn a ha) hk.le, pow_add, mul_comm]

theorem word_mem (hn : ∀ j ∈ A, 0 ≤ j) (hd : ∀ k ∈ D, 0 < k) (ha : avoids D A A) :
    word A ∈ shape D := by
  obtain ⟨hc,ht⟩ := word_digits hn
  refine ⟨hc,?_⟩
  intro k hk i
  have hy : ∀ j ∈ A.image (·+k), 0 ≤ j := by
    intro j hj
    obtain ⟨a,h,rfl⟩ := mem_image.mp hj
    exact add_nonneg (hn a h) (hd k hk).le
  obtain ⟨hc',ht'⟩ := word_digits hy
  rw [add_mul,one_mul,← shift_word hn (hd k hk),digit_sum hc hc',ht,ht']
  split
  · rename_i hi
    have hno : (i:ℤ) ∉ A.image (·+k) := by
      intro h
      obtain ⟨a,ha',e⟩ := mem_image.mp h
      apply ha _ hi a ha'
      rw [← e,add_sub_cancel_left]
      exact hk
    rw [if_neg hno]
  split <;> decide

theorem digits_of_pre {x y : Z3} (he : pre x n = pre y n) {i : ℕ} (hi : i < n) :
    trit x i = trit y i := trit_eq ((pre_eq.mp he).trans_lt (rad_decreasing hi))

theorem word_injection (hn : A ⊆ sites n) (hn' : B ⊆ sites n)
    (e : pre (word A) n = pre (word B) n) : A = B := by
  have hA := (word_digits (A:=A) fun _ h => (mem_sites.mp (hn h)).1).2
  have hB := (word_digits (A:=B) fun _ h => (mem_sites.mp (hn' h)).1).2
  ext i
  by_cases h : i ∈ sites n
  · have hi := mem_sites.mp h
    have he := Int.toNat_of_nonneg hi.1
    have ht := digits_of_pre e (show i.toNat < n by omega)
    rw [hA, hB, he] at ht
    split at ht <;> split at ht <;> simp_all
  exact iff_of_false (fun a => h (hn a)) (fun b => h (hn' b))

theorem shape_lower (hd : ∀ k ∈ D, 0 < k) (n : ℕ) :
    single (sites n) D 1 ≤ ((boxes (shape D) n).card : ℝ) := by
  simp only [single,one_pow,sum_boole]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun A => pre (word A) n) ?_ ?_
  · intro A ha
    obtain ⟨h,he⟩ := mem_filter.mp ha
    exact mem_boxes.mpr ⟨word A,word_mem
      (fun _ hj => (mem_sites.mp ((mem_powerset.mp h) hj)).1) hd he,rfl⟩
  intro A ha B hb e
  exact word_injection (mem_powerset.mp (mem_filter.mp ha).1)
    (mem_powerset.mp (mem_filter.mp hb).1) e

end TritCantor
