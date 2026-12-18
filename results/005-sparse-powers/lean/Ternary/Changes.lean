import Ternary.Asymptotic

/-! Comparison with a shifted copy of the whole word. We count both
edges against zero padding. All indices start at the units position. -/
namespace Ternary.Changes

open Finset

def trit (l : List ℕ) (i : ℕ) : ℕ := l[i]?.getD 0

def padded (p : ℕ) (l : List ℕ) : List ℕ := List.replicate p 0 ++ l

def coeff (p : ℕ) (l : List ℕ) (i : ℕ) : ℤ :=
  (trit (padded p l) i : ℤ) - trit l i

def sites (p : ℕ) (l : List ℕ) : Finset ℕ :=
  (range (l.length+p)).filter (fun i => trit (padded p l) i ≠ trit l i)

def starts (p : ℕ) (l : List ℕ) : Finset ℕ :=
  (range (l.length+p)).filter (fun i => trit (padded p l) i = 0 ∧ trit l i = 1)

def count (p n : ℕ) := (sites p (Nat.digits 3 (2^n))).card
def runs (n : ℕ) := (starts 1 (Nat.digits 3 (2^n))).card
def clean (n : ℕ) := Nat.digits 3 (2^n) ⊆ [0,1]

theorem evaluate (l : List ℕ) (b N : ℕ) (h : l.length ≤ N) :
    ∑ i ∈ range N, (trit l i : ℤ) * b^i = ((Nat.ofDigits b l : ℕ) : ℤ) := by
  induction l generalizing N with
  | nil => simp [trit]
  | cons x l ih =>
    cases N with
    | zero => simp at h
    | succ n =>
      have hn : l.length ≤ n := by simpa using h
      rw [sum_range_succ',Nat.ofDigits_cons,Nat.cast_add,Nat.cast_mul,← ih n hn,mul_sum]
      conv_rhs => rw [add_comm]
      congr 1
      · apply sum_congr rfl
        intro i _
        simp only [trit,List.getElem?_cons_succ,pow_succ]
        ring
      · simp [trit]

theorem difference (p : ℕ) (l : List ℕ) (b : ℕ) :
    ∑ i ∈ range (l.length+p), coeff p l i * (b:ℤ)^i =
    ((b:ℤ)^p-1) * ((Nat.ofDigits b l : ℕ) : ℤ) := by
  have h : (padded p l).length ≤ l.length+p := by simp [padded,Nat.add_comm]
  simp only [coeff,sub_mul,sum_sub_distrib,evaluate _ _ _ h,
    evaluate l b (l.length+p) (Nat.le_add_right _ _)]
  rw [padded,Nat.ofDigits_append,Nat.ofDigits_replicate_zero,List.length_replicate]
  push_cast
  ring

theorem bounded {l : List ℕ} {b : ℕ} (h : ∀ d ∈ l, d ≤ b) (p i : ℕ) :
    trit l i ≤ b ∧ trit (padded p l) i ≤ b := by
  constructor
  · unfold trit
    cases e : l[i]? with
    | none => exact Nat.zero_le _
    | some d => exact h d (List.mem_of_getElem? e)
  · unfold trit
    cases e : (padded p l)[i]? with
    | none => exact Nat.zero_le _
    | some d =>
      have hd := List.mem_of_getElem? e
      rcases List.mem_append.mp hd with hg|hg
      · exact (List.mem_replicate.mp hg).2.le.trans (Nat.zero_le _)
      · exact h d hg

theorem twice (p : ℕ) (l : List ℕ) (h : l ⊆ [0,1]) :
    (sites p l).card = 2*(starts p l).card := by
  have hb : ∀ d ∈ l, d ≤ 1 := by
    intro d hd
    have hh := h hd
    simp at hh
    omega
  have hz : ∑ i ∈ range (l.length+p), coeff p l i = 0 := by
    simpa using difference p l 1
  have eq : ((sites p l).card:ℤ) =
      (2:ℤ)*((starts p l).card:ℤ)+∑ i ∈ range (l.length+p), coeff p l i := by
    unfold sites starts
    rw [← sum_boole,← sum_boole,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    obtain ⟨h1,h2⟩ := bounded hb p i
    unfold coeff
    split_ifs <;> omega
  rw [hz,add_zero] at eq
  exact_mod_cast eq

theorem encoded (p n : ℕ) :
    ∃ (c : Fin (count p n) → ℤ) (e : Fin (count p n) → ℕ),
    (∀ i, (c i).natAbs ≤ 2) ∧
    (∑ i, c i*3^(e i) : ℤ) = (3^p-1)*2^n := by
  let l := Nat.digits 3 (2^n)
  let S := sites p l
  let e : Fin S.card → ℕ := fun i => (S.equivFin.symm i).val
  refine ⟨fun i => coeff p l (e i), e, ?_, ?_⟩
  · intro i
    obtain ⟨h1,h2⟩ := bounded (l := l) (b := 2)
      (fun _ hd => Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1<3) hd)) p (e i)
    change (coeff p l (e i)).natAbs ≤ 2
    unfold coeff
    omega
  · calc
      _ = ∑ i : S, coeff p l i * 3^(i.val) :=
        Fintype.sum_equiv S.equivFin.symm _ _ (fun _ => rfl)
      _ = ∑ i ∈ S, coeff p l i * 3^i := Finset.sum_coe_sort S (fun i => coeff p l i * 3^i)
      _ = ∑ i ∈ range (l.length+p), coeff p l i * 3^i := by
        unfold S sites
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases h : trit (padded p l) i = trit l i
        · simp [coeff,h]
        · rw [ite_eq_left h]
      _ = _ := by
        have h := difference p l 3
        unfold l at h ⊢
        rw [Nat.ofDigits_digits] at h
        push_cast at h
        exact h

end Ternary.Changes
