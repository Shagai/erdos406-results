import Ones.Power

/-! Every exponent compatible with an input class is covered. These
lemmas connect the loops used in kernel evaluation to ordinary residues. -/
namespace Ones
set_option autoImplicit false
noncomputable section

theorem walk_at {m d count a : Nat} {f : Nat → Nat → Bool}
    (all : walk m d (2^d % m) f count a (2^(a+F) % m) = true)
    (i : Nat) (hi : i < count) :
    f (a+i*d) (2^(a+i*d+F) % m) = true := by
  induction count generalizing a i with
  | zero => omega
  | succ k ih =>
    change (f a (2^(a+F) % m) &&
      walk m d (2^d % m) f k (a+d) ((2^(a+F) % m * (2^d % m)) % m)) = true at all
    rw [Bool.and_eq_true, times, Nat.add_right_comm a F d] at all
    cases i with
    | zero => simpa using all.1
    | succ i =>
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm]
      exact ih all.2 i (by omega)

theorem visit {m d count a : Nat} {f : Nat → Nat → Bool} (hd : d ≤ F) (ha : a ≤ F)
    (all : walk m d (p2 m d) f count a (start m a) = true)
    (i : Nat) (hi : i < count) :
    f (a+i*d) (2^(a+i*d+F) % m) = true := by
  change walk m d (p2 m d) f count a (p2 m (a+F)) = true at all
  rw [bits _ _ (by omega), bits _ _ (by omega)] at all
  exact walk_at all i hi

theorem lift_index {n d size T a : Nat} (hd : 0 < d) (ht : 0 < T) (eq : d*size = T)
    (ha : n%d = a) : ∃ i, i < size ∧ n%T = a+i*d := by
  have dvd : d ∣ T := ⟨size,eq.symm⟩
  refine ⟨(n%T)/d,(Nat.div_lt_iff_lt_mul hd).mpr ?_,?_⟩
  · rw [Nat.mul_comm,eq]
    exact Nat.mod_lt _ ht
  · have h := Nat.mod_add_div (n%T) d
    rw [Nat.mod_mod_of_dvd n dvd, ha, Nat.mul_comm d] at h
    exact h.symm

theorem walk_pass {m d count a T n : Nat} {f : Nat → Nat → Bool}
    (per : Period m T) (hd : 0 < d) (eq : d*count = T)
    (all : walk m d (p2 m d) f count a (start m a) = true)
    (hn : 8 ≤ n) (ha : n%d = a) : f (n%T) (2^n % m) = true := by
  obtain ⟨i,hi,he⟩ := lift_index hd per.pos eq ha
  have b : d ≤ F := Nat.le_trans (Nat.le_of_dvd per.pos ⟨count,eq.symm⟩) per.le
  have c := Nat.mod_lt n hd
  have e := visit b (by omega) all i hi
  rw [← he, per.shift hn] at e
  exact e

theorem blocks_pass {m d t s a T n : Nat} {f : Nat → Nat → Bool}
    (per : Period m T) (hd : 0 < d) (hs : 0 < s) (eq : d*s*t = T)
    (all : blocks m d t s f a = true)
    (hn : 8 ≤ n) (ha : n%d = a) : f (n%T) (2^n % m) = true := by
  have hd' := Nat.mul_pos hd hs
  obtain ⟨i,hi,he⟩ := lift_index hd' per.pos eq (rfl : n%(d*s) = _)
  obtain ⟨j,hj,hf⟩ := lift_index hd hd' (rfl : d*s = _) ha
  have b : d*s ≤ F := Nat.le_trans (Nat.le_of_dvd per.pos ⟨t,eq.symm⟩) per.le
  have c : d ≤ F := Nat.le_trans (Nat.le_of_dvd hd' (Nat.dvd_mul_right d s)) b
  have h := Nat.mod_lt n hd
  change walk m (d*s) (p2 m (d*s)) (walk m d (p2 m d) f s) t a (start m a) = true at all
  have e := visit b (by omega) all i hi
  rw [bits m d (by omega)] at e
  have g := walk_at e j hj
  rw [hf, Nat.add_right_comm a (j*d) (i*(d*s))] at he
  rw [← he, per.shift hn] at g
  exact g

theorem has_mem {a : Nat} {xs : List Nat} (h : has a xs = true) : a ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    change (Nat.beq a x || has a xs) = true at h
    rw [Bool.or_eq_true,Nat.beq_eq] at h
    exact List.mem_cons.mpr (h.imp_right ih)

end
end Ones
