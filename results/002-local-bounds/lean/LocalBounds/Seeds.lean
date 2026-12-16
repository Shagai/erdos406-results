import LocalBounds.Pruning

/-! Coverage of the initial scan, the period overlap, and the depth-19 roots. -/
namespace LocalBounds

def anchorInv (acc : List (Nat × Nat)) (p : Nat) : Prop :=
  (acc.Pairwise fun x y => y.1 ≤ x.1) ∧ ∀ a ∈ acc, a.1 < p

theorem anchorInv_step {acc : List (Nat × Nat)} {p : Nat}
    (h : anchorInv acc p) (a k : Nat) :
    anchorInv (if good (k+1) a then (p,a) :: acc else acc) (p+1) := by
  obtain ⟨sorted,bound⟩ := h
  split
  · refine ⟨List.pairwise_cons.mpr ⟨fun x hx => Nat.le_of_lt (bound x hx), sorted⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | ht
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (bound x ht)
  · exact ⟨sorted, fun x hx => Nat.lt_succ_of_lt (bound x hx)⟩

theorem anchors_sorted {acc : List (Nat × Nat)} {p : Nat}
    (h : anchorInv acc p) (a k n : Nat) :
    (anchorsAux k n p a acc).Pairwise fun x y => y.1 ≤ x.1 := by
  induction n generalizing p a acc with
  | zero => exact h.1
  | succ n ih =>
    rw [anchorsAux]
    exact ih (anchorInv_step h a k) _

theorem anchors_keep {v : Nat × Nat} {acc : List (Nat × Nat)} (h : v ∈ acc)
    (p a k n : Nat) : v ∈ anchorsAux k n p a acc := by
  induction n generalizing p a acc with
  | zero => exact h
  | succ n ih =>
    rw [anchorsAux]
    apply ih
    split
    · exact List.mem_cons_of_mem _ h
    · exact h

theorem anchors_mem (k n p a t : Nat) (eq : a = 4^p % 3^57)
    (lo : p ≤ t) (hi : t < p+n) (g : good (k+1) (4^t % 3^57) = true)
    (acc : List (Nat × Nat)) : (t,4^t % 3^57) ∈ anchorsAux k n p a acc := by
  induction n generalizing p a acc with
  | zero => omega
  | succ n ih =>
    rw [anchorsAux]
    by_cases e : p = t
    · subst p a
      apply anchors_keep
      rw [if_pos g]
      exact List.mem_cons_self
    · apply ih
      · rw [eq, Nat.mul_mod_mod, Nat.pow_succ' (m:=4) (n:=p)]
      · omega
      · omega

theorem seed_subset (k root : Nat) (as : List (Nat × Nat)) :
    ∀ t ∈ (seed k root as).positions, ∃ a, (t,a) ∈ as := by
  induction as with
  | nil => simp [seed, Rows.positions]
  | cons item as ih =>
    intro t ht
    change t ∈ (install k root item (seed k root as)).positions at ht
    simp only [install] at ht
    split at ht
    · rw [Rows.positions, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨item.2, List.mem_cons_self⟩
      · obtain ⟨a,ha⟩ := ih t ht
        exact ⟨a, List.mem_cons_of_mem _ ha⟩
    · obtain ⟨a,ha⟩ := ih t ht
      exact ⟨a, List.mem_cons_of_mem _ ha⟩

theorem seed_sorted {as : List (Nat × Nat)}
    (ord : as.Pairwise fun x y => y.1 ≤ x.1) (k root : Nat) :
    (seed k root as).Desc := by
  induction as with
  | nil => exact List.Pairwise.nil
  | cons item as ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    change (install k root item (seed k root as)).Desc
    simp only [install]
    split
    · refine Rows.desc_cons.mpr ⟨?_, ih tail⟩
      intro t ht
      obtain ⟨a,ha⟩ := seed_subset k root as t ht
      exact head _ ha
    · exact ih tail

theorem good_affine (d n a z : Nat) :
    good (d+n) (a + 3^d*z) = (good d a && good n (a/3^d + z)) := by
  rw [good_add, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
  rw [good_congr (show Cong (3^d) (a + 3^d*z) a from Nat.add_mul_mod_self_left ..)]

theorem rank_digits {k a i u : Nat} (hk : k ≤ 18)
    (h : good 57 ((1+3^(k+1)*(i + 3^(18-k)*u))*a) = true) :
    good (k+1) a = true ∧
    good (18-k) (a / 3^(k+1) + i*a) = true ∧
    good 38 ((((a / 3^(k+1) + i*a) / 3^(18-k)) % 3^38) + (a % 3^38)*u) = true := by
  rw [show (1+3^(k+1)*(i + 3^(18-k)*u))*a =
          a + 3^(k+1)*(i*a + 3^(18-k)*(a*u)) by grind,
      show 57 = (k+1)+((18-k)+38) by omega,
      good_affine, ← Nat.add_assoc, good_affine, Bool.and_eq_true, Bool.and_eq_true] at h
  refine ⟨h.1, h.2.1, ?_⟩
  rw [good_congr (Cong.add (show Cong (3^38) (_ % 3^38) _ from
       Nat.mod_mod ((a / 3^(k+1) + i*a) / 3^(18-k)) (3^38))
       (show Cong (3^38) (a % 3^38*u) (a*u) from Nat.mod_mul_mod ..))]
  exact h.2.2

theorem seed_mem {as : List (Nat × Nat)} {k root t a u : Nat}
    (mem : (t,a) ∈ as)
    (low : good (18-k) (a / 3^(k+1) + root*a) = true)
    (high : good 38 ((((a / 3^(k+1) + root*a) / 3^(18-k)) % 3^38) + (a % 3^38)*u) = true) :
    Rows.Active 38 u t (seed k root as) := by
  induction as with
  | nil => contradiction
  | cons head tail ih =>
    change Rows.Active 38 u t (install k root head (seed k root tail))
    rcases List.mem_cons.mp mem with rfl | ht
    · simp only [install, low, if_true]
      exact .inl ⟨rfl, high⟩
    · simp only [install]
      split
      · exact .inr (ih ht)
      · exact ih ht

theorem start_active {c : Case} (hk : c.k ≤ 18) {i u t : Nat}
    (bound : t < c.period + c.span)
    (h : good 57 ((1+3^(c.k+1)*(i+c.roots*u))*4^t) = true) :
    Rows.Active 38 u t (seed c.k i (anchors c)) := by
  rw [← good_congr (show Cong (3^57)
    ((1+3^(c.k+1)*(i+c.roots*u))*(4^t%3^57))
    ((1+3^(c.k+1)*(i+c.roots*u))*4^t) from Nat.mul_mod_mod ..)] at h
  obtain ⟨g,lo,hi⟩ := rank_digits hk (u := u) (i := i) h
  exact seed_mem (anchors_mem c.k _ 0 1 t (by decide) (Nat.zero_le t)
    (by simpa only [Nat.zero_add] using bound) g []) lo hi

end LocalBounds
