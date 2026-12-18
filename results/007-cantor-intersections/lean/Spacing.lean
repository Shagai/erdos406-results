import Cantor.Special

/-! Minimum spacings for the three simultaneous hits at offsets 0, 2 and 8.
Each entry certifies one occupied cylinder. The recurrence bounds how many
there can be, so a verified list of that cardinality exhausts them. -/
namespace TritCantor.Spacing
open Finset Blocks Orbit
open scoped Classical

/- The accumulator represents z * b^a modulo M. -/
noncomputable def power (M : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, z => z
  | k+1, b, a, z =>
    power M k (b*b%M) (a/2) (if a%2 = 0 then z else z*b%M)

theorem power_spec (M k b a z : ℕ) (small : a < 2^k) :
    power M k b a z ≡ z * b^a [MOD M] := by
  induction k generalizing a b z with
  | zero =>
    have h : a = 0 := by rw [pow_zero] at small; omega
    simp only [power,h,pow_zero,mul_one]
    exact Nat.ModEq.refl _
  | succ k ih =>
    rw [pow_succ] at small
    rw [power]
    apply (ih _ _ _ (by omega)).trans
    have sq := Nat.ModEq.pow (a/2) (Nat.mod_modEq (b*b) M)
    split
    · apply ((Nat.ModEq.refl z).mul sq).trans
      have h : b^a = (b*b)^(a/2) := by
        rw [← pow_two,← pow_mul,show 2*(a/2)=a by omega]
      rw [h]
    · apply ((Nat.mod_modEq (z*b) M).mul sq).trans
      have h : b^a = b * (b*b)^(a/2) := by
        rw [← pow_two,← pow_mul,← pow_succ',show 2*(a/2)+1=a by omega]
      rw [h,mul_assoc]

/-- A successful reduction writes the represented integer using the two
    branches of the triple intersection. Failure need not decide membership. -/
noncomputable def sparse : ℕ → ℕ → Bool
  | 0, y => y == 0
  | k+1, y =>
    if y = 0 then true
    else if y%3 = 0 then sparse k (y/3)
    else y%729 == 1 && sparse k (y/729)

theorem sparse_mem (k y : ℕ) (h : sparse k y) : (y : Z3) ∈ X := by
  induction k generalizing y with
  | zero =>
    simp only [sparse,beq_iff_eq] at h
    rw [h,Nat.cast_zero]
    exact contains_zero
  | succ k ih =>
    rw [sparse] at h
    split at h
    · next e => simpa only [e,Nat.cast_zero] using contains_zero
    split at h
    · next e =>
        have f := Nat.mod_add_div y 3
        rw [e,zero_add] at f
        have u : (y : Z3) = 3*(↑(y/3 : ℕ) : Z3) := by
          exact_mod_cast f.symm
        rw [u,Blocks.zero]
        exact ih _ h
    · rw [Bool.and_eq_true,beq_iff_eq] at h
      have f := Nat.mod_add_div y 729
      rw [h.1] at f
      have u : (y : Z3) = 1+3^6*(↑(y/729 : ℕ) : Z3) := by
        rw [show (3:Z3)^6 = 729 by norm_num]
        exact_mod_cast f.symm
      rw [u,Blocks.one]
      exact ih _ h.2

noncomputable def test (m a : ℕ) : Bool :=
  let y := power (3^(m+1)) (2*m+1) 4 a 1 % 3^(m+1)
  y%729 == 1 && sparse (m+1) y

theorem test_sound {m a : ℕ} (ha : a < 3^m) (h : test m a) :
    pre ((4:Z3)^a) (m+1) ∈ boxes (X ∩ cylinder 6 1) (m+1) := by
  have little : a < 2^(2*m+1) := by
    rw [pow_succ,pow_mul]
    have := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) m
    omega
  have eq := power_spec (3^(m+1)) (2*m+1) 4 a 1 little
  rw [one_mul] at eq
  let y := 4^a % 3^(m+1)
  change power _ _ _ _ _ % _ = y at eq
  unfold test at h
  dsimp only at h
  rw [eq,Bool.and_eq_true,beq_iff_eq] at h
  refine mem_boxes.mpr ⟨(y:Z3),⟨sparse_mem _ _ h.2,?_⟩,?_⟩
  · change pre (y:Z3) 6 = 1
    rw [nat_pre]
    exact h.1
  · rw [nat_pre,← Nat.cast_ofNat (n:=4),← Nat.cast_pow,nat_pre]
    exact Nat.mod_mod _ _

/-- In a half-open block [lo,hi), certify k admissible exponents for base
    four. Each has room for a gap of g up to the next one or the endpoint.
    The global endpoint is the period, so this covers the circular gap. -/
def Segment (m g lo hi k : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card = k ∧
    (∀ a ∈ S, lo ≤ a ∧ a+g ≤ hi ∧ a < 3^m ∧
      pre ((4:Z3)^a) (m+1) ∈ boxes (X ∩ cylinder 6 1) (m+1)) ∧
    ∀ a ∈ S, ∀ b ∈ S, a < b → a+g ≤ b

variable {m g lo mid hi k i j : ℕ}

theorem glue (hg : 0 < g) (hl : lo ≤ mid) (hh : mid ≤ hi)
    (left : Segment m g lo mid i) (right : Segment m g mid hi j) :
    Segment m g lo hi (i+j) := by
  obtain ⟨A,a,hA,gA⟩ := left
  obtain ⟨B,b,hB,gB⟩ := right
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro u hu hv
    have := (hA u hu).2.1
    have := (hB u hv).1
    omega
  refine ⟨A ∪ B,by rw [card_union_of_disjoint hd,a,b],?_,?_⟩
  · intro u hu
    rcases mem_union.mp hu with h|h
    · obtain ⟨p,q,r⟩ := hA u h
      exact ⟨p,q.trans hh,r⟩
    · obtain ⟨p,q,r⟩ := hB u h
      exact ⟨hl.trans p,q,r⟩
  · intro u hu v hv lt
    rcases mem_union.mp hu with a|a <;> rcases mem_union.mp hv with b|b
    · exact gA u a v b lt
    · exact (hA _ a).2.1.trans (hB _ b).1
    · have := (hA _ b).2.1
      have := (hB _ a).1
      omega
    · exact gB u a v b lt

noncomputable def check (m g hi : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | l, a::as => decide (l ≤ a) && decide (a+g ≤ hi) && decide (a < 3^m) &&
      test m a && check m g hi (a+g) as

theorem checked (m g lo hi : ℕ) (L : List ℕ) (hg : 0 < g)
    (h : check m g hi lo L) : Segment m g lo hi L.length := by
  induction L generalizing lo with
  | nil => exact ⟨∅,by simp,by simp,by simp⟩
  | cons a as ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hl,hh⟩,ha⟩,good⟩,rest⟩ := h
    have left : Segment m g lo (a+g) 1 := by
      refine ⟨{a},card_singleton _,?_,?_⟩
      · simpa only [mem_singleton,forall_eq] using
          (show lo ≤ a ∧ a+g ≤ a+g ∧ a < 3^m ∧ _ from ⟨hl,le_rfl,ha,test_sound ha good⟩)
      · simp
    rw [List.length_cons,Nat.add_comm]
    exact glue hg (by omega) hh left (ih _ rest)

/-- Compute just the number of prefixes, with an explicit recursion budget. -/
noncomputable def total : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _+1, 0 => 1
  | j+1, n+1 => total j n + total j (n-5)

theorem total_eq {j n : ℕ} (h : n ≤ j) : total j n = F n := by
  induction j generalizing n with
  | zero => rw [show n=0 by omega,base,total]
  | succ j ih =>
    cases n with
    | zero => rw [base,total]
    | succ a =>
      rw [total,recurrence,ih (n:=a) (by omega),ih (n:=a-5) (by omega)]

/-- Every occupied unit prefix is represented by the certified list.
    The number of verified, distinct images reaches the cylinder upper bound. -/
theorem exhaust (hm : 5 ≤ m) (full : total (m-5) (m-5) = k)
    (h : Segment m g 0 (3^m) k) :
    ∃ S : Finset ℕ, (∀ a ∈ S, a+g ≤ 3^m ∧ a < 3^m) ∧
      (∀ a ∈ S, ∀ b ∈ S, a < b → a+g ≤ b) ∧
      ∀ y ∈ X, pre y 6 = 1 → ∃ a ∈ S, pre ((4:Z3)^a) (m+1) = pre y (m+1) := by
  obtain ⟨S,card,good,gaps⟩ := h
  let f := fun a : ℕ => pre ((4:Z3)^a) (m+1)
  have small (a : ℕ) (ha : a ∈ S) := (good a ha).2.2.1
  have inj : Set.InjOn f ↑S := by
    intro a ha b hb e
    have u := small a ha
    have v := small b hb
    dsimp only [f] at e
    rw [Nat.add_comm m 1] at e
    rcases lt_trichotomy a b with lt|eq|gt
    · exact False.elim (four_injective lt (n:=m) (by omega) e)
    · exact eq
    · exact False.elim (four_injective gt (n:=m) (by omega) e.symm)
  have eq : S.image f = boxes (X ∩ cylinder 6 1) (m+1) := by
    apply eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      exact (good a ha).2.2.2
    · rw [card_image_iff.mpr inj,card,← full,total_eq le_rfl,show m+1=6+(m-5) by omega]
      exact below _ _ _
  refine ⟨S,fun a ha => ⟨(good a ha).2.1,small a ha⟩,gaps,?_⟩
  intro y hy hr
  have u : pre y (m+1) ∈ boxes (X ∩ cylinder 6 1) (m+1) :=
    mem_boxes.mpr ⟨y,⟨hy,hr⟩,rfl⟩
  rw [← eq] at u
  exact mem_image.mp u

theorem strip {x : Z3} {e : ℕ} (hx : x ≠ 0) (h : atTime x e ∈ X) :
    ∃ y ∈ X, pre y 6 = 1 ∧ atTime x e = 3^x.valuation.toNat*y := by
  let r := x.valuation.toNat
  have hz : pre (atTime x e) r = 0 := by
    have he : dist (atTime x e) 0 = rad r := by rw [dist_zero_right,size,norm_scale hx]
    exact (pre_eq.mpr he.le).trans (by simp [pre])
  obtain ⟨y,hy,eq⟩ := tail r h
  rw [hz,Nat.cast_zero,zero_add] at eq
  refine ⟨y,hy,?_,eq⟩
  have hr : pre (atTime x e) (r+6) = 3^r := residue hx h
  have he : pre (atTime x e) (r+6) = 3^r * pre y 6 := by
    rw [eq]
    simpa using join_pre (a:=0) (d:=r) (by positivity) y 6
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^r)
    (he.symm.trans (hr.trans (Nat.mul_one _).symm))

theorem gap (hm : 5 ≤ m) (full : total (m-5) (m-5) = k)
    (cert : Segment m g 0 (3^m) k) {x : Z3} (hx : x ≠ 0) {e f : ℕ}
    (lt : e < f) (he : atTime x e ∈ X) (hf : atTime x f ∈ X) :
    2*g ≤ f-e := by
  obtain ⟨S,bounds,gaps,cover⟩ := exhaust hm full cert
  let d := (f-e)/2
  have diff : f-e = 2*d := Orbit.even (u:=f-e) hx he.1 (by
    rw [Nat.add_sub_of_le lt.le]
    exact hf.1)
  by_contra small
  obtain ⟨y,hy,py,ey⟩ := strip hx he
  obtain ⟨z,hz,pz,ez⟩ := strip hx hf
  have yz : z = 4^d*y := by
    apply mul_left_cancel₀ (pow_ne_zero x.valuation.toNat (by norm_num : (3:Z3) ≠ 0))
    rw [← ez,show f=e+2*d by omega,step4,ey]
    ring
  obtain ⟨a,ha,ua⟩ := cover y hy py
  obtain ⟨b,hb,ub⟩ := cover z hz pz
  have pref : pre ((4:Z3)^(d+a)) (m+1) = pre ((4:Z3)^b) (m+1) := by
    rw [ub,yz,pow_add,pre_eq,dist_eq_norm,← mul_sub,PadicInt.norm_mul,four_unit,one_mul,
        ← dist_eq_norm]
    exact pre_eq.mp ua
  rw [Nat.add_comm m 1] at pref
  have := (bounds a ha).1
  have := (bounds b hb).2
  have eq : d+a=b := by
    rcases lt_trichotomy (d+a) b with h|h|h
    · exact False.elim (four_injective h (n:=m) (by omega) pref)
    · exact h
    · exact False.elim (four_injective h (n:=m) (by omega) pref.symm)
  have := gaps a ha b hb (by omega)
  omega

end TritCantor.Spacing
