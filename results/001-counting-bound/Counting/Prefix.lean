import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-! Ternary digits of a 3-adic integer, translated intervals and the finite prefix map. -/
noncomputable section
namespace Erdos406.Counting

/-- Canonical representative modulo the first `k` trits. -/
def prefixVal (x : ℤ_[3]) (k : ℕ) : ℕ := (PadicInt.toZModPow k x).val

/-- Digit in position `i`, starting with the units digit. -/
def trit (x : ℤ_[3]) (i : ℕ) : ℕ := prefixVal x (i + 1) / 3^i

def Clean (x : ℤ_[3]) : Prop := ∀ i, trit x i ≤ 1

noncomputable def cleanCount (u : ℤ_[3]) (a X : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico a (a+X)).filter (fun n => Clean (u * 2^n))).card

theorem cleanCount_le_length (u : ℤ_[3]) (a X : ℕ) : cleanCount u a X ≤ X := by
  classical
  unfold cleanCount
  simpa using Finset.card_filter_le (Finset.Ico a (a+X)) (fun n => Clean (u * 2^n))

theorem prefixVal_compat (x : ℤ_[3]) {j k : ℕ} (h : j ≤ k) :
    prefixVal x k % 3^j = prefixVal x j := by
  have hc := PadicInt.cast_toZModPow j k h x
  rw [ZMod.cast_eq_val] at hc
  exact (ZMod.val_natCast _).symm.trans (congrArg ZMod.val hc)

theorem prefixVal_three_mul (x : ℤ_[3]) (i : ℕ) :
    prefixVal (3*x) (i+1) = 3 * prefixVal x i := by
  have hc := prefixVal_compat x (Nat.le_succ i)
  unfold prefixVal at hc ⊢
  rw [map_mul, show PadicInt.toZModPow (i+1) (3 : ℤ_[3]) = ((3 : ℕ) : ZMod (3^(i+1))) by exact map_natCast _ 3,
    ← ZMod.natCast_zmod_val (PadicInt.toZModPow (i+1) x), ← Nat.cast_mul, ZMod.val_natCast]
  generalize (PadicInt.toZModPow (i+1) x).val = r at *
  rw [pow_succ', Nat.mul_mod_mul_left, hc]

theorem trit_three_mul_succ (x : ℤ_[3]) (i : ℕ) :
    trit (3*x) (i+1) = trit x i := by
  simp [trit, prefixVal_three_mul, pow_succ' _ i, Nat.mul_div_mul_left]

theorem trit_three_mul_zero (x : ℤ_[3]) : trit (3*x) 0 = 0 := by
  have h : prefixVal x 0 < 3^0 := ZMod.val_lt _
  rw [trit, prefixVal_three_mul]
  omega

theorem clean_three_mul_iff (x : ℤ_[3]) : Clean (3*x) ↔ Clean x := by
  constructor
  · intro h i
    simpa only [trit_three_mul_succ] using h (i+1)
  · intro h i
    cases i with
    | zero => simp [trit_three_mul_zero]
    | succ i => exact (trit_three_mul_succ x i).symm ▸ h i

theorem clean_three_pow_mul_iff (x : ℤ_[3]) (v : ℕ) : Clean (3^v*x) ↔ Clean x := by
  induction v with
  | zero => simp
  | succ v ih => simpa only [pow_succ', mul_assoc, clean_three_mul_iff] using ih

theorem cleanCount_unitCoeff {u : ℤ_[3]} (hu : u ≠ 0) (a X : ℕ) :
    cleanCount u a X = cleanCount (PadicInt.unitCoeff hu) a X := by
  classical
  unfold cleanCount
  congr 1
  apply Finset.filter_congr
  intro n _
  conv_lhs => rw [PadicInt.unitCoeff_spec hu, mul_comm (PadicInt.unitCoeff hu : ℤ_[3]), mul_assoc]
  exact clean_three_pow_mul_iff _ _

theorem cleanCount_translate (u : ℤ_[3]) (a X : ℕ) :
    cleanCount u a X = cleanCount (u*2^a) 0 X := by
  classical
  unfold cleanCount
  rw [zero_add]
  apply Finset.card_bij (fun n _ => n-a)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
    obtain ⟨⟨ha, hx⟩, hclean⟩ := hn
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    simpa only [mul_assoc, ← pow_add, Nat.add_sub_of_le ha] using hclean
  · intro m hm n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm hn
    omega
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Ico] at hm
    refine ⟨a+m, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, by simpa only [pow_add, ← mul_assoc] using hm.2⟩


/-- The unit linear coefficient in the lift of the principal generator. -/
theorem four_lift_coefficient (h : ℕ) :
    ∃ c : ℕ, 4^(3^h) = 1 + (3 * 3^h) * c ∧ c % 3 = 1 := by
  induction h with
  | zero => exact ⟨1, by decide, rfl⟩
  | succ h ih =>
    obtain ⟨c, hc, hm⟩ := ih
    refine ⟨c + 3 * (3^h*c^2 + (3^h)^2*c^3), ?_, ?_⟩
    · rw [pow_succ, pow_mul, hc]
      ring
    · omega

theorem four_order (h : ℕ) : orderOf (4 : ZMod (3 * 3^h)) = 3^h := by
  cases h with
  | zero => rw [show (4 : ZMod (3 * 3^0)) = 1 by decide, orderOf_one, pow_zero]
  | succ h =>
    obtain ⟨c, hc, hm⟩ := four_lift_coefficient h
    obtain ⟨d, hd, _⟩ := four_lift_coefficient (h+1)
    let q : ℕ := 3^h
    apply orderOf_eq_prime_pow
    · intro he
      have hn : ((4^(3^h) : ℕ) : ZMod (3 * 3^(h+1))) = 1 := by exact_mod_cast he
      rw [hc, Nat.cast_add, Nat.cast_one, add_right_eq_self, ZMod.natCast_zmod_eq_zero_iff_dvd] at hn
      have hdiv : (3*q)*3 ∣ (3*q)*c := by simpa only [q, pow_succ, mul_assoc] using hn
      have : 3 ∣ c := (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 3*q)) hdiv
      omega
    · have hv : ((3 * 3^(h+1) : ℕ) : ZMod (3 * 3^(h+1))) = 0 :=
        (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 (dvd_refl _)
      have hn : ((4^(3^(h+1)) : ℕ) : ZMod (3 * 3^(h+1))) = 1 := by
        rw [hd, Nat.cast_add, Nat.cast_one, Nat.cast_mul, hv, zero_mul, add_zero]
      exact_mod_cast hn

/-- The prefix word indexed by an exponent modulo its full period. -/
def prefixCode (h : ℕ) (p : Fin (3^h)) : Fin (3^h) :=
  ⟨(4^p.val % (3*3^h)) / 3, (Nat.div_lt_iff_lt_mul (by decide)).2
      ((Nat.mod_lt _ (by positivity)).trans_le (by rw [Nat.mul_comm]))⟩

theorem pow_mod_three (p : ℕ) : 4^p % 3 = 1 := by
  have he : 4 ≡ 1 [MOD 3] := by decide
  simpa only [one_pow, Nat.ModEq] using he.pow p

theorem prefixCode_spec (h : ℕ) (p : Fin (3^h)) :
    4^p.val % (3*3^h) = 1 + 3*(prefixCode h p).val := by
  have h₁ : (4^p.val % (3*3^h)) % 3 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), pow_mod_three]
  change 4^p.val % (3*3^h) = 1 + 3 * ((4^p.val % (3*3^h)) / 3)
  omega

theorem prefixCode_bijective (h : ℕ) : Function.Bijective (prefixCode h) := by
  suffices hi : Function.Injective (prefixCode h) from ⟨hi, Finite.surjective_of_injective hi⟩
  intro p r he
  apply Fin.ext
  apply pow_injOn_Iio_orderOf (x := (4 : ZMod (3 * 3^h)))
  · simpa only [Set.mem_Iio, four_order] using p.isLt
  · simpa only [Set.mem_Iio, four_order] using r.isLt
  · have hm : 4^p.val % (3*3^h) = 4^r.val % (3*3^h) := by
      rw [prefixCode_spec h p, prefixCode_spec h r, he]
    exact_mod_cast (ZMod.natCast_eq_natCast_iff' _ _ _).2 hm

theorem exists_unique_prefix_exponent {h d : ℕ} (hd : d < 3^h) :
    ∃! p : Fin (3^h), 4^p.val % (3*3^h) = 1 + 3*d := by
  obtain ⟨p, hp⟩ := (prefixCode_bijective h).surjective (⟨d, hd⟩ : Fin (3^h))
  refine ⟨p, ?_, ?_⟩
  · dsimp only
    rw [prefixCode_spec, hp]
  ·
    intro e he
    change 4^e.val % (3*3^h) = 1 + 3*d at he
    apply (prefixCode_bijective h).injective
    rw [hp]
    apply Fin.ext
    change (prefixCode h e).val = d
    rw [prefixCode_spec] at he
    omega


private theorem first_order_pow (w c m : ℕ) :
    ∃ k : ℕ, (1+w*c)^m = 1 + w*c*m + w^2*k := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + c^2*m + w*c*k, ?_⟩
    rw [pow_succ, hk]
    ring

/-- Translation of an exponent written as `p + q*m` to its upper digit word.
The two exact integer decompositions are supplied by `four_lift_coefficient` and
`prefixCode_spec`. -/
theorem affine_lift {q p c A e : ℕ} (hq : 0 < q)
    (hc : 4^q = 1+(3*q)*c) (hp : 4^p = A+(3*q)*e) (m z : ℕ) :
    4^(p+q*m) ≡ A+(3*q)*z [MOD (3*q)*q] ↔ e+A*c*m ≡ z [MOD q] := by
  obtain ⟨k, hk⟩ := first_order_pow (3*q) c m
  have hex : 4^(p+q*m) = A + (3*q)*(e+A*c*m)
    + ((3*q)*q) * (3*(A*k + e*c*m + (3*q)*e*k)) := by
    rw [pow_add, pow_mul, hp, hc, hk]
    ring
  have hstep : 4^(p+q*m) ≡ A+(3*q)*(e+A*c*m) [MOD (3*q)*q] := by
    rw [hex, Nat.ModEq, Nat.add_mul_mod_self_left]
  constructor
  · intro ht
    exact (Nat.ModEq.mul_left_cancel' (by positivity : 3*q ≠ 0))
      (Nat.ModEq.add_left_cancel' A (hstep.symm.trans ht))
  · intro ht
    exact hstep.trans ((ht.mul_left' (3*q)).add_left A)

theorem prefix_affine_lift (h : ℕ) (p : Fin (3^h)) (m z : ℕ) {c : ℕ}
    (hc : 4^(3^h) = 1+(3*3^h)*c) :
    4^(p.val+3^h*m) ≡ 1+3*(prefixCode h p).val+(3*3^h)*z [MOD (3*3^h)*3^h] ↔
    4^p.val/(3*3^h)+(1+3*(prefixCode h p).val)*c*m ≡ z [MOD 3^h] := by
  apply affine_lift (by positivity) hc
  rw [← prefixCode_spec, Nat.mod_add_div]

/-- The denominator of the inverse slope is a unit, including the trivial one-element ring. -/
def slopeUnit (h d c : ℕ) (hc : c % 3 = 1) : (ZMod (3^h))ˣ :=
  ZMod.unitOfCoprime ((1+3*d)*c) (by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_mul_iff_left]
    constructor <;> apply Nat.Coprime.symm <;>
      apply (Nat.prime_three.coprime_iff_not_dvd).2 <;> omega)

theorem prefix_inverse_lift (h : ℕ) (p : Fin (3^h)) (m z : ℕ) {c : ℕ}
    (hc : 4^(3^h) = 1+(3*3^h)*c) (hu : c%3=1) :
    4^(p.val+3^h*m) ≡ 1+3*(prefixCode h p).val+(3*3^h)*z [MOD (3*3^h)*3^h] ↔
    (m : ZMod (3^h)) =
      ((slopeUnit h (prefixCode h p).val c hu)⁻¹ : (ZMod (3^h))ˣ) *
        ((z : ZMod (3^h)) - (4^p.val/(3*3^h) : ℕ)) := by
  rw [prefix_affine_lift _ _ _ _ hc, ← ZMod.natCast_eq_natCast_iff]
  let u := slopeUnit h (prefixCode h p).val c hu
  have hus : (u : ZMod (3^h)) = ((1+3*(prefixCode h p).val)*c : ℕ) :=
    ZMod.coe_unitOfCoprime _ _
  change _ ↔ _ = (↑u⁻¹ : ZMod (3^h)) * _
  rw [Nat.cast_add, Nat.cast_mul, ← hus, ← eq_sub_iff_add_eq']
  constructor
  · intro he
    rw [← he, ← mul_assoc, Units.inv_mul, one_mul]
  · intro he
    rw [he, ← mul_assoc, Units.mul_inv, one_mul]


/-- A low-to-high binary choice of each ternary digit. -/
abbrev Word (h : ℕ) := Fin h → Bool

def wordVal {h : ℕ} (w : Word h) : ℕ :=
  ∑ j, if w j then 3^j.val else 0

def wordOf (x : ℤ_[3]) (o h : ℕ) : Word h := fun j => decide (trit x (o+j.val) = 1)

theorem wordVal_lt {h : ℕ} (w : Word h) : wordVal w < 3^h := by
  induction h with
  | zero => simp [wordVal]
  | succ h ih =>
    have hlo := ih (fun i => w i.castSucc)
    rw [wordVal, Fin.sum_univ_castSucc, pow_succ]
    simp only [Fin.coe_castSucc, Fin.val_last]
    simp only [wordVal] at hlo
    split <;> omega

theorem prefixVal_succ (x : ℤ_[3]) (i : ℕ) :
    prefixVal x (i+1) = prefixVal x i + 3^i * trit x i := by
  rw [← prefixVal_compat x (Nat.le_succ i), trit, Nat.mod_add_div]

theorem prefixVal_chunk (x : ℤ_[3]) (o h : ℕ) :
    prefixVal x (o+h) = prefixVal x o + 3^o * ∑ j : Fin h, 3^j.val * trit x (o+j.val) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [← Nat.add_assoc, prefixVal_succ, ih, Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, pow_add]
    ring

theorem clean_prefix_chunk {x : ℤ_[3]} (hx : Clean x) (o h : ℕ) :
    prefixVal x (o+h) = prefixVal x o + 3^o * wordVal (wordOf x o h) := by
  rw [prefixVal_chunk, wordVal]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  simp only [wordOf, decide_eq_true_eq]
  split_ifs with ht
  · simp [ht]
  · have hn := hx (o+j.val)
    have hz : trit x (o+j.val) = 0 := by omega
    simp [hz]

theorem clean_two_blocks {x : ℤ_[3]} (hx : Clean x) (hx1 : prefixVal x 1 = 1) (h : ℕ) :
    prefixVal x (2*h+1) =
      1+3*wordVal (wordOf x 1 h)+(3*3^h)*wordVal (wordOf x (1+h) h) := by
  rw [show 2*h+1 = (1+h)+h by omega, clean_prefix_chunk hx (1+h) h, clean_prefix_chunk hx 1 h,
    hx1, pow_add, pow_one]

theorem principal_log (h : ℕ) {x : ℤ_[3]} (hx : prefixVal x 1 = 1) :
    ∃ e : Fin (3^h), 4^e.val % (3*3^h) = prefixVal x (h+1) := by
  have hs : prefixVal x (h+1) % 3 = 1 := by
    simpa only [pow_one, hx] using prefixVal_compat x (j := 1) (k := h+1) (by omega)
  have hh : prefixVal x (h+1) < 3*3^h := by
    rw [← pow_succ']
    exact ZMod.val_lt _
  obtain ⟨p,hp,_⟩ := exists_unique_prefix_exponent (d := prefixVal x (h+1)/3) (h := h)
    ((Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa only [mul_comm] using hh))
  refine ⟨p, hp.trans ?_⟩
  omega


abbrev residue (x : ℤ_[3]) : ZMod 3 := PadicInt.toZModPow 1 x

private theorem residue_mul_two (x : ℤ_[3]) (n : ℕ) :
    residue (x * 2^n) = residue x * (2 : ZMod 3)^(n%2) := by
  have hn : (2 : ZMod 3)^n = 2^(n%2) := by
    calc
      _ = (2 : ZMod 3)^(n%2+2*(n/2)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, show (2 : ZMod 3)^2 = 1 by decide, one_pow, mul_one]
  simpa only [residue, map_mul, map_pow, map_ofNat] using congrArg ((residue x) * ·) hn

theorem surviving_parity (u : ℤ_[3]ˣ) :
    ∃ r : Fin 2, prefixVal ((u : ℤ_[3])*2^r.val) 1 = 1 ∧
      ∀ n : ℕ, Clean ((u : ℤ_[3])*2^n) → n%2=r.val := by
  have hr : residue (u : ℤ_[3]) ≠ 0 := (show IsUnit (residue (u : ℤ_[3])) from u.isUnit.map (PadicInt.toZModPow 1)).ne_zero
  have hfinite : ∀ y : ZMod 3, y ≠ 0 → ∃ r : Fin 2,
      y*2^r.val=1 ∧ ∀ i : Fin 2, y*2^i.val=1 → i=r := by decide
  obtain ⟨r,hr₁,hr₂⟩ := hfinite _ hr
  refine ⟨r, ?_, ?_⟩
  · change (residue ((u : ℤ_[3])*2^r.val)).val = 1
    rw [residue_mul_two, Nat.mod_eq_of_lt r.isLt, hr₁]
    rfl
  · intro n hn
    let i : Fin 2 := ⟨n%2, Nat.mod_lt _ (by decide)⟩
    suffices he : residue (u : ℤ_[3])*2^i.val=1 from congrArg Fin.val (hr₂ i he)
    have hh := hn 0
    change (residue ((u : ℤ_[3])*2^n)).val / 1 ≤ 1 at hh
    rw [residue_mul_two, Nat.div_one] at hh
    have hne : residue (u : ℤ_[3])*(2 : ZMod 3)^(n%2) ≠ 0 :=
      mul_ne_zero hr (pow_ne_zero _ (by decide))
    have htwo : ∀ y : ZMod 3, y.val ≤ 1 → y ≠ 0 → y=1 := by decide
    exact htwo _ hh hne


theorem four_mod_iff (h a b : ℕ) :
    4^a ≡ 4^b [MOD 3*3^h] ↔ a ≡ b [MOD 3^h] := by
  have ha := pow_mod_orderOf (4 : ZMod (3*3^h)) a
  have hb := pow_mod_orderOf (4 : ZMod (3*3^h)) b
  rw [four_order] at ha hb
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  constructor
  · intro he
    apply pow_injOn_Iio_orderOf (x := (4 : ZMod (3*3^h)))
    · rw [Set.mem_Iio, four_order]
      exact Nat.mod_lt _ (by positivity)
    · rw [Set.mem_Iio, four_order]
      exact Nat.mod_lt _ (by positivity)
    · exact ha.trans (he.trans hb.symm)
  · intro he
    exact ha.symm.trans (he ▸ hb)

theorem prefixVal_mul_four (x : ℤ_[3]) (k s : ℕ) :
    prefixVal (x*4^s) k = (prefixVal x k*4^s) % 3^k := by
  unfold prefixVal
  rw [map_mul, map_pow, map_ofNat, ZMod.val_mul,
    show (4 : ZMod (3^k))^s = ((4^s : ℕ) : ZMod (3^k)) by norm_cast, ZMod.val_natCast,
    Nat.mul_mod_mod]

def liftCoeff (h : ℕ) := (four_lift_coefficient h).choose

theorem liftCoeff_spec (h : ℕ) :
    4^(3^h) = 1+(3*3^h)*liftCoeff h ∧ liftCoeff h % 3 = 1 :=
  (four_lift_coefficient h).choose_spec

/-- The discrete logarithm of a lower clean word. -/
def lowExponent {h : ℕ} (w : Word h) : Fin (3^h) :=
  ((prefixCode_bijective h).surjective ⟨wordVal w, wordVal_lt w⟩).choose

theorem lowExponent_spec {h : ℕ} (w : Word h) :
    (prefixCode h (lowExponent w)).val = wordVal w :=
  congrArg Fin.val ((prefixCode_bijective h).surjective ⟨wordVal w, wordVal_lt w⟩).choose_spec

def slope {h : ℕ} (w : Word h) : (ZMod (3^h))ˣ :=
  (slopeUnit h (wordVal w) (liftCoeff h) (liftCoeff_spec h).2)⁻¹

def offset {h : ℕ} (w : Word h) : ℕ := 4^(lowExponent w).val / (3*3^h)

/-- High exponent block indexed by two clean ternary words. -/
def block (h : ℕ) (w : Word h × Word h) : ZMod (3^h) :=
  (slope w.1 : ZMod (3^h)) * ((wordVal w.2 : ZMod (3^h)) - (offset w.1 : ℕ))

theorem block_of_pow {h t : ℕ} (w : Word h × Word h)
    (ht : 4^t ≡ 1+3*wordVal w.1+(3*3^h)*wordVal w.2 [MOD (3*3^h)*3^h]) :
    ((t / 3^h : ℕ) : ZMod (3^h)) = block h w := by
  let q := 3^h
  let p := lowExponent w.1
  have hp := prefixCode_spec h p
  rw [show (prefixCode h p).val = wordVal w.1 from lowExponent_spec _] at hp
  have hp₁ : 4^p.val ≡ 1+3*wordVal w.1 [MOD 3*q] := by
    exact (Nat.mod_modEq _ _).symm.trans (hp ▸ Nat.ModEq.rfl)
  have hred := ht.of_dvd (dvd_mul_right (3*q) q)
  have ht₁ : 4^t ≡ 1+3*wordVal w.1 [MOD 3*q] := by
    refine hred.trans ?_
    simp [Nat.ModEq, Nat.add_mul_mod_self_left]
  have ht₂ := (four_mod_iff h t p.val).1 (ht₁.trans hp₁.symm)
  have hpo : t % q = p.val := by
    exact Eq.trans ht₂ (Nat.mod_eq_of_lt p.isLt)
  have ht₃ : p.val + q*(t/q) = t := by rw [← hpo, Nat.mod_add_div]
  have hh := (prefix_inverse_lift h p (t/q) (wordVal w.2) (liftCoeff_spec h).1
      (liftCoeff_spec h).2)
  rw [show (prefixCode h p).val = wordVal w.1 from lowExponent_spec _, ht₃] at hh
  exact hh.mp ht


def orbitWords (h : ℕ) (x : ℤ_[3]) : Word h × Word h :=
  (wordOf x 1 h, wordOf x (1+h) h)

theorem unit_orbit_chart (h : ℕ) (u : ℤ_[3]ˣ) :
    ∃ r e : ℕ, ∀ n, Clean ((u : ℤ_[3])*2^n) →
      n%2 = r ∧
      4^(e+n/2) ≡ 1+3*wordVal (orbitWords h ((u : ℤ_[3])*2^n)).1 +
      (3*3^h)*wordVal (orbitWords h ((u : ℤ_[3])*2^n)).2 [MOD (3*3^h)*3^h] := by
  obtain ⟨r, h₁, hpar⟩ := surviving_parity u
  let x := (u : ℤ_[3])*2^r.val
  obtain ⟨e,he⟩ := principal_log (2*h) h₁
  have hM : 3*3^(2*h) = (3*3^h)*3^h := by rw [two_mul, pow_add, mul_assoc]
  have hK : 3^(2*h+1) = (3*3^h)*3^h := by rw [pow_succ', hM]
  rw [hM] at he
  have hbase : 4^e.val ≡ prefixVal x (2*h+1) [MOD (3*3^h)*3^h] :=
    (Nat.mod_modEq _ _).symm.trans (he ▸ Nat.ModEq.rfl)
  refine ⟨r.val, e.val, ?_⟩
  intro n hn
  have hr := hpar n hn
  refine ⟨hr, ?_⟩
  have hx : (u : ℤ_[3])*2^n = x*4^(n/2) := by
    dsimp [x]
    rw [← hr, mul_assoc, show (4 : ℤ_[3])=2^2 by norm_num, ← pow_mul, ← pow_add, Nat.mod_add_div]
  have hunit : prefixVal ((u : ℤ_[3])*2^n) 1 = 1 := by
    change (residue ((u : ℤ_[3])*2^n)).val = 1
    change (residue ((u : ℤ_[3])*2^r.val)).val = 1 at h₁
    rw [residue_mul_two, hr]
    simpa only [residue_mul_two, Nat.mod_eq_of_lt r.isLt] using h₁
  have hclean := clean_two_blocks hn hunit h
  change 4^(e.val+n/2) ≡ 1+3*wordVal (wordOf ((u : ℤ_[3])*2^n) 1 h) +
      (3*3^h)*wordVal (wordOf ((u : ℤ_[3])*2^n) (1+h) h) [MOD (3*3^h)*3^h]
  rw [← hclean, hx, prefixVal_mul_four, hK, pow_add]
  exact (hbase.mul_right _).trans (Nat.mod_modEq _ _).symm

theorem cleanCount_le_blocks {u : ℤ_[3]} (hu : u ≠ 0) (a X h : ℕ)
    (hX : X ≤ (3^h)^2) :
    ∃ e : ℕ, ∀ (P : ZMod (3^h) → Prop) [DecidablePred P],
      (∀ s < X, P (((e+s)/3^h : ℕ) : ZMod (3^h))) →
      cleanCount u a X ≤ (Finset.univ.filter (fun w : Word h × Word h => P (block h w))).card := by
  classical
  rw [cleanCount_translate, cleanCount_unitCoeff (mul_ne_zero hu (pow_ne_zero _ (by norm_num)))]
  let v := PadicInt.unitCoeff (mul_ne_zero hu (pow_ne_zero a (by norm_num : (2:ℤ_[3]) ≠ 0)))
  obtain ⟨r,e,hchart⟩ := unit_orbit_chart h v
  refine ⟨e, ?_⟩
  intro P _ hP
  unfold cleanCount
  rw [zero_add]
  let f := fun n : ℕ => orbitWords h ((v : ℤ_[3])*2^n)
  apply Finset.card_le_card_of_injOn f
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico] at hn
    have he := (hchart n hn.2).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← block_of_pow _ he]
    exact hP (n/2) (by omega)
  · intro n hn m hm heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn hm
    obtain ⟨hrn,htn⟩ := hchart n hn.2
    obtain ⟨hrm,htm⟩ := hchart m hm.2
    change orbitWords h ((v : ℤ_[3])*2^n) = orbitWords h ((v : ℤ_[3])*2^m) at heq
    rw [heq] at htn
    have hss := htn.trans htm.symm
    have hM : 3*3^(2*h) = (3*3^h)*3^h := by rw [two_mul, pow_add, mul_assoc]
    rw [← hM] at hss
    have hc := Nat.ModEq.add_left_cancel' e ((four_mod_iff (2*h) _ _).1 hss)
    change n/2 % 3^(2*h) = m/2 % 3^(2*h) at hc
    have hpow : 3^(2*h) = (3^h)^2 := by rw [Nat.mul_comm 2 h, pow_mul]
    rw [hpow, Nat.mod_eq_of_lt (by omega : n/2 < (3^h)^2),
      Nat.mod_eq_of_lt (by omega : m/2 < (3^h)^2)] at hc
    omega

end Erdos406.Counting
