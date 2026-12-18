import Contracts

/- Direct formulations in terms of 3-adic residues and ordinary digits. -/
noncomputable section
open Finset
open scoped Classical ENNReal

namespace Readback

/-- Ordinary nonzero starting integers, with digits stated literally. -/
theorem integers (u v : ℕ) (hu : 0 < u) (hv : u < v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m B N : ℕ), 0 < m → 0 < N →
      (((Ico B (B+N)).filter (fun e => Nat.digits 3 (m*2^e) ⊆ [0,1] ∧
        Nat.digits 3 (m*2^(e+u)) ⊆ [0,1] ∧ Nat.digits 3 (m*2^(e+v)) ⊆ [0,1])).card : ℝ)
        ≤ C * (((N+1)/2 : ℕ) : ℝ) ^ ((37618:ℝ)/100000) := by
  obtain ⟨C,hC,h⟩ := VIIProbes.multipliers u v hu hv
  refine ⟨C,hC,?_⟩
  intro m B N hm hn
  have hm' : (m : ℤ_[3]) ≠ 0 := by exact_mod_cast hm.ne'
  simpa only [← TritCantor.digit_bridge,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm] using
    h m B N hm' hn

/-- A concrete fixed-length estimate with no dependency on the multiplier. -/
theorem six (x : ℤ_[3]) (hx : x ≠ 0) (B : ℕ) :
    ((Ico B (B+118098)).filter (fun e =>
     (∀ i, (PadicInt.toZModPow (i+1) (2^e*x)).val / 3^i ≤ 1) ∧
     (∀ i, (PadicInt.toZModPow (i+1) (2^(e+2)*x)).val / 3^i ≤ 1) ∧
     (∀ i, (PadicInt.toZModPow (i+1) (2^(e+8)*x)).val / 3^i ≤ 1))).card ≤ 6 := by
  have h := VIIProbes.orbitExact x B 118098 10 hx (by decide)
  have hf : TritCantor.Blocks.F 5 = 6 := by
    have step (i : ℕ) (hi : i ≤ 5) :
        TritCantor.Blocks.F (i+1) = TritCantor.Blocks.F i + 1 := by
      rw [TritCantor.Blocks.recurrence, Nat.sub_eq_zero_of_le hi, TritCantor.Blocks.base]
    rw [step 4 (by decide),step 3 (by decide),step 2 (by decide),step 1 (by decide),
        step 0 (by decide), TritCantor.Blocks.base]
  exact le_trans h hf.le

/-- Literal natural digits for the starting point 1. -/
theorem sixPowers (B : ℕ) :
    ((Ico B (B+118098)).filter (fun e =>
      Nat.digits 3 (2^e) ⊆ [0,1] ∧ Nat.digits 3 (2^(e+2)) ⊆ [0,1] ∧
      Nat.digits 3 (2^(e+8)) ⊆ [0,1])).card ≤ 6 := by
  simpa only [← VIIProbes.digits,Nat.cast_pow,Nat.cast_ofNat,mul_one] using
    six 1 one_ne_zero B

/-- A direct dimension equality for the attaining example in the abstract. -/
theorem example28 :
    ∃ t : ℝ, 1 < t ∧ t*(t-1)*(t^2-1) = 1 ∧
      dimH {x : ℤ_[3] | ∀ i,
        (PadicInt.toZModPow (i+1) x).val / 3^i ≤ 1 ∧
        (PadicInt.toZModPow (i+1) (4*x)).val / 3^i ≤ 1 ∧
        (PadicInt.toZModPow (i+1) (28*x)).val / 3^i ≤ 1} =
        ENNReal.ofReal (Real.logb 3 t) := by
  obtain ⟨t,ht,_⟩ := Erdos406Lab.Pressure.unique_distance_rate 2 (by norm_num : (0:ℝ)<1)
  have g := VIIProbes.root t ht
  refine ⟨t,lt_trans (by norm_num) g.1,g.2.2,?_⟩
  have h := VIIProbes.attaining 1 t (by decide) ht
  rw [show (1:ℤ_[3])+3^1 = 4 by norm_num,
      show (1:ℤ_[3])+3^(3*1) = 28 by norm_num] at h
  simpa only [TritCantor.Clean,TritCantor.trit,TritCantor.pre,forall_and] using h

/-- The finite-visit dimension with the complete digit condition written out. -/
theorem sixDimension :
    ∃ t : ℝ, 0 < t ∧ 2 < t^2 ∧ (t^2-2)*t^9 = 1 ∧
      dimH {x : ℤ_[3] | ∃ S : Finset ℕ, 1 ∈ S ∧ (∀ a ∈ S, a%3=1) ∧ 6 ≤ S.card ∧
        ∀ a ∈ S, ∀ i : ℕ, (PadicInt.toZModPow (i+1) ((a:ℤ_[3])*x)).val / 3^i ≤ 1} =
        ENNReal.ofReal (Real.logb 3 t) := by
  obtain ⟨t,ht,_⟩ := Erdos406Lab.Pressure.unique_distance_rate 5 (by norm_num : (0:ℝ)<1)
  have he : (t^2-1-1)*t^9 = 1 := ht.2.2.2
  refine ⟨t,ht.2.1,by linarith [ht.2.2.1],?_,(VIIProbes.exactSixth t ht).1⟩
  rwa [show t^2-2=t^2-1-1 by ring]

/-- The product statement on ordinary natural powers of two. -/
theorem ordinaryProduct (S T : Finset ℕ) (m : ℕ) (ho : 0 ∈ S)
    (hits : ∀ e ∈ T, ∀ s ∈ S, Nat.digits 3 (2^(e+s)) ⊆ [0,1]) :
    (T.image (· % (2*3^m))).card * (S.image (· % (2*3^m))).card ≤ 2^m := by
  apply VIIProbes.residueProduct S T m 1 one_ne_zero ho
  intro e he s hs
  simpa only [← TritCantor.digit_bridge,Nat.cast_pow,Nat.cast_ofNat,mul_one] using hits e he s hs

/-- The numerical bound also holds with any nonzero natural multiplier. -/
theorem largeInterval (m : ℕ) (hm : 0 < m) (S : Finset ℕ) (B : ℕ)
    (ho : 0 ∈ S) (hc : 6 ≤ (S.image (· % 54)).card) :
    ((Ico B (B+411782264189298)).filter (fun e =>
      ∀ s ∈ S, Nat.digits 3 (m * 2^(e+s)) ⊆ [0,1])).card ≤ 121400 := by
  obtain ⟨t,ht,_⟩ := Erdos406Lab.Pressure.unique_distance_rate 5 (by norm_num : (0:ℝ)<1)
  have hn : (m : ℤ_[3]) ≠ 0 := by exact_mod_cast hm.ne'
  have h := VIIProbes.refined S 5 3 t m B 411782264189298 27 (by decide) (by decide)
    ho hc ht hn (by decide)
  have hdiv : 2^3 / (S.image (· % (2*3^3))).card ≤ 1 := by
    change 8 / (S.image (· % 54)).card ≤ 1
    by_contra! ne
    have z := (Nat.le_div_iff_mul_le (by omega : 0 < (S.image (· % 54)).card)).mp
      (show 2 ≤ 8 / (S.image (· % 54)).card by omega)
    omega
  have hk : t < (142842271:ℝ)/10^8 := (TritCantor.Extra.root5 ht).2.trans (by norm_num)
  have u := pow_le_pow_left ht.2.1.le hk.le 27
  have v : (1:ℝ)*(((142842271:ℝ)/10^8)^27*2^3) < 121401 := by norm_num
  have hi := ht.2.1
  have a := h.trans_lt ((mul_le_mul (Nat.cast_le_one.mpr hdiv)
    (mul_le_mul_of_nonneg_right u (by positivity)) (by positivity) zero_le_one).trans_lt v)
  have b := Nat.cast_lt.mp (show _ < ((121401:ℕ) : ℝ) by exact_mod_cast a)
  exact Nat.le_of_lt_succ (by
    simpa only [← TritCantor.digit_bridge,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm] using b)

end Readback

#print axioms Readback.integers
#print axioms Readback.six
#print axioms Readback.sixPowers
#print axioms Readback.example28
#print axioms Readback.sixDimension
#print axioms Readback.ordinaryProduct
#print axioms Readback.largeInterval
