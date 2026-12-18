import Contracts

/- The extremal Hausdorff dimension. The statement uses Mathlib's 3-adic integers and
   Hausdorff dimension directly. A finite set indexes distinct slopes. A
   function on the slopes supplies the offsets, with no restrictions.
   In the example the slopes and the zero offsets are explicit. -/
noncomputable section
open Finset
open scoped Classical ENNReal

namespace Maximum

theorem sharp (J : ℕ) (lo : 2 ≤ J) (hi : J ≤ 6) :
    ∃! t : ℝ, 0 < t ∧ 2 < t^2 ∧ (t^2-2)*t^(2*J-3) = 1 ∧
    (∀ (S : Finset ℤ_[3]) (b : ℤ_[3] → ℤ_[3]), S.card = J →
      (∀ a ∈ S, (PadicInt.toZModPow 1 a).val = 1) →
      dimH {x : ℤ_[3] | ∀ a ∈ S, ∀ i : ℕ,
        (PadicInt.toZModPow (i+1) (a*x + b a)).val / 3^i ≤ 1} ≤
          ENNReal.ofReal (Real.logb 3 t)) ∧
    (let T := insert (1 : ℤ_[3])
        ((range (J-1)).image (fun i : ℕ => (1 : ℤ_[3]) + 3^(2*i+1)))
     T.card = J ∧ (∀ a ∈ T, (PadicInt.toZModPow 1 a).val = 1) ∧
     dimH {x : ℤ_[3] | ∀ a ∈ T, ∀ i : ℕ,
       (PadicInt.toZModPow (i+1) (a*x)).val / 3^i ≤ 1} =
         ENNReal.ofReal (Real.logb 3 t)) := by
  let d := J-1
  have hd : 0 < d := by omega
  have h5 : d ≤ 5 := by omega
  have hJ : d+1 = J := by omega
  have expId : 2*d-1 = 2*J-3 := by omega
  obtain ⟨t,ht,unique⟩ :=
    Erdos406Lab.Pressure.unique_distance_rate d (by norm_num : (0:ℝ)<1)
  have eq : (t^2-2)*t^(2*J-3) = 1 := by
    rw [← expId, show t^2-2=t^2-1-1 by ring]
    exact ht.2.2.2
  have upper (S : Finset ℤ_[3]) (b : ℤ_[3] → ℤ_[3]) (hs : S.card = J)
      (unit : ∀ a ∈ S, (PadicInt.toZModPow 1 a).val = 1) :
      dimH {x : ℤ_[3] | ∀ a ∈ S, ∀ i : ℕ,
        (PadicInt.toZModPow (i+1) (a*x + b a)).val / 3^i ≤ 1} ≤
          ENNReal.ofReal (Real.logb 3 t) := by
    have norm (a : ℤ_[3]) (ha : a ∈ S) : ‖a‖ = 1 := by
      have h : TritCantor.pre a 1 = 1 := unit a ha
      have h0 : TritCantor.pre 0 1 = 0 := by simp [TritCantor.pre]
      rw [← dist_zero_right, ← TritCantor.rad_zero]
      refine le_antisymm (TritCantor.pre_eq.mp (by simp)) (le_of_not_gt ?_)
      intro small
      have z := TritCantor.pre_eq.mpr (TritCantor.next_lt.mp small)
      rw [show 0+1=1 by rfl,h,h0] at z
      contradiction
    let F : ℤ_[3] → TritCantor.Form := fun a =>
      if ha : a ∈ S then ⟨a,b a,norm a ha⟩ else TritCantor.identityForm
    have slope (a : ℤ_[3]) (ha : a ∈ S) : (F a).slope = a := by
      simp only [F,dif_pos ha]
    have hv : TritCantor.Valid S F := by
      constructor
      · intro a ha a' ha' e
        exact (slope a ha).symm.trans (e.trans (slope a' ha'))
      · intro a ha
        rw [slope a ha]
        exact unit a ha
    have bound := TritCantor.Normalized.prefactor hv hd h5 (by omega) ht
      (M := (TritCantor.Levels S F).sup id) (fun _ hk => Finset.le_sup (f:=id) hk)
    refine le_trans (dimH_mono ?_) (bound.dimension (TritCantor.rate_one ht))
    intro x hx a ha
    simpa only [TritCantor.Form.atPoint,F,dif_pos ha] using
      (show TritCantor.Clean (a*x+b a) from hx a ha)
  refine ⟨t,⟨ht.2.1,by linarith only [ht.2.2.1],eq,upper,?_⟩,?_⟩
  · let A : ℕ → ℤ_[3] := fun i => 1 + 3^(2*i+1)
    let U := (range d).image A
    let T := insert (1:ℤ_[3]) U
    have castA (i : ℕ) : (TritCantor.special i : ℤ_[3]) = A i := by
      simp only [TritCantor.special,A,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
    have inj : Function.Injective A := by
      intro i j he
      rw [← castA,← castA] at he
      exact TritCantor.special_inj (Nat.cast_injective he)
    have h1 : (1:ℤ_[3]) ∉ U := by
      intro h
      obtain ⟨i,_,e⟩ := mem_image.mp h
      rw [← castA,← Nat.cast_one] at e
      have he := Nat.cast_injective e
      have : 0 < (3:ℕ)^(2*i+1) := by positivity
      unfold TritCantor.special at he
      omega
    have card : T.card = J := by
      rw [show T = insert (1:ℤ_[3]) U by rfl,card_insert_of_not_mem h1,
        show U = (range d).image A by rfl,card_image_of_injective _ inj,card_range,hJ]
    have residues : ∀ a ∈ T, (PadicInt.toZModPow 1 a).val = 1 := by
      intro a ha
      change TritCantor.pre a 1 = 1
      rcases mem_insert.mp ha with rfl|h
      · rw [← Nat.cast_one,TritCantor.nat_pre]
        decide
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      rw [← castA,TritCantor.nat_pre,TritCantor.special,pow_one,Nat.add_mod,
        Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))]
    refine ⟨card,residues,le_antisymm ?_ ?_⟩
    · simpa only [add_zero] using upper T (fun _ => 0) card residues
    · change TritCantor.exponent t ≤ _
      rw [← TritCantor.odd_dimension hd (by decide : 0 < 1) ht]
      apply dimH_mono
      intro x hx a ha
      change TritCantor.Clean (a*x)
      change a ∈ T at ha
      rcases mem_insert.mp ha with rfl|h
      · rw [one_mul]
        exact hx.1
      obtain ⟨i,hi',rfl⟩ := mem_image.mp h
      have hi'' : (↑(2*i+1:ℕ) : ℤ) ∈ Erdos406Lab.Pressure.odds d 1 :=
        mem_image.mpr ⟨i,hi',by simp⟩
      have hc := hx.2 _ hi''
      rw [Int.toNat_natCast] at hc
      exact hc
  · rintro r ⟨pos,big,p,_⟩
    apply unique
    refine ⟨by norm_num,pos,by linarith only [big],?_⟩
    rwa [expId,show r^2-1-1=r^2-2 by ring]

end Maximum

#print axioms Maximum.sharp
