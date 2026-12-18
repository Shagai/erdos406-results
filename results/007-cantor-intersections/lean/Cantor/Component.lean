import Cantor.Recurrence

/-! The sextic root and the exact Hausdorff, packing, upper box and
Assouad dimensions of the component with slopes 1, 4 and 256. -/
noncomputable section
namespace TritCantor.Blocks
open scoped Classical ENNReal
open Real

def Rate (t : ℝ) := 1 < t ∧ t^5*(t-1) = 1
variable {s t : ℝ}

theorem increasing (hx : 1 < s) (h : s < t) : s^5*(s-1) < t^5*(t-1) := by
  have hp : 0 < s := by linarith
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (sub_lt_sub_right h 1) (pow_pos hp 5))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left hp.le h.le 5) (by linarith))

theorem unique (hs : Rate s) (ht : Rate t) : s = t := by
  rcases lt_trichotomy s t with h|h|h
  · exact False.elim ((increasing hs.1 h).ne (hs.2.trans ht.2.symm))
  · exact h
  exact False.elim ((increasing ht.1 h).ne (ht.2.trans hs.2.symm))

theorem rate : ∃! t : ℝ, Rate t := by
  let f := fun z : ℝ => z^5*(z-1)
  have hf : Continuous f := (continuous_id.pow 5).mul (continuous_id.sub continuous_const)
  obtain ⟨t,ht,h⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2) hf.continuousOn
    (show (1:ℝ) ∈ Set.Icc (f 1) (f 2) by constructor <;> norm_num [f])
  have hp : Rate t := by
    refine ⟨ht.1.lt_of_ne ?_,h⟩
    rintro rfl
    norm_num [f] at h
  exact ⟨t,hp,fun _ hs => unique hs hp⟩

theorem root (ht : Rate t) :
    1285199033245349 / 10^15 < t ∧ t < 1285199033245350 / 10^15 := by
  constructor
  · by_contra! h
    have e : t^5*(t-1) ≤ ((1285199033245349:ℝ)/10^15)^5*(1285199033245349/10^15-1) :=
      h.eq_or_lt.elim (fun e => by rw [e]) (fun hh => (increasing ht.1 hh).le)
    rw [ht.2] at e
    norm_num at e
  · by_contra! h
    have e : ((1285199033245350:ℝ)/10^15)^5*(1285199033245350/10^15-1) ≤ t^5*(t-1) :=
      h.eq_or_lt.elim (fun e => by rw [e]) (fun hh => (increasing (by norm_num) hh).le)
    rw [ht.2] at e
    norm_num at e

theorem bounds (ht : Rate t) (n : ℕ) :
    t^n ≤ (F n:ℝ) ∧ (F n:ℝ) ≤ t^(n+5) := by
  have hp := ht.1.le
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have h := pow_le_pow_right hp (show 0 ≤ 5 by decide)
      simpa [base] using h
    | succ n =>
      rw [recurrence,Nat.cast_add]
      obtain ⟨hl,hu⟩ := ih n (by omega)
      obtain ⟨hl',hu'⟩ := ih (n-5) (by omega)
      constructor
      · have h : t^n*(t-1) ≤ t^(n-5) := by
          calc
            _ ≤ t^(n-5+5)*(t-1) := mul_le_mul_of_nonneg_right
              (pow_le_pow_right hp (by omega)) (by linarith)
            _ = _ := by rw [pow_add,mul_assoc,ht.2,mul_one]
        rw [pow_succ]
        linarith only [hl,hl',h]
      · have h : (F (n-5):ℝ) ≤ t^n := by
          by_cases hn : 5 ≤ n
          · rwa [Nat.sub_add_cancel hn] at hu'
          rw [show n-5=0 by omega,base,Nat.cast_one]
          simpa using (pow_le_pow_right hp (Nat.zero_le n))
        have he : t^(n+1+5) = t^(n+5) + t^n := by
          rw [show n+1+5=n+5+1 by omega,pow_succ,pow_add t n 5]
          have h₀ := congrArg (fun a : ℝ => t^n * a) ht.2
          dsimp at h₀
          linarith only [h₀]
        rw [he]
        exact add_le_add hu h

theorem optimal (ht : Rate t) : Growth X t (t^5) ∧ Thick X t 1 := by
  have h := zero_lt_one.trans ht.1
  refine ⟨⟨pow_pos h 5,fun r p n => ?_⟩,⟨zero_lt_one,fun n => ?_⟩⟩
  · rw [← pow_add]
    exact (Nat.cast_le.mpr (below p r n)).trans (bounds ht n).2
  rw [mul_one]
  exact (bounds ht n).1

theorem dimensions (ht : Rate t) :
    dimH X = exponent t ∧ packDim X = exponent t ∧
    boxDim X = exponent t ∧ assouadDim X = exponent t :=
  same_dimensions ((optimal ht).1.assouad ht.1)
    (exact_dimension (optimal ht).1 (optimal ht).2 ht.1 isCompact)

theorem within : X ⊆ Orbit.dyadic := by
  intro x hx
  refine ⟨0,2,8,by decide,by decide,?_,?_,?_⟩
  · simpa [Orbit.atTime] using hx.1
  · rw [Orbit.atTime, show (2:Z3)^2 = 4 by norm_num]
    exact hx.2.1
  rw [Orbit.atTime, show (2:Z3)^8 = 256 by norm_num]
  exact hx.2.2

theorem interval (ht : Rate t) : exponent t ≤ dimH Orbit.dyadic :=
  (dimensions ht).1.ge.trans (dimH_mono within)

theorem exponent_bracket {t : ℝ} (ht : Rate t) :
    228391397607 / 10^12 < logb 3 t ∧ logb 3 t < 228391397608 / 10^12 := by
  have h0 : Bracket (log t) 1 0 (1285199033245349 / 10^15) (1285199033245350 / 10^15) := by
    refine ⟨by norm_num,by norm_num,?_⟩
    simp only [Nat.cast_one,Nat.cast_zero,one_mul,zero_mul,sub_zero]
    exact ⟨log_lt_log (by norm_num) (root ht).1,log_lt_log (zero_lt_one.trans ht.1) (root ht).2⟩
  have h1 := decimal_step 2 (1366033633924396/10^15) (1366033633924408/10^15) h0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h2 := decimal_step 2 (2514035555614175/10^15) (2514035555614397/10^15) h1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h3 := decimal_step 8 (1537248640964484/10^15) (1537248640965842/10^15) h2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h4 := decimal_step 3 (2729464269915025/10^15) (2729464269939138/10^15) h3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h5 := decimal_step 9 (1165957829097961/10^15) (1165957829200967/10^15) h4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h6 := decimal_step 1 (1547772673330942/10^15) (1547772674698316/10^15) h5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h7 := decimal_step 3 (2922186856100548/10^15) (2922186881916500/10^15) h6 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h8 := decimal_step 9 (2306686305749961/10^15) (2306686509533321/10^15) h7 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h9 := decimal_step 7 (1950008885262189/10^15) (1950010607991109/10^15) h8 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h10 := decimal_step 6 (1090531900243305/10^15) (1090541534549722/10^15) h9 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h11 := decimal_step 0 (2378941381189821/10^15) (2379151557172749/10^15) h10 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h12 := decimal_step 7 (2654536036150568/10^15) (2656882212431105/10^15) h11 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have lo := (log_pos (by norm_num : (1:ℝ) < 2654536036150568/10^15)).trans h12.2.2.1
  have hi := h12.2.2.2.trans (log_lt_log (by norm_num) (by norm_num : (2656882212431105:ℝ)/10^15 < 3))
  norm_num at lo hi
  have pos := log_pos (by norm_num : (1:ℝ) < 3)
  unfold logb
  rw [lt_div_iff pos, div_lt_iff pos]
  norm_num
  constructor <;> linarith only [lo,hi]

end TritCantor.Blocks
