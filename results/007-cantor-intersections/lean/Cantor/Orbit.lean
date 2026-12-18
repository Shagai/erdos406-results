import Cantor.FourVisits

/-! Triple visits of an arbitrary nonzero 3-adic starting point.
The valuation moves the initial cylinder and never enters the constant. -/
noncomputable section
namespace TritCantor.Orbit
open Finset Erdos406Lab.Pressure
open scoped Classical ENNReal

def atTime (x : Z3) (e : ℕ) := (2:Z3)^e*x

def indices (x : Z3) (B N u v : ℕ) : Finset ℕ :=
  (Ico B (B+N)).filter (fun e => Clean (atTime x e) ∧
    Clean (atTime x (e+u)) ∧ Clean (atTime x (e+v)))

variable {x : Z3} {e f u v a b B N n : ℕ} {t C : ℝ}

theorem unit (d : ℕ) : ‖(2:Z3)^d‖ = 1 := by
  have h := norm_nat_val 2 (by decide)
  rw [padicValNat.eq_zero_of_not_dvd (by decide : ¬3 ∣ 2),rad_zero] at h
  norm_num at h
  rw [PadicInt.norm_pow,h,one_pow]

theorem size (x : Z3) (d : ℕ) : ‖atTime x d‖ = ‖x‖ := by
  rw [atTime,PadicInt.norm_mul,unit,one_mul]

theorem nonzero (hx : x ≠ 0) (d : ℕ) : atTime x d ≠ 0 := by
  rw [← norm_ne_zero_iff,size]
  exact norm_ne_zero_iff.mpr hx

theorem step (x : Z3) (e d : ℕ) : atTime x (e+d) = ↑((2:ℕ)^d)*atTime x e := by
  rw [atTime,atTime,add_comm,pow_add,mul_assoc,Nat.cast_pow,Nat.cast_ofNat]

theorem step4 (x : Z3) (e d : ℕ) : atTime x (e+2*d) = 4^d*atTime x e := by
  rw [step,pow_mul,show (2:ℕ)^2 = 4 by rfl,Nat.cast_pow,Nat.cast_ofNat]

theorem even (hx : x ≠ 0) (he : Clean (atTime x e)) (hf : Clean (atTime x (e+u))) :
    u = 2*(u/2) := by
  rw [step] at hf
  have hp : ¬ 3 ∣ 2^u := fun h => (by decide : ¬3 ∣ 2)
    ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)
  have eq := leading_unit (nonzero hx e) he hp hf
  by_contra h
  have h4 : 4^(u/2) % 3 = 1 := by
    have ht := four_pre (u/2)
    rw [← Nat.cast_ofNat (n:=4), ← Nat.cast_pow, nat_pre, pow_one] at ht
    exact ht
  rw [show u = 2*(u/2)+1 by omega,pow_succ,pow_mul,show (2:ℕ)^2 = 4 by rfl,
    Nat.mul_mod,h4] at eq
  contradiction

theorem start_prefix (hx : x ≠ 0) (hc : Clean (atTime x e)) :
    pre (atTime x e) (x.valuation.toNat+1) = 3^x.valuation.toNat := by
  let r := x.valuation.toNat
  have hi : dist (atTime x e) 0 = rad r := by rw [dist_zero_right,size,norm_scale hx]
  have hz (j) : pre 0 j = 0 := by simp [pre]
  have hu := (pre_eq.mpr hi.le).trans (hz r)
  have hne := (split_iff hi.le).mp hi
  have he : trit 0 r = 0 := by simp [trit,hz]
  have := hc r
  change pre (atTime x e) (r+1) = 3^r
  rw [pre_succ,hu,show trit (atTime x e) r = 1 by omega,mul_one,add_zero]

theorem different (hx : x ≠ 0) (he : Clean (atTime x e)) (hf : Clean (atTime x f))
    (hlt : e < f) (hlen : f-e < 2*3^n) :
    pre (atTime x e) (x.valuation.toNat+1+n) ≠ pre (atTime x f) (x.valuation.toNat+1+n) := by
  let d := (f-e)/2
  have h : f-e = 2*d := even (u:=f-e) hx he (by rwa [Nat.add_sub_of_le hlt.le])
  have hd : 0 < d := by omega
  intro heq
  have hu := pre_eq.mp heq
  rw [show f=e+2*d by omega,step4,dist_eq_norm,
    show atTime x e - 4^d*atTime x e = (1-4^d)*atTime x e by ring,
    PadicInt.norm_mul,size,norm_scale hx,mul_comm,← dist_eq_norm,add_assoc,rad_add] at hu
  have hw := le_of_mul_le_mul_left hu (rad_pos _)
  apply four_injective hd (n:=n) (by omega)
  rw [pow_zero]
  exact pre_eq.mpr hw

theorem inj (hx : x ≠ 0) (hlen : N ≤ 2*3^n) :
    Set.InjOn (fun e => pre (atTime x e) (x.valuation.toNat+1+n))
      (↑(indices x B N u v) : Set ℕ) := by
  intro a ha b hb eq
  obtain ⟨h,he,_⟩ := mem_filter.mp ha
  obtain ⟨g,hf,_⟩ := mem_filter.mp hb
  rw [mem_Ico] at h g
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (different hx he hf h (n:=n) (by omega) eq)
  · exact h
  · exact False.elim (different hx hf he h (n:=n) (by omega) eq.symm)

def target (a b : ℕ) := triple (powerForm 0) (powerForm a) (powerForm b)

theorem enters (he : Clean (atTime x e)) (h₁ : Clean (atTime x (e+2*a)))
    (h₂ : Clean (atTime x (e+2*b))) : atTime x e ∈ target a b := by
  rw [step4] at h₁ h₂
  simp only [target,mem_triple, Form.atPoint,powerForm,pow_zero,one_mul,add_zero]
  exact ⟨he,h₁,h₂⟩

theorem cover (hx : x ≠ 0) (he : Clean (atTime x e))
    (h₁ : Clean (atTime x (e+u))) (h₂ : Clean (atTime x (e+v))) :
    atTime x e ∈ target (u/2) (v/2) := by
  exact enters he (by rwa [← even hx he h₁]) (by rwa [← even hx he h₂])

theorem fixed (ha : 0 < a) (hb : a < b) (ht : DistanceRate 2 1 t) :
    ∃ C : ℝ, Growth (target a b) (Saving.improved t) C :=
  Delay.all_powers (a:=0) (b:=a) (c:=b) rfl rfl rfl ha.ne (ha.trans hb).ne hb.ne ht

theorem scales (hu : 0 < u) (hv : u < v) (ht : DistanceRate 2 1 t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Z3) (B N n : ℕ), x ≠ 0 → N ≤ 2*3^n →
      ((indices x B N u v).card : ℝ) ≤ (Saving.improved t)^n * C := by
  by_cases h : ∃ (x : Z3) (B N : ℕ), x ≠ 0 ∧ (indices x B N u v).Nonempty
  · obtain ⟨x,B,N,hx,e,he⟩ := h
    obtain ⟨_,h₀,h₁,h₂⟩ := mem_filter.mp he
    have := even hx h₀ h₁
    have := even hx h₀ h₂
    obtain ⟨C,hg⟩ := fixed (a:=u/2) (b:=v/2) (by omega) (by omega) ht
    refine ⟨C,hg.1,?_⟩
    intro y A M n hy hlen
    refine le_trans ?_ (hg.2 (y.valuation.toNat+1) (3^y.valuation.toNat) n)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn _ _ (inj hy hlen)
    intro r hr
    obtain ⟨_,h₀,h₁,h₂⟩ := mem_filter.mp hr
    exact mem_boxes.mpr ⟨_,⟨cover hy h₀ h₁ h₂,start_prefix hy h₀⟩,rfl⟩
  refine ⟨1,zero_lt_one,?_⟩
  intro x B N n hx _
  have hem : ¬ (indices x B N u v).Nonempty := fun e => h ⟨x,B,N,hx,e⟩
  rw [not_nonempty_iff_eq_empty.mp hem,card_empty,Nat.cast_zero,mul_one]
  exact pow_nonneg (zero_le_one.trans (Saving.improved_gt_one ht).le) n


open Real in
theorem uniform (hu : 0 < u) (hv : u < v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Z3) (B N : ℕ), x ≠ 0 → 0 < N →
      ((indices x B N u v).card : ℝ) ≤ C *
        (((N+1)/2 : ℕ) : ℝ) ^ ((37618:ℝ)/100000) := by
  obtain ⟨t,h,_⟩ := unique_distance_rate 2 (show (0:ℝ)<1 by norm_num)
  obtain ⟨C,hC,hg⟩ := scales hu hv h
  have hi := Saving.improved_gt_one h
  have ht := zero_lt_one.trans hi
  refine ⟨Saving.improved t*C,mul_pos ht hC,?_⟩
  intro x B N hx hn
  let m := (N+1)/2
  let k := Nat.log 3 m
  have hp : 1 ≤ m := by dsimp [m]; omega
  have h₁ : (3:ℝ)^k ≤ m := by exact_mod_cast Nat.pow_log_le_self 3 (show m ≠ 0 by omega)
  have h₂ : m < 3^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) m
  have hl : N ≤ 2*3^(k+1) := by dsimp [m] at h₂; omega
  have eq : ((3:ℝ)^k)^(logb 3 (Saving.improved t)) = (Saving.improved t)^k := by
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3),mul_comm,rpow_mul_natCast (by norm_num),
      rpow_logb (by norm_num) (by norm_num) ht]
  have he : (Saving.improved t)^k ≤ (m:ℝ)^((37618:ℝ)/100000) := by
    rw [← eq]
    exact (rpow_le_rpow (by positivity) h₁ (logb_pos (by norm_num) hi).le).trans
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (Saving.improved_exponent h).le)
  refine (hg x B N _ hx hl).trans ?_
  rw [pow_succ,mul_assoc,mul_comm ((Saving.improved t)^k)]
  exact mul_le_mul_of_nonneg_left he (mul_pos ht hC).le

/-- Pulling back a cylinder cover by multiplication by a power of two
preserves the number of occupied prefix classes at the root. -/
theorem pull {X : Set Z3} (hg : Growth X t C) (ht : 1 < t) (e : ℕ) :
    boxDim {y : Z3 | atTime y e ∈ X} ≤ exponent t := by
  refine iInf_le_of_le t (iInf_le_of_le ht (iInf_le_of_le ⟨C,hg.1,?_⟩ le_rfl))
  intro n
  obtain ⟨S,hs,he,hi⟩ := representatives {y : Z3 | atTime y e ∈ X} n
  rw [← he]
  refine le_trans ?_ (hg.global_bound n)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun y => pre (atTime y e) n)
  · exact fun y hy => mem_boxes.mpr ⟨atTime y e,hs hy,rfl⟩
  · intro y hy z hz heq
    apply hi hy hz
    change pre (atTime y e) n = pre (atTime z e) n at heq
    rwa [pre_eq,atTime,atTime,dist_eq_norm,← mul_sub,PadicInt.norm_mul,unit,
      one_mul,← dist_eq_norm,← pre_eq] at heq

def dyadic := {x : Z3 | ∃ e f g : ℕ, e < f ∧ f < g ∧ Clean (atTime x e) ∧
    Clean (atTime x f) ∧ Clean (atTime x g)}

theorem sampled {x : Z3} (hx : x ∈ dyadic) :
    ∃ e a b : ℕ, 0 < a ∧ a < b ∧ atTime x e ∈ target a b := by
  obtain ⟨e,f,g,hef,hfg,he,hf,hg⟩ := hx
  by_cases hx : x = 0
  · subst x
    have hz (n : ℕ) : Clean (atTime 0 n) := by simpa [atTime] using he
    exact ⟨0,1,2,by decide,by decide,enters (e:=0) (a:=1) (b:=2) (hz 0) (hz 2) (hz 4)⟩
  have h₁ : Clean (atTime x (e+(f-e))) := by rwa [Nat.add_sub_of_le hef.le]
  have h₂ : Clean (atTime x (e+(g-e))) := by rwa [Nat.add_sub_of_le (hef.trans hfg).le]
  have hu := even hx he h₁
  have hv := even hx he h₂
  refine ⟨e,(f-e)/2,(g-e)/2,by omega,by omega,?_⟩
  exact cover (u:=f-e) (v:=g-e) hx he h₁ h₂

theorem dyadic_pack : packDim dyadic ≤ ENNReal.ofReal (37618/100000) := by
  let A := {i : ℕ × ℕ × ℕ // 0 < i.2.1 ∧ i.2.1 < i.2.2}
  let U := fun i : A => {x : Z3 | atTime x i.val.1 ∈ target i.val.2.1 i.val.2.2}
  have h : dyadic ⊆ ⋃₀ Set.range U := by
    rw [Set.sUnion_range]
    intro x hx
    obtain ⟨e,a,b,ha,hb,hy⟩ := sampled hx
    exact Set.mem_iUnion.mpr ⟨⟨(e,a,b),ha,hb⟩,hy⟩
  refine iInf_le_of_le (Set.range U) (iInf_le_of_le (Set.countable_range U) (iInf_le_of_le h ?_))
  refine iSup_le ?_
  rintro ⟨Y,i,rfl⟩
  obtain ⟨t,ht,_⟩ := unique_distance_rate 2 (show (0:ℝ)<1 by norm_num)
  obtain ⟨C,hg⟩ := fixed i.property.1 i.property.2 ht
  exact (pull hg (Saving.improved_gt_one ht) i.val.1).trans
    (ENNReal.ofReal_le_ofReal (Saving.improved_exponent ht).le)

end TritCantor.Orbit
