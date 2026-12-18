import Cantor.Cubic
import Cantor.Orbit

/-! Uniform four-time estimates with fixed shifts. -/
noncomputable section
namespace TritCantor.Quartets
open Finset Erdos406Lab.Pressure Orbit
open scoped Classical ENNReal

def indices (x : Z3) (B N u v w : ℕ) : Finset ℕ :=
  (Ico B (B+N)).filter (fun e => Clean (atTime x e) ∧ Clean (atTime x (e+u)) ∧
    Clean (atTime x (e+v)) ∧ Clean (atTime x (e+w)))

def target (a b c : ℕ) := family ({0,a,b,c} : Finset ℕ) powerForm

variable {x : Z3} {e u v w a b c B N n : ℕ} {t : ℝ}

theorem fixed (ha : 0 < a) (hb : a < b) (hc : b < c) (ht : DistanceRate 3 1 t) :
    ∃ C, Growth (target a b c) t C := by
  have k : 4 ≤ ({0,a,b,c} : Finset ℕ).card := by
    rw [card_insert_of_not_mem,card_insert_of_not_mem,card_insert_of_not_mem,card_singleton]
    all_goals simp; omega
  exact Paired.four_growth (power_valid _) k ht

theorem enters (hx : x ≠ 0) (he : Clean (atTime x e)) (h₁ : Clean (atTime x (e+u)))
    (h₂ : Clean (atTime x (e+v))) (h₃ : Clean (atTime x (e+w))) :
    atTime x e ∈ target (u/2) (v/2) (w/2) := by
  have aux (s : ℕ) (h : Clean (atTime x (e+s))) : Clean (powerForm (s/2) (atTime x e)) := by
    have h' : Clean (atTime x (e+2*(s/2))) := by rwa [← Orbit.even hx he h]
    simpa only [step4,Form.atPoint,powerForm,add_zero] using h'
  intro j hj
  change j ∈ ({0,u/2,v/2,w/2} : Finset ℕ) at hj
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl
  · simpa [Form.atPoint,powerForm] using he
  · exact aux u h₁
  · exact aux v h₂
  exact aux w h₃

theorem scales (hu : 0 < u) (hv : u < v) (hw : v < w) (ht : DistanceRate 3 1 t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Z3) (B N n : ℕ), x ≠ 0 → N ≤ 2*3^n →
      ((indices x B N u v w).card : ℝ) ≤ t^n * C := by
  by_cases h : ∃ (x : Z3) (B N : ℕ), x ≠ 0 ∧ (indices x B N u v w).Nonempty
  · obtain ⟨x,B,N,hx,e,he⟩ := h
    obtain ⟨_,h₀,h₁,h₂,h₃⟩ := mem_filter.mp he
    have a := Orbit.even hx h₀ h₁
    have b := Orbit.even hx h₀ h₂
    have c := Orbit.even hx h₀ h₃
    obtain ⟨C,hg⟩ := fixed (a:=u/2) (b:=v/2) (c:=w/2) (by omega) (by omega) (by omega) ht
    refine ⟨C,hg.1,?_⟩
    intro y A M n hy hlen
    refine le_trans ?_ (hg.2 (y.valuation.toNat+1) (3^y.valuation.toNat) n)
    apply Nat.cast_le.mpr
    have sub : (↑(indices y A M u v w) : Set ℕ) ⊆ ↑(Orbit.indices y A M u v) := by
      intro r hr
      obtain ⟨hm,i,j,k,_⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hm,i,j,k⟩
    apply card_le_card_of_injOn _ _ ((Orbit.inj hy hlen).mono sub)
    intro r hr
    obtain ⟨_,i,j,k,l⟩ := mem_filter.mp hr
    exact mem_boxes.mpr ⟨_,⟨enters hy i j k l,start_prefix hy i⟩,rfl⟩
  refine ⟨1,zero_lt_one,?_⟩
  intro x B N n hx _
  have hem : ¬ (indices x B N u v w).Nonempty := fun e => h ⟨x,B,N,hx,e⟩
  rw [not_nonempty_iff_eq_empty.mp hem,card_empty,Nat.cast_zero,mul_one]
  exact pow_nonneg ht.2.1.le n

open Real in
theorem uniform (hu : 0 < u) (hv : u < v) (hw : v < w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Z3) (B N : ℕ), x ≠ 0 → 0 < N →
      ((indices x B N u v w).card : ℝ) ≤ C *
        (((N+1)/2 : ℕ) : ℝ) ^ ((347934471317:ℝ)/10^12) := by
  obtain ⟨t,h,_⟩ := unique_distance_rate 3 (show (0:ℝ)<1 by norm_num)
  obtain ⟨C,hC,hg⟩ := scales hu hv hw h
  have hi := rate_one h
  have ht := h.2.1
  refine ⟨t*C,mul_pos ht hC,?_⟩
  intro x B N hx hn
  let m := (N+1)/2
  let k := Nat.log 3 m
  have hp : 1 ≤ m := by dsimp [m]; omega
  have h₁ : (3:ℝ)^k ≤ m := by exact_mod_cast Nat.pow_log_le_self 3 (show m ≠ 0 by omega)
  have h₂ : m < 3^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) m
  have hl : N ≤ 2*3^(k+1) := by dsimp [m] at h₂; omega
  have eq : ((3:ℝ)^k)^(logb 3 t) = t^k := by
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3),mul_comm,rpow_mul_natCast (by norm_num),
      rpow_logb (by norm_num) (by norm_num) ht]
  have he : t^k ≤ (m:ℝ)^((347934471317:ℝ)/10^12) := by
    rw [← eq]
    exact (rpow_le_rpow (by positivity) h₁ (logb_pos (by norm_num) hi).le).trans
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (Paired.decimal h).2.le)
  refine (hg x B N _ hx hl).trans ?_
  rw [pow_succ,mul_assoc,mul_comm (t^k)]
  exact mul_le_mul_of_nonneg_left he (mul_pos ht hC).le

def visits4 := {x : Z3 | ∃ e f g h : ℕ, e < f ∧ f < g ∧ g < h ∧ Clean (atTime x e) ∧
    Clean (atTime x f) ∧ Clean (atTime x g) ∧ Clean (atTime x h)}

theorem sampled (hx : x ∈ visits4) :
    ∃ e a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ atTime x e ∈ target a b c := by
  obtain ⟨e,f,g,h,ef,fg,gh,p,q,r,s⟩ := hx
  by_cases hz : x = 0
  · subst x
    refine ⟨0,1,2,3,by decide,by decide,by decide,?_⟩
    intro j _
    simpa [Form.atPoint,powerForm,atTime] using p
  have q' : Clean (atTime x (e+(f-e))) := by rwa [Nat.add_sub_of_le ef.le]
  have r' : Clean (atTime x (e+(g-e))) := by rwa [Nat.add_sub_of_le (ef.trans fg).le]
  have s' : Clean (atTime x (e+(h-e))) := by rwa [Nat.add_sub_of_le (by omega : e ≤ h)]
  have hu := Orbit.even hz p q'
  have hv := Orbit.even hz p r'
  have hw := Orbit.even hz p s'
  exact ⟨e,(f-e)/2,(g-e)/2,(h-e)/2,by omega,by omega,by omega,enters hz p q' r' s'⟩

theorem dyadic_pack (ht : DistanceRate 3 1 t) : packDim visits4 ≤ exponent t := by
  let A := {i : ℕ × ℕ × ℕ × ℕ // 0 < i.2.1 ∧ i.2.1 < i.2.2.1 ∧ i.2.2.1 < i.2.2.2}
  let U := fun i : A => {x : Z3 | atTime x i.val.1 ∈ target i.val.2.1 i.val.2.2.1 i.val.2.2.2}
  have h : visits4 ⊆ ⋃₀ Set.range U := by
    rw [Set.sUnion_range]
    intro x hx
    obtain ⟨e,a,b,c,ha,hb,hc,hy⟩ := sampled hx
    exact Set.mem_iUnion.mpr ⟨⟨(e,a,b,c),ha,hb,hc⟩,hy⟩
  refine iInf_le_of_le (Set.range U) (iInf_le_of_le (Set.countable_range U) (iInf_le_of_le h ?_))
  refine iSup_le ?_
  rintro ⟨Y,i,rfl⟩
  obtain ⟨C,hg⟩ := fixed i.property.1 i.property.2.1 i.property.2.2 ht
  exact pull hg (rate_one ht) i.val.1

end TritCantor.Quartets
