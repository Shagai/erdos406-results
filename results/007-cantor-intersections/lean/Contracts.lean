import Cantor

/- Public mathematical interfaces, compiled in a separate client module. -/
open TritCantor Erdos406Lab.Pressure Finset
open scoped Classical ENNReal Topology
namespace VIIProbes

theorem digits :
    ∀ x : ℕ, (∀ i, (PadicInt.toZModPow (i+1) (x : ℤ_[3])).val / 3^i ≤ 1) ↔
      Nat.digits 3 x ⊆ [0,1] :=
  digit_bridge

theorem root :
    ∀ t : ℝ, DistanceRate 2 1 t →
      1512876396864 / 10^12 < t ∧ t < 1512876396865 / 10^12 ∧
      t * (t-1) * (t^2-1) = 1 :=
  fun _ h => ⟨(root_bracket h).1,(root_bracket h).2,polynomial h⟩

theorem maximum :
    ∃! t : ℝ, DistanceRate 2 1 t ∧ t * (t-1) * (t^2-1) = 1 ∧
      IsGreatest (spectrum (fun _ _ _ => True)) (ENNReal.ofReal (Real.logb 3 t)) ∧
      IsGreatest (spectrum homogeneous) (ENNReal.ofReal (Real.logb 3 t)) :=
  main_result

theorem affine :
    ∀ (a b c u v w : ℤ_[3]) (t : ℝ), ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 →
      a ≠ b → a ≠ c → b ≠ c → pre a 1 = 1 → pre b 1 = 1 → pre c 1 = 1 →
      DistanceRate 2 1 t →
      dimH {x : ℤ_[3] | (∀ i, trit (a*x+u) i ≤ 1) ∧
        (∀ i, trit (b*x+v) i ≤ 1) ∧ (∀ i, trit (c*x+w) i ≤ 1)} ≤
          ENNReal.ofReal (Real.logb 3 t) :=
  fun a b c u v w _ ha hb hc ab ac bc ea eb ec ht =>
    affine_dimension (f:=⟨a,u,ha⟩) (g:=⟨b,v,hb⟩) (h:=⟨c,w,hc⟩)
      ⟨ab,ac,bc,ea,eb,ec⟩ ht

theorem uniform :
    ∀ (f g h : Form) (t : ℝ), Admissible f g h → DistanceRate 2 1 t →
      assouadDim (triple f g h) ≤ exponent t :=
  fun _ _ _ _ ha ht => three_assouad ha ht

theorem cylinders :
    ∀ (f g h : Form) (t : ℝ) (k l r M : ℕ),
      0 < k → 0 < l → 0 < r → Gap f g k → Gap f h l → Gap g h r →
      k ≤ M → l ≤ M → r ≤ M → DistanceRate 2 1 t →
      ∀ m p n, ((boxes (triple f g h ∩ cylinder m p) (m+n)).card : ℝ) ≤ t^n * 2^M :=
  fun _ _ _ _ _ _ _ _ hk hl hr fg fh gh a b c ht =>
    (triple_upper hk hl hr fg fh gh a b c ht).2

theorem attaining :
    ∀ (q : ℕ) (t : ℝ), 0 < q → DistanceRate 2 1 t →
      dimH {x : ℤ_[3] | Clean x ∧ Clean ((1+3^q)*x) ∧ Clean ((1+3^(3*q))*x)} =
        ENNReal.ofReal (Real.logb 3 t) := by
  intro q t hq ht
  have h := odd_dimension (by decide : 0 < 2) hq ht
  rw [shape_three hq] at h
  simpa only [triple,Form.atPoint,identityForm,plusForm,one_mul,add_zero] using h

theorem oddFamily :
    ∀ (d q : ℕ) (t : ℝ), 0 < d → 0 < q → DistanceRate d 1 t →
      dimH (shape (odds d q)) = exponent t ∧ packDim (shape (odds d q)) = exponent t ∧
      boxDim (shape (odds d q)) = exponent t ∧ assouadDim (shape (odds d q)) = exponent t :=
  fun _ _ _ hd hq ht => sharp_all hd hq ht

theorem levels :
    ∀ (S : Finset ℕ) (F : ℕ → Form) (d : ℕ) (t : ℝ), Valid S F →
      0 < d → d ≤ (Levels S F).card → DistanceRate d 1 t →
      Growth (family S F) t (2^((Levels S F).sup id)) :=
  fun _ _ _ _ h hd he ht => level_bound h hd he ht

theorem many :
    ∀ (S : Finset ℕ) (F : ℕ → Form) (d : ℕ) (t : ℝ), Valid S F →
      0 < d → 2^(d-1) < S.card → DistanceRate d 1 t →
      ∃ M : ℕ, Growth (family S F) t (2^M) :=
  fun _ _ _ _ h hd he ht => arbitrary_family h hd he ht

theorem threeVisits :
    ∀ t : ℝ, DistanceRate 2 1 t →
      dimH {x : ℤ_[3] | ∃ S : Finset ℕ, 1 ∈ S ∧ (∀ m ∈ S, m % 3 = 1) ∧
        3 ≤ S.card ∧ ∀ m ∈ S, Clean (m*x)} = exponent t ∧
      packDim (visits 3) = exponent t :=
  fun _ ht => ⟨visits_three ht,pack_three ht⟩

theorem estimate :
    ∀ J : ℕ, 2 ≤ J → packDim (visits J) ≤
      ENNReal.ofReal (Real.logb 3 (Real.sqrt 2) + Real.sqrt 2 / (4*J*Real.log 3)) :=
  fun _ hj => pack_estimate hj

theorem limiting :
    dimH exceptional = exponent (Real.sqrt 2) ∧ packDim exceptional = exponent (Real.sqrt 2) ∧
    Filter.Tendsto (fun J => dimH (visits J)) Filter.atTop (𝓝 (exponent (Real.sqrt 2))) ∧
    Filter.Tendsto (fun J => packDim (visits J)) Filter.atTop (𝓝 (exponent (Real.sqrt 2))) :=
  ⟨exceptional_dimension,exceptional_packing,visit_limit,pack_limit⟩

theorem triples :
    ∀ (t : ℝ) (u v B N n : ℕ), DistanceRate 2 1 t → 0 < u → u < v → N ≤ 2*3^n →
    (((Ico B (B+N)).filter (fun e => Nat.digits 3 (2^e) ⊆ [0,1] ∧
      Nat.digits 3 (2^(e+u)) ⊆ [0,1] ∧ Nat.digits 3 (2^(e+v)) ⊆ [0,1])).card : ℝ) ≤
      t^n * 2^(depth (u/2) (v/2)) :=
by
  intro t u v B N n ht hu hv hn
  have he : (Ico B (B+N)).filter (fun e => Nat.digits 3 (2^e) ⊆ [0,1] ∧
      Nat.digits 3 (2^(e+u)) ⊆ [0,1] ∧ Nat.digits 3 (2^(e+v)) ⊆ [0,1]) = starts B N u v := by
    ext e
    simp only [starts,mem_filter,hit]
  rw [he]
  exact starts_bound ht hu hv B N n hn

theorem patterns :
    ∀ (S : Finset ℕ) (d : ℕ) (t : ℝ), 0 < d → 2^(d-1) < S.card →
    DistanceRate d 1 t → ∃ M : ℕ, ∀ B N n : ℕ, N ≤ 3^n →
      (((Ico B (B+N)).filter (fun e => ∀ a ∈ S,
        Nat.digits 3 (2^(2*(e+a))) ⊆ [0,1])).card : ℝ) ≤ t^n * 2^M :=
  fun _ _ _ hd hs ht => template_bound hd hs ht

theorem progression :
    ∀ e k : ℕ, 0 < k → ¬(hit e ∧ hit (e+k) ∧ hit (e+2*k)) :=
  no_arithmetic_progression

theorem ratios :
    ∀ a b c k : ℕ, a ≠ c → b ≠ c → a ≠ b → 0 < k →
      sep (4^b) (4^c) ≠ 3^k * sep (4^a) (4^c) :=
  fun _ _ _ _ ac bc ab hk => power_ratio ac bc ab hk

theorem complement :
    ∃ z : ℤ_[3], 2*z+1 = 0 ∧ ∀ x : ℤ_[3], Clean (z-x) ↔ Clean x :=
  ⟨ones,ones_eq,reflect_iff⟩

theorem signed :
    ∀ (f g h : Form) (t : ℝ), Distinct f g h → f.slope ≠ -g.slope →
      f.slope ≠ -h.slope → g.slope ≠ -h.slope → DistanceRate 2 1 t →
      assouadDim (triple f g h) ≤ exponent t :=
  fun _ _ _ _ he a b c ht => signed_bound he a b c ht

theorem units :
    ∀ s t : ℝ, DistanceRate 1 1 s → DistanceRate 2 1 t →
      IsGreatest (fullSpectrum (fun _ _ _ => True)) (exponent s) ∧
      IsGreatest (fullSpectrum homogeneous) (exponent t) :=
  fun _ _ hs ht => all_unit_maxima hs ht

theorem infinite :
    ∀ S : Set Form, (Form.slope '' S).Infinite →
      assouadDim {x : ℤ_[3] | ∀ f ∈ S, Clean (f x)} ≤ exponent (Real.sqrt 2) :=
  fun _ h => infinite_affine h

theorem infiniteAttained :
    (Form.slope '' infiniteExample).Infinite ∧
    dimH (intersection infiniteExample) = exponent (Real.sqrt 2) ∧
    packDim (intersection infiniteExample) = exponent (Real.sqrt 2) ∧
    boxDim (intersection infiniteExample) = exponent (Real.sqrt 2) ∧
    assouadDim (intersection infiniteExample) = exponent (Real.sqrt 2) :=
  ⟨infinite_slopes,infinite_sharp⟩

theorem calibrated :
    ∀ t : ℝ, DistanceRate 2 1 t →
      376850633898 / 10^12 < Real.logb 3 t ∧ Real.logb 3 t < 376850633899 / 10^12 :=
  fun _ h => exponent_bracket h

theorem rounded :
    ∀ u v B N : ℕ, 0 < u → u < v → 0 < N →
      ((starts B N u v).card : ℝ) ≤
        (1512876396865 / 10^12) * 2 ^ depth (u/2) (v/2) *
        (((N+1)/2 : ℕ) : ℝ) ^ ((376850633899:ℝ)/10^12) :=
  fun _ _ B N hu hv hn => rounded_starts hu hv B N hn

theorem margin :
    ∀ t : ℝ, DistanceRate 2 1 t →
      Real.logb 3 (t / Real.exp (1/1350)) < 37618/100000 :=
  fun _ ht => Saving.improved_exponent ht

theorem offRatio :
    ∀ (k l n : ℕ) (t : ℝ), 0 < k → k < l → l ≠ 3*k → DistanceRate 2 1 t →
      (((sites n).powerset.filter (fun A => avoids {(k:ℤ),(l:ℤ)} A A)).card : ℝ)
        ≤ (t / Real.exp (1/1350))^n * 2^l :=
  fun _ _ n _ hk hl he ht => Saving.saved_single hk hl he ht n

theorem strictDim :
    ∀ (X : Set ℤ_[3]) (f g p q : Form) (k l : ℕ), Works f X → Works g X →
      Works p X → Works q X → 0 < k → k < l → l ≠ 3*k →
      Gap f g k → Gap p q l → assouadDim X ≤ ENNReal.ofReal (37618/100000) :=
  fun _ _ _ _ _ _ _ hf hg hp hq hk hl he fg pq =>
    Saving.gap_dimension hf hg hp hq hk hl he fg pq

theorem strictFinite :
    ∀ (a b B N n : ℕ) (t : ℝ), 0 < a → a < b → depth a b ≠ 3 * Saving.shallow a b →
      DistanceRate 2 1 t → N ≤ 2*3^n →
      ((starts B N (2*a) (2*b)).card : ℝ) ≤ (t / Real.exp (1/1350))^n * 2^depth a b :=
  fun _ _ B N n _ ha hb he ht => Saving.starts_strict ha hb he ht B N n

theorem strictStarts :
    ∀ a b B N : ℕ, 0 < a → a < b → depth a b ≠ 3 * Saving.shallow a b → 0 < N →
      ((starts B N (2*a) (2*b)).card : ℝ) ≤
        (1512876396865 / 10^12) * 2 ^ depth a b *
        (((N+1)/2 : ℕ) : ℝ) ^ ((37618:ℝ)/100000) :=
  fun _ _ B N ha hb he => Saving.rounded_strict ha hb he B N

theorem knownShifts :
    ∀ B N : ℕ, 0 < N →
      (((Ico B (B+N)).filter (fun e => Nat.digits 3 (2^e) ⊆ [0,1] ∧
      Nat.digits 3 (2^(e+2)) ⊆ [0,1] ∧ Nat.digits 3 (2^(e+8)) ⊆ [0,1])).card : ℝ) ≤
        (1512876396865 / 10^12) * 4 *
        (((N+1)/2 : ℕ) : ℝ) ^ ((37618:ℝ)/100000) := by
  intro B N hn
  have he : (Ico B (B+N)).filter (fun e => Nat.digits 3 (2^e) ⊆ [0,1] ∧
      Nat.digits 3 (2^(e+2)) ⊆ [0,1] ∧ Nat.digits 3 (2^(e+8)) ⊆ [0,1]) = starts B N 2 8 := by
    ext e
    simp only [starts,mem_filter,hit]
  rw [he]
  exact Saving.known_template B N hn

theorem signedException :
    ∀ f g h : Form, Admissible f g h →
      ENNReal.ofReal (37618/100000) < assouadDim (triple f g h) → Delay.Possible f g h :=
  fun _ _ _ ha => Delay.isolation ha

theorem powerAffine :
    ∀ (f g h : Form) (a b c : ℕ), f.slope = 4^a → g.slope = 4^b → h.slope = 4^c →
      a ≠ b → a ≠ c → b ≠ c → assouadDim (triple f g h) ≤ ENNReal.ofReal (37618/100000) :=
  fun _ _ _ _ _ _ fa gb hc ab ac bc => Delay.power_dimension fa gb hc ab ac bc

theorem pricedTree :
    ∀ (D : Delay.Sys) (X : Set ℤ_[3]), Delay.Valid D X →
      Growth X ((151288/100000)/(4003/4000)) (2*4^D.k/(3/4)^(D.m+2*D.k)) := by
  intro D X v
  exact growth_of_samples (Delay.overhead_pos _ _)
    (fun _ _ _ hs hp => v.sample hs (Delay.of_spans hp))

theorem powerScales :
    ∀ (u v : ℕ) (t : ℝ), 0 < u → u < v → DistanceRate 2 1 t →
      ∃ C : ℝ, 0 < C ∧ ∀ B N n : ℕ, N ≤ 2*3^n →
        ((starts B N u v).card : ℝ) ≤ (t / Real.exp (1/1350))^n * C :=
  fun _ _ _ hu hv ht => Delay.all_intervals hu hv ht

theorem allShifts :
    ∀ u v : ℕ, 0 < u → u < v → ∃ C : ℝ, 0 < C ∧ ∀ B N : ℕ, 0 < N →
      (((Ico B (B+N)).filter (fun e => Nat.digits 3 (2^e) ⊆ [0,1] ∧
        Nat.digits 3 (2^(e+u)) ⊆ [0,1] ∧ Nat.digits 3 (2^(e+v)) ⊆ [0,1])).card : ℝ) ≤
        C * (((N+1)/2 : ℕ) : ℝ) ^ ((37618:ℝ)/100000) := by
  intro u v hu hv
  obtain ⟨C,hC,hg⟩ := Delay.strict_count hu hv
  refine ⟨C,hC,?_⟩
  intro B N hn
  have he : (Ico B (B+N)).filter (fun e => Nat.digits 3 (2^e) ⊆ [0,1] ∧
      Nat.digits 3 (2^(e+u)) ⊆ [0,1] ∧ Nat.digits 3 (2^(e+v)) ⊆ [0,1]) = starts B N u v := by
    ext e
    simp only [starts,mem_filter,hit]
  rw [he]
  exact hg B N hn

theorem extraGap :
    ∀ (X : Set ℤ_[3]) (f g h d : Form) (k : ℕ), Works f X → Works g X → Works h X →
    Works d X → 0 < k → Gap g f k → Gap h f (3*k) →
    g.slope - d.slope = f.slope - h.slope → g.offset - d.offset = f.offset - h.offset →
    Block X (2*k) :=
  fun _ _ _ _ _ _ wf wg wh wd hk gf hf he ho => Delay.extra_level wf wg wh wd hk gf hf he ho

theorem fourForms :
    ∀ (S : Finset ℕ) (F : ℕ → Form), Valid S F → 4 ≤ S.card →
      (∀ i ∈ S, (F i).offset = 0) → assouadDim (family S F) ≤ ENNReal.ofReal (37618/100000) :=
  fun _ _ v hc hz => Delay.family_four v hc hz

theorem fourth :
    dimH (visits 4) ≤ packDim (visits 4) ∧
    packDim {x : ℤ_[3] | ∃ S : Finset ℕ, 1 ∈ S ∧ (∀ m ∈ S, m % 3 = 1) ∧
      4 ≤ S.card ∧ ∀ m ∈ S, Clean (m*x)} ≤ ENNReal.ofReal (37618/100000) ∧
    ENNReal.ofReal (37618/100000) < dimH (visits 3) :=
  Delay.fourth_strict

theorem orbitScales :
    ∀ (u v : ℕ) (t : ℝ), 0 < u → u < v → DistanceRate 2 1 t →
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℤ_[3]) (B N n : ℕ), x ≠ 0 → N ≤ 2*3^n →
      ((Orbit.indices x B N u v).card : ℝ) ≤ (t / Real.exp (1/1350))^n * C :=
  fun _ _ _ hu hv ht => Orbit.scales hu hv ht

theorem multipliers :
    ∀ u v : ℕ, 0 < u → u < v →
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℤ_[3]) (B N : ℕ), x ≠ 0 → 0 < N →
      (((Ico B (B+N)).filter (fun e => Clean (2^e*x) ∧ Clean (2^(e+u)*x) ∧
        Clean (2^(e+v)*x))).card : ℝ) ≤
        C * (((N+1)/2 : ℕ) : ℝ) ^ ((37618:ℝ)/100000) :=
  fun _ _ hu hv => Orbit.uniform hu hv

theorem dyadic :
    dimH Orbit.dyadic ≤ packDim Orbit.dyadic ∧
    packDim {x : ℤ_[3] | ∃ e f g : ℕ, e < f ∧ f < g ∧
      Clean (2^e*x) ∧ Clean (2^f*x) ∧ Clean (2^g*x)} ≤ ENNReal.ofReal (37618/100000) ∧
    ENNReal.ofReal (37618/100000) < dimH (visits 3) :=
  ⟨haus_pack _,Orbit.dyadic_pack,Delay.fourth_strict.2.2⟩

theorem sextic :
    ∃! t : ℝ, 1 < t ∧ t^6 - t^5 - 1 = 0 ∧
      228391397607 / 10^12 < Real.logb 3 t ∧ Real.logb 3 t < 228391397608 / 10^12 := by
  obtain ⟨t,ht,_⟩ := Blocks.rate
  refine ⟨t,⟨ht.1,?_,Blocks.exponent_bracket ht⟩,?_⟩
  · linarith only [ht.2]
  rintro s ⟨hs,he,_⟩
  exact Blocks.unique ⟨hs,by linarith only [he]⟩ ht

theorem component :
    ∀ t : ℝ, Blocks.Rate t →
    dimH {x : ℤ_[3] | Clean x ∧ Clean (4*x) ∧ Clean (256*x)} = exponent t ∧
    packDim Blocks.X = exponent t ∧ boxDim Blocks.X = exponent t ∧
    assouadDim Blocks.X = exponent t ∧ exponent t ≤ dimH Orbit.dyadic := by
  intro t ht
  obtain ⟨h,p,b,a⟩ := Blocks.dimensions ht
  exact ⟨h,p,b,a,Blocks.interval ht⟩

theorem recurrence :
    Blocks.F 0 = 1 ∧ ∀ n : ℕ, (boxes Blocks.X (n+1)).card =
      (boxes Blocks.X n).card + (boxes Blocks.X (n-5)).card :=
  ⟨Blocks.base,Blocks.recurrence⟩

theorem orbitSpacing :
    ∀ (x : ℤ_[3]) (e f : ℕ), x ≠ 0 → 2^e*x ∈ Blocks.X → 2^f*x ∈ Blocks.X → 486 ∣ f-e :=
  fun _ _ _ hx he hf => Blocks.spacing hx he hf

theorem orbitExact :
    ∀ (x : ℤ_[3]) (B N n : ℕ), x ≠ 0 → N ≤ 2*3^n →
      (Orbit.indices x B N 2 8).card ≤ (boxes Blocks.X (n-5)).card :=
  fun _ _ _ _ hx hl => Blocks.exact_count hx hl

theorem orbitSpecial :
    ∀ (x : ℤ_[3]) (B N : ℕ), x ≠ 0 → 0 < N →
      (((Ico B (B+N)).filter (fun e => Clean (2^e*x) ∧ Clean (2^(e+2)*x) ∧
        Clean (2^(e+8)*x))).card : ℝ) ≤
        (((N+1)/2 : ℕ) : ℝ) ^ ((228391397608:ℝ)/10^12) :=
  fun _ B N hx hn => Blocks.rounded hx B N hn

theorem multiple :
    ∀ e : ℕ, Nat.digits 3 (2^e) ⊆ [0,1] → Nat.digits 3 (2^(e+2)) ⊆ [0,1] →
      Nat.digits 3 (2^(e+8)) ⊆ [0,1] → 486 ∣ e :=
  fun _ he hf hg => Blocks.multiple he hf hg

theorem special :
    ∀ B N : ℕ, 0 < N →
      (((Ico B (B+N)).filter (fun e => Nat.digits 3 (2^e) ⊆ [0,1] ∧
      Nat.digits 3 (2^(e+2)) ⊆ [0,1] ∧ Nat.digits 3 (2^(e+8)) ⊆ [0,1])).card : ℝ) ≤
        (((N+1)/2 : ℕ) : ℝ) ^ ((228391397608:ℝ)/10^12) :=
  by
    intro B N hn
    have he : (Ico B (B+N)).filter (fun e => Nat.digits 3 (2^e) ⊆ [0,1] ∧
        Nat.digits 3 (2^(e+2)) ⊆ [0,1] ∧ Nat.digits 3 (2^(e+8)) ⊆ [0,1]) = starts B N 2 8 := by
      ext e
      simp only [starts,mem_filter,hit]
    rw [he]
    exact Blocks.explicit B N hn

theorem coupling :
    ∀ (X : Set ℤ_[3]) (f g h d : Form) (r l s : ℕ),
    Works f X → Works g X → Works h X → Works d X →
    Gap g f r → Gap h f l → Gap d g l → 0 < r → 0 < s → l = s+r → Paired.Coupled X l s :=
  fun _ _ _ _ _ _ _ _ => Paired.coupled

theorem cubic :
    ∀ t : ℝ, DistanceRate 3 1 t → t^3 = t^2+1 ∧
      347934471316 / 10^12 < Real.logb 3 t ∧ Real.logb 3 t < 347934471317 / 10^12 :=
  fun _ ht => ⟨Paired.cubic ht,Paired.decimal ht⟩

theorem fourBound :
    ∀ (S : Finset ℕ) (F : ℕ → Form) (t : ℝ), Valid S F → 4 ≤ S.card → DistanceRate 3 1 t →
      (∃ C, Growth (family S F) t C) ∧ assouadDim (family S F) ≤ exponent t :=
  fun _ _ _ v h ht => ⟨Paired.four_growth v h ht,Paired.affine_four v h ht⟩

theorem exactFourth :
    ∀ t : ℝ, DistanceRate 3 1 t →
      dimH {x : ℤ_[3] | ∃ S : Finset ℕ, 1 ∈ S ∧ (∀ m ∈ S, m % 3 = 1) ∧
        4 ≤ S.card ∧ ∀ m ∈ S, Clean (m*x)} = exponent t ∧
      packDim (visits 4) = exponent t ∧ exponent t < dimH (visits 3) := by
  intro t ht
  obtain ⟨h,p⟩ := Paired.visits_four ht
  exact ⟨h,p,lt_of_le_of_lt (p ▸ Delay.fourth_strict.2.1) Delay.fourth_strict.2.2⟩

theorem shortExample :
    ∀ t : ℝ, DistanceRate 3 1 t →
      dimH {x : ℤ_[3] | Clean x ∧ Clean (4*x) ∧ Clean (10*x) ∧ Clean (13*x)} = exponent t ∧
      packDim Thirteen.Y = exponent t ∧ boxDim Thirteen.Y = exponent t ∧
      assouadDim Thirteen.Y = exponent t :=
  fun _ ht => Thirteen.dimensions ht

theorem fourScales :
    ∀ (u v w : ℕ) (t : ℝ), 0 < u → u < v → v < w → DistanceRate 3 1 t →
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℤ_[3]) (B N n : ℕ), x ≠ 0 → N ≤ 2*3^n →
      ((Quartets.indices x B N u v w).card : ℝ) ≤ t^n * C :=
  fun _ _ _ _ hu hv hw ht => Quartets.scales hu hv hw ht

theorem fourShifts :
    ∀ u v w : ℕ, 0 < u → u < v → v < w →
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℤ_[3]) (B N : ℕ), x ≠ 0 → 0 < N →
      (((Ico B (B+N)).filter (fun e => Clean (2^e*x) ∧ Clean (2^(e+u)*x) ∧
        Clean (2^(e+v)*x) ∧ Clean (2^(e+w)*x))).card : ℝ) ≤
        C * (((N+1)/2 : ℕ) : ℝ) ^ ((347934471317:ℝ)/10^12) :=
  fun _ _ _ hu hv hw => Quartets.uniform hu hv hw

theorem fourPowers :
    ∀ u v w : ℕ, 0 < u → u < v → v < w →
    ∃ C : ℝ, 0 < C ∧ ∀ B N : ℕ, 0 < N →
      (((Ico B (B+N)).filter (fun e => Nat.digits 3 (2^e) ⊆ [0,1] ∧
        Nat.digits 3 (2^(e+u)) ⊆ [0,1] ∧ Nat.digits 3 (2^(e+v)) ⊆ [0,1] ∧
        Nat.digits 3 (2^(e+w)) ⊆ [0,1])).card : ℝ) ≤
        C * (((N+1)/2 : ℕ) : ℝ) ^ ((347934471317:ℝ)/10^12) := by
  intro u v w hu hv hw
  obtain ⟨C,hc,h⟩ := fourShifts u v w hu hv hw
  refine ⟨C,hc,?_⟩
  intro B N hn
  simpa only [← digit_bridge, Nat.cast_pow, Nat.cast_ofNat, mul_one] using h 1 B N one_ne_zero hn

theorem fourDyadic :
    ∀ t : ℝ, DistanceRate 3 1 t →
      packDim {x : ℤ_[3] | ∃ e f g h : ℕ, e < f ∧ f < g ∧ g < h ∧
        Clean (2^e*x) ∧ Clean (2^f*x) ∧ Clean (2^g*x) ∧ Clean (2^h*x)} ≤ exponent t :=
  fun _ ht => Quartets.dyadic_pack ht

theorem thirdDistance :
    ∀ (D : Finset ℤ) (r k : ℤ) (M : ℕ), 0 < r → 0 < k → k ≠ r → k ≠ r+r →
    r ∈ D → r+r ∈ D → k ∈ D → r+r ≤ M → k ≤ M → ∀ n : ℕ,
      (((sites n).powerset.filter (fun A => avoids D A A)).card : ℝ) ≤
        (357/250)^n * (357/250)^M :=
  fun _ _ _ _ hr hk e f a b c u v => Extra.count hr hk e f a b c u v

theorem repeatedLevel :
    ∀ (S : Finset ℕ) (F : ℕ → Form), Valid S F → 5 ≤ S.card →
    (Levels S F).card + 1 < S.card → (∀ k ∈ Levels S F, ¬Trident S F k) →
    ∃ C, Growth (family S F) (357/250) C := by
  intro S F v size hd ht
  obtain ⟨e,h⟩ := Extra.repeated v ht size hd
  exact Extra.reused_growth v e h

theorem bounds56 :
    ∀ (S : Finset ℕ) (F : ℕ → Form) (j : ℕ) (t : ℝ), Valid S F → 4 ≤ j → j ≤ 5 →
    j+1 ≤ S.card → DistanceRate j 1 t →
      (∃ C, Growth (family S F) t C) ∧ assouadDim (family S F) ≤ exponent t :=
  fun _ _ _ _ v a b c ht => ⟨Extra.sharp_growth v a b c ht,Extra.affine v a b c ht⟩

theorem exactFifth :
    ∀ t : ℝ, DistanceRate 4 1 t →
      dimH {x : ℤ_[3] | ∃ S : Finset ℕ, 1 ∈ S ∧ (∀ m ∈ S, m % 3 = 1) ∧
        5 ≤ S.card ∧ ∀ m ∈ S, Clean (m*x)} = exponent t ∧
      packDim (visits 5) = exponent t ∧
      332743616327 / 10^12 < Real.logb 3 t ∧ Real.logb 3 t < 332743616328 / 10^12 := by
  intro t ht
  obtain ⟨a,b⟩ := Extra.exact_visits (by decide : 4 ≤ 4) (by decide) ht
  exact ⟨a,b,Extra.decimal4 ht⟩

theorem exactSixth :
    ∀ t : ℝ, DistanceRate 5 1 t →
      dimH {x : ℤ_[3] | ∃ S : Finset ℕ, 1 ∈ S ∧ (∀ m ∈ S, m % 3 = 1) ∧
        6 ≤ S.card ∧ ∀ m ∈ S, Clean (m*x)} = exponent t ∧
      packDim (visits 6) = exponent t ∧
      324564760870 / 10^12 < Real.logb 3 t ∧ Real.logb 3 t < 324564760871 / 10^12 := by
  intro t ht
  obtain ⟨a,b⟩ := Extra.exact_visits (by decide : 4 ≤ 5) (by decide) ht
  exact ⟨a,b,Extra.decimal5 ht⟩

theorem multiScales :
    ∀ (S : Finset ℕ) (j : ℕ) (t : ℝ), 3 ≤ j → j ≤ 5 → 0 ∈ S → j+1 ≤ S.card →
    DistanceRate j 1 t → ∃ C : ℝ, 0 < C ∧ ∀ (x : ℤ_[3]) (B N n : ℕ),
      x ≠ 0 → N ≤ 2*3^n →
      (((Ico B (B+N)).filter (fun e => ∀ s ∈ S, Clean (2^(e+s)*x))).card : ℝ) ≤ t^n * C :=
  fun _ _ _ a b o c ht => Prescribed.scales a b o c ht

theorem multiShifts :
    ∀ (S : Finset ℕ) (j : ℕ) (t : ℝ), 3 ≤ j → j ≤ 5 → 0 ∈ S → j+1 ≤ S.card →
    DistanceRate j 1 t → ∃ C : ℝ, 0 < C ∧ ∀ (x : ℤ_[3]) (B N : ℕ),
      x ≠ 0 → 0 < N →
      (((Ico B (B+N)).filter (fun e => ∀ s ∈ S, Clean (2^(e+s)*x))).card : ℝ) ≤
        C * (((N+1)/2 : ℕ) : ℝ) ^ (Real.logb 3 t) :=
  fun _ _ _ a b o c ht => Prescribed.uniform a b o c ht

theorem multiPowers :
    ∀ (S : Finset ℕ) (j : ℕ) (t : ℝ), 3 ≤ j → j ≤ 5 → 0 ∈ S → j+1 ≤ S.card →
    DistanceRate j 1 t → ∃ C : ℝ, 0 < C ∧ ∀ B N : ℕ, 0 < N →
      (((Ico B (B+N)).filter (fun e => ∀ s ∈ S, Nat.digits 3 (2^(e+s)) ⊆ [0,1])).card : ℝ) ≤
        C * (((N+1)/2 : ℕ) : ℝ) ^ (Real.logb 3 t) := by
  intro S j t a b o c ht
  obtain ⟨C,hc,h⟩ := multiShifts S j t a b o c ht
  refine ⟨C,hc,?_⟩
  intro B N hn
  simpa only [← digit_bridge,Nat.cast_pow,Nat.cast_ofNat,mul_one] using h 1 B N one_ne_zero hn

theorem multiDyadic :
    ∀ (j : ℕ) (t : ℝ), 3 ≤ j → j ≤ 5 → DistanceRate j 1 t →
      packDim {x : ℤ_[3] | ∃ S : Finset ℕ, j+1 ≤ S.card ∧ ∀ e ∈ S, Clean (2^e*x)}
        ≤ exponent t :=
  fun _ _ a b ht => Prescribed.dyadic a b ht

theorem explicitConstant :
    ∀ (S : Finset ℕ) (F : ℕ → Form) (j M : ℕ) (t : ℝ),
      Valid S F → 0 < j → j ≤ 5 → j+1 ≤ S.card → DistanceRate j 1 t →
      (∀ k ∈ Levels S F, k ≤ M) → Growth (family S F) t (2^M) :=
  fun _ _ _ _ _ h a b c ht e => Normalized.prefactor h a b c ht e

theorem separatedScales :
    ∀ (S : Finset ℕ) (j m : ℕ) (t : ℝ) (x : ℤ_[3]) (B N n : ℕ),
    0 < j → j ≤ 5 → 0 ∈ S → j+1 ≤ (S.image (· % (2*3^m))).card →
    DistanceRate j 1 t → x ≠ 0 → N ≤ 2*3^n →
      (((Ico B (B+N)).filter (fun e => ∀ s ∈ S, Clean (2^(e+s)*x))).card : ℝ) ≤ t^n * 2^m :=
  fun _ _ _ _ _ B _ _ a b o c ht hx hn => Residues.scales a b o c ht hx hn B

theorem separatedInterval :
    ∀ (S : Finset ℕ) (j m : ℕ) (t : ℝ) (x : ℤ_[3]) (B N : ℕ),
    0 < j → j ≤ 5 → 0 ∈ S → j+1 ≤ (S.image (· % (2*3^m))).card →
    DistanceRate j 1 t → x ≠ 0 → 0 < N →
      (((Ico B (B+N)).filter (fun e => ∀ s ∈ S, Clean (2^(e+s)*x))).card : ℝ) ≤
        (t * 2^m) * (((N+1)/2 : ℕ) : ℝ) ^ (Real.logb 3 t) :=
  fun _ _ _ _ _ B _ a b o c ht hx hn => Residues.interval a b o c ht hx hn B

theorem separatedPowers :
    ∀ (S : Finset ℕ) (j m : ℕ) (t : ℝ) (B N n : ℕ),
    0 < j → j ≤ 5 → 0 ∈ S → j+1 ≤ (S.image (· % (2*3^m))).card →
    DistanceRate j 1 t → N ≤ 2*3^n →
      (((Ico B (B+N)).filter (fun e => ∀ s ∈ S, Nat.digits 3 (2^(e+s)) ⊆ [0,1])).card : ℝ)
        ≤ t^n * 2^m := by
  intro S j m t B N n a b o c ht hn
  simpa only [← digit_bridge,Nat.cast_pow,Nat.cast_ofNat,mul_one] using
    separatedScales S j m t 1 B N n a b o c ht one_ne_zero hn

theorem timeRectangle :
    ∀ (x : ℤ_[3]) (e f s t m : ℕ), x ≠ 0 → Clean (2^e*x) → Clean (2^f*x) →
    Clean (2^(e+s)*x) → Clean (2^(f+s)*x) → Clean (2^(e+t)*x) → Clean (2^(f+t)*x) →
    pre (2^(e+s)*x) (x.valuation.toNat+1+m) = pre (2^(f+t)*x) (x.valuation.toNat+1+m) →
      e ≡ f [MOD 2*3^m] ∧ s ≡ t [MOD 2*3^m] :=
  fun _ _ _ _ _ _ hx he hf a b c d eq => Residues.rectangle hx he hf a b c d eq

theorem residueProduct :
    ∀ (S T : Finset ℕ) (m : ℕ) (x : ℤ_[3]), x ≠ 0 → 0 ∈ S →
    (∀ e ∈ T, ∀ s ∈ S, Clean (2^(e+s)*x)) →
      (T.image (· % (2*3^m))).card * (S.image (· % (2*3^m))).card ≤ 2^m :=
  fun _ _ m _ hx ho hit => Residues.product_bound hx ho hit m

theorem singleClass :
    ∀ (S : Finset ℕ) (m B N : ℕ) (x : ℤ_[3]), x ≠ 0 → 0 ∈ S →
    2^m < 2*(S.image (· % (2*3^m))).card →
      (((Ico B (B+N)).filter (fun e => ∀ s ∈ S, Clean (2^(e+s)*x))).image
        (· % (2*3^m))).card ≤ 1 :=
  fun _ _ B N _ hx ho h => Residues.single_class hx ho h B N

theorem refined :
    ∀ (S : Finset ℕ) (j m : ℕ) (t : ℝ) (x : ℤ_[3]) (B N n : ℕ),
    0 < j → j ≤ 5 → 0 ∈ S → j+1 ≤ (S.image (· % (2*3^m))).card →
    DistanceRate j 1 t → x ≠ 0 → N ≤ 2*3^(m+n) →
      (((Ico B (B+N)).filter (fun e => ∀ s ∈ S, Clean (2^(e+s)*x))).card : ℝ) ≤
        ((2^m / (S.image (· % (2*3^m))).card : ℕ) : ℝ) * (t^n * 2^m) :=
  fun _ _ _ _ _ B _ _ a b o c ht hx hn => Residues.fibers a b o c ht hx hn B

theorem sixResidues :
    ∀ (S : Finset ℕ) (B : ℕ), 0 ∈ S → 6 ≤ (S.image (· % 54)).card →
      ((Ico B (B+411782264189298)).filter
        (fun e => ∀ s ∈ S, Nat.digits 3 (2^(e+s)) ⊆ [0,1])).card ≤ 121400 := by
  intro S B ho hc
  obtain ⟨t,ht,_⟩ := unique_distance_rate 5 (show (0:ℝ)<1 by norm_num)
  have h := refined S 5 3 t 1 B 411782264189298 27 (by decide) (by decide)
    ho hc ht one_ne_zero (by decide)
  have hdiv : 2^3 / (S.image (· % (2*3^3))).card ≤ 1 := by
    change 8 / (S.image (· % 54)).card ≤ 1
    by_contra! ne
    have z := (Nat.le_div_iff_mul_le (by omega : 0 < (S.image (· % 54)).card)).mp
      (show 2 ≤ 8 / (S.image (· % 54)).card by omega)
    omega
  have hk : t < (142842271:ℝ)/10^8 := (Extra.root5 ht).2.trans (by norm_num)
  have u := pow_le_pow_left ht.2.1.le hk.le 27
  have z : (1:ℝ)*(((142842271:ℝ)/10^8)^27*2^3) < 121401 := by norm_num
  have hi := ht.2.1
  have a := h.trans_lt ((mul_le_mul (Nat.cast_le_one.mpr hdiv)
    (mul_le_mul_of_nonneg_right u (by positivity)) (by positivity) zero_le_one).trans_lt z)
  have b := Nat.cast_lt.mp (show _ < ((121401:ℕ) : ℝ) by exact_mod_cast a)
  exact Nat.le_of_lt_succ (by
    simpa only [← digit_bridge,Nat.cast_pow,Nat.cast_ofNat,mul_one] using b)

end VIIProbes
