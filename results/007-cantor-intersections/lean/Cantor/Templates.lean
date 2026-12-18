import Cantor.Spectra

/-! Fixed templates for the original powers. An equally spaced triple
is impossible even before taking any asymptotic estimates. -/
noncomputable section
namespace TritCantor
open Finset Erdos406Lab.Pressure
open scoped Classical

theorem clean_zero : Clean 0 := by
  intro n
  simp [trit,pre]

theorem no_nonzero {f g h : Form} (hz : homogeneous f g h) {k : ℕ}
    (fg : Gap f g k) (fh : Gap f h k) (gh : Gap g h k) :
    triple f g h = {0} := by
  have ef : f 0 = 0 := by rw [Form.atPoint,mul_zero,zero_add,hz.1]
  have eg : g 0 = 0 := by rw [Form.atPoint,mul_zero,zero_add,hz.2.1]
  have eh : h 0 = 0 := by rw [Form.atPoint,mul_zero,zero_add,hz.2.2]
  have h0 : (0:Z3) ∈ triple f g h := by
    rw [mem_triple,ef,eg,eh]
    exact ⟨clean_zero,clean_zero,clean_zero⟩
  ext x
  rw [Set.mem_singleton_iff]
  refine ⟨fun hx => ?_,fun he => he.symm ▸ h0⟩
  by_contra ne
  obtain ⟨i,hi⟩ := level ne
  have hf : Works f (triple f g h) := fun _ H => H.1
  have hg : Works g (triple f g h) := fun _ H => H.2.1
  have hh : Works h (triple f g h) := fun _ H => H.2.2
  have a := change hf hg fg hx h0 hi
  have b := change hf hh fh hx h0 hi
  have c := change hg hh gh hx h0 hi
  rw [ef,eg] at a
  rw [ef,eh] at b
  rw [eg,eh] at c
  have := hf x hx (i+k)
  have := hg x hx (i+k)
  have := hh x hx (i+k)
  omega

noncomputable def template (S : Finset ℕ) (B N : ℕ) : Finset ℕ :=
  (Ico B (B+N)).filter fun e => ∀ a ∈ S, Nat.digits 3 (2^(2*(e+a))) ⊆ [0,1]

theorem template_mem {e : ℕ} {S : Finset ℕ}
    (h : ∀ a ∈ S, Nat.digits 3 (2^(2*(e+a))) ⊆ [0,1]) :
    (4:Z3)^e ∈ family S powerForm := by
  intro a ha
  change Clean (4^a * (4:Z3)^e + 0)
  rw [add_zero,← pow_add,Nat.add_comm]
  exact hit_four (h a ha) rfl

theorem power_valid (S : Finset ℕ) : Valid S powerForm := by
  refine ⟨?_,fun a _ => four_pre a⟩
  intro a _ b _ e
  change (4:Z3)^a = (4:Z3)^b at e
  rcases lt_trichotomy a b with h|h|h
  · have t := four_dist h
    rw [e,dist_self] at t
    exact False.elim ((rad_pos _).ne t)
  · exact h
  have t := four_dist h
  rw [e,dist_self] at t
  exact False.elim ((rad_pos _).ne t)

theorem template_boxes (S : Finset ℕ) (B N n : ℕ) (hlen : N ≤ 3^n) :
    (template S B N).card ≤ (boxes (family S powerForm ∩ cylinder 1 1) (1+n)).card := by
  refine card_le_card_of_injOn (fun e => pre ((4:Z3)^e) (1+n)) ?_ ?_
  · intro e he
    exact mem_boxes.mpr ⟨_,⟨template_mem (mem_filter.mp he).2,four_pre e⟩,rfl⟩
  intro a ha b hb e
  have ha' := mem_Ico.mp (mem_filter.mp ha).1
  have hb' := mem_Ico.mp (mem_filter.mp hb).1
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (four_injective h (by omega) e)
  · exact h
  exact False.elim (four_injective h (by omega) e.symm)

theorem template_bound {S : Finset ℕ} {d : ℕ} (hd : 0 < d) (hs : 2^(d-1) < S.card)
    {t : ℝ} (ht : DistanceRate d 1 t) :
    ∃ M : ℕ, ∀ B N n : ℕ, N ≤ 3^n → ((template S B N).card : ℝ) ≤ t^n * 2^M := by
  obtain ⟨M,hg⟩ := arbitrary_family (power_valid S) hd hs ht
  exact ⟨M,fun B N n hlen =>
    (Nat.cast_le.mpr (template_boxes S B N n hlen)).trans (hg.2 1 1 n)⟩

theorem same_depth_empty {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (h1 : padicValNat 3 a = padicValNat 3 b)
    (h2 : padicValNat 3 a = padicValNat 3 (b-a))
    (e : ℕ) : ¬(hit (2*e) ∧ hit (2*(e+a)) ∧ hit (2*(e+b))) := by
  have ha' := gap_power ha
  have hb' := gap_power (ha.trans hab)
  have hc' := gap_power hab
  rw [Nat.sub_zero] at ha' hb'
  rw [← h1] at hb'
  rw [← h2] at hc'
  have eq := no_nonzero ⟨rfl,rfl,rfl⟩ ha' hb' hc'
  rintro ⟨u,v,w⟩
  have hm : (4:Z3)^e ∈ triple (powerForm 0) (powerForm a) (powerForm b) := by
    rw [mem_triple]
    simp only [Form.atPoint,powerForm,pow_zero,one_mul,add_zero,← pow_add]
    exact ⟨hit_four u rfl,hit_four v (by omega),hit_four w (by omega)⟩
  rw [eq,Set.mem_singleton_iff] at hm
  exact (pow_ne_zero e (by norm_num : (4:Z3) ≠ 0)) hm

theorem no_arithmetic_progression (e k : ℕ) (hk : 0 < k) :
    ¬(hit e ∧ hit (e+k) ∧ hit (e+2*k)) := by
  rintro ⟨u,v,w⟩
  have ue := hit_even u
  have ve := hit_even v
  have hk2 : 0 < k/2 := by omega
  have h := padicValNat.mul (p:=3) (by decide : (2:ℕ) ≠ 0) hk2.ne'
  rw [padicValNat.eq_zero_of_not_dvd (by decide : ¬3 ∣ (2:ℕ)),zero_add] at h
  apply same_depth_empty hk2 (show k/2 < 2*(k/2) by omega) h.symm
    (by rw [show 2*(k/2)-k/2 = k/2 by omega]) (e/2)
  exact ⟨by rwa [← ue],by rwa [show 2*(e/2+k/2) = e+k by omega],
    by rwa [show 2*(e/2+2*(k/2)) = e+2*k by omega]⟩

end TritCantor
