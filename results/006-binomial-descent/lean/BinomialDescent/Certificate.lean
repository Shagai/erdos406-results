import BinomialDescent.Core

/-!
Certificates of impossibility may propagate from either end of the word.
A positive return instead carries a remainder for each live state. All
certificates are checked by reduction, including the coverage of the range.
-/
namespace BinomialDescent

/-- A lower clean power or an odd divisor will suffice for descent. -/
def Descent (N : ℕ) : Prop :=
  (∃ V, Clean V ∧ (N = 4 * V ∨ N = 256 * V)) ∨
  ∃ o : ℕ, 1 < o ∧ o.Coprime 2 ∧ o ∣ N

theorem zero_descent : Descent 0 :=
  .inl ⟨0, clean_zero, .inl rfl⟩

/-- The contract of a single certificate, with no constraint on word length. -/
def Valid (q m : ℕ) : Prop :=
  ∀ N A, Picks N A → q * A = m * N → Descent N

def onDigits (q m : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  f m 0 && f 0 1 && f q 1

theorem onDigits_spec {q m r d : ℕ} {f : ℕ → ℕ → Bool}
    (hf : onDigits q m f = true) (hd : Digit q m r d) : f r d = true := by
  simp only [onDigits, Bool.and_eq_true] at hf
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hf.1.1
  · exact hf.1.2
  · exact hf.2

def has (s : List ℕ) (z : ℕ) : Bool := s.any (fun u => u == z)

theorem has_iff {s : List ℕ} {z : ℕ} : has s z = true ↔ z ∈ s := by
  simp [has, List.any_eq_true]

/-- A forward-closed list with no incoming edge to m except its zero loop. -/
def upOK (q m : ℕ) (s : List ℕ) : Bool :=
  has s m && s.all (fun z => onDigits q m fun r d =>
    let a := z + 2*r
    let t := a / 3
    !(a % 3 == 0) || (has s t && (!(t == m) || ((z == m) && (d == 0)))))

theorem up_valid {q m : ℕ} (h₀ : 0 < m) (hm : m < q)
    {s : List ℕ} (h : upOK q m s = true) : Valid q m := by
  simp only [upOK, Bool.and_eq_true, has_iff, List.all_eq_true] at h
  let P (z U : ℕ) := z ∈ s → z = m ∧ U = 0
  have hi : Invariant q m P := by
    refine ⟨fun _ => ⟨rfl, rfl⟩, ?_⟩
    intro z t r d U _ _ hd he hp hz
    have hg := onDigits_spec (h.2 z hz) hd
    simp only [← he, show 3*t % 3 = 0 by omega, show 3*t / 3 = t by omega,
      beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, has_iff] at hg
    obtain ⟨rfl, rfl⟩ := hp hg.1
    simpa using hg.2
  intro N A hs he
  obtain ⟨_, rfl⟩ := invariant_at_root h₀ hm hi hs he h.1
  exact zero_descent

/-- A backward-closed list with no outgoing edge from m except its zero loop. -/
def downOK (q m : ℕ) (s : List ℕ) : Bool :=
  has s m && s.all (fun t => onDigits q m fun r d =>
    let z := 3*t - 2*r
    (z == 0) || decide (q ≤ z) ||
    (has s z && (!(z == m) || ((t == m) && (d == 0)))))

theorem down_valid {q m : ℕ} (h₀ : 0 < m) (hm : m < q)
    {s : List ℕ} (h : downOK q m s = true) : Valid q m := by
  simp only [downOK, Bool.and_eq_true, has_iff, List.all_eq_true] at h
  let P (z U : ℕ) := z ∈ s ∧ (z = m → U = 0)
  have hi : Invariant q m P := by
    refine ⟨⟨h.1, fun _ => rfl⟩, ?_⟩
    intro z t r d U hz hb hd he hp
    have hg := onDigits_spec (h.2 t hp.1) hd
    simp only [show 3*t - 2*r = z by omega, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, has_iff, Bool.not_eq_true, beq_iff_eq, beq_eq_false_iff_ne] at hg
    rcases hg with hl | ⟨hs, hc⟩
    · omega
    refine ⟨hs, ?_⟩
    intro heq
    obtain ⟨ht, rfl⟩ := hc.resolve_left (by simp [heq])
    rw [hp.2 ht]
  intro N A hs he
  have hz := (invariant_at_root h₀ hm hi hs he).2 rfl
  exact hz.symm ▸ zero_descent


/-- In a returning graph, a live state records a residue w so that every suffix
has value w + F V with V clean. The dead states cannot reach m at all. -/
structure Block where
  factor : ℕ
  oddPart : ℕ
  dead : List ℕ
  live : List (ℕ × ℕ)

def factorOK (b : Block) : Bool :=
  (b.factor == 4) || (b.factor == 256) ||
    decide (1 < b.oddPart ∧ b.oddPart.Coprime 2 ∧ b.oddPart ∣ b.factor)

def deadOK (q m : ℕ) (b : Block) : Bool :=
  !(has b.dead m) && b.dead.all (fun z => onDigits q m fun r _ =>
    let a := z+2*r
    !(a % 3 == 0) || has b.dead (a/3))

def liveOK (q m : ℕ) (b : Block) : Bool :=
  b.live.any (fun e => (e.1 == m) && (e.2 == 0)) &&
  b.live.all (fun e =>
    (!(e.1 == m) || (e.2 == 0)) &&
    onDigits q m fun r d =>
      let a := e.1 + 2*r
      !(a % 3 == 0) || has b.dead (a/3) ||
      b.live.any (fun f => (f.1 == a/3) &&
        ((3*f.2+d == e.2) || (3*f.2+d == e.2+b.factor))))

def blockOK (q m : ℕ) (b : Block) : Bool :=
  factorOK b && deadOK q m b && liveOK q m b

theorem block_valid {q m : ℕ} (h₀ : 0 < m) (hm : m < q)
    {b : Block} (h : blockOK q m b = true) : Valid q m := by
  simp only [blockOK, deadOK, liveOK, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, beq_iff_eq, Bool.or_eq_true] at h
  obtain ⟨⟨hf, hmd, hdead⟩, ⟨⟨_,_⟩, hr⟩, hlive⟩ := h
  simp only [Prod.mk.injEq] at hr
  let P (z U : ℕ) := z ∉ b.dead ∧ ∀ w, (z,w) ∈ b.live →
    ∃ V, Clean V ∧ U = w + b.factor*V
  have hi : Invariant q m P := by
    constructor
    · refine ⟨fun he => ?_, fun w hw => ?_⟩
      · simp [has_iff.mpr he] at hmd
      · have hw0 := (hlive _ hw).1
        simp at hw0
        exact ⟨0, clean_zero, by simp [hw0]⟩
    intro z t r d U _ _ hd he hp
    have hmod : (z + 2*r) % 3 = 0 := by omega
    have hdiv : (z + 2*r) / 3 = t := by omega
    constructor
    · intro hz
      have hg := onDigits_spec (hdead z hz) hd
      simp [hmod, hdiv, has_iff, hp.1] at hg
    intro w hw
    have hg := onDigits_spec (hlive (z,w) hw).2 hd
    simp only [hmod, hdiv, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
      has_iff, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hg
    obtain ⟨⟨t',w'⟩, hw', ht, heq⟩ := hg.resolve_left hp.1
    change t' = t at ht
    subst t'
    obtain ⟨V,hc,hv⟩ := hp.2 w' hw'
    change 3*w'+d = w ∨ 3*w'+d = w+b.factor at heq
    rcases heq with h0 | h1
    · refine ⟨3*V, by simpa using clean_cons hc (d := 0) (by decide), ?_⟩
      rw [hv, ← h0]
      ring
    · refine ⟨3*V+1, clean_cons hc le_rfl, ?_⟩
      calc
        _ = (3*w'+d) + b.factor*(3*V) := by rw [hv]; ring
        _ = _ := by rw [h1]; ring
  intro N A hs he
  obtain ⟨w₁,w₂⟩ := hr.2
  have hroot : (m,0) ∈ b.live := by rw [← w₁, ← w₂]; exact hr.1
  obtain ⟨V,hc,hv⟩ := (invariant_at_root h₀ hm hi hs he).2 0 hroot
  rw [zero_add] at hv
  simp only [factorOK, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
  rcases hf with (h4 | h256) | ⟨ho, hco, hdiv⟩
  · exact .inl ⟨V,hc,.inl (by rw [hv,h4])⟩
  · exact .inl ⟨V,hc,.inr (by rw [hv,h256])⟩
  · exact .inr ⟨_,ho,hco,by rw [hv]; exact dvd_mul_of_dvd_left hdiv _⟩


/-- A proof object describing one finite invariant. -/
inductive Cert
  | up (s : List ℕ)
  | down (s : List ℕ)
  | block (b : Block)

def Cert.verify (q m : ℕ) : Cert → Bool
  | .up s => upOK q m s
  | .down s => downOK q m s
  | .block b => blockOK q m b

theorem Cert.sound {q m : ℕ} (h₀ : 0 < m) (hm : m < q) (c : Cert)
    (h : c.verify q m = true) : Valid q m := by
  cases c with
  | up s => exact up_valid h₀ hm (s := s) h
  | down s => exact down_valid h₀ hm (s := s) h
  | block b => exact block_valid h₀ hm (b := b) h

/-- Consecutive certificates are indexed by position, with no gaps or duplicates. -/
def run (q hi : ℕ) : ℕ → List Cert → Bool
  | lo, [] => lo == hi
  | lo, c :: cs => c.verify q lo && run q hi (lo+1) cs

def Covered (q lo hi : ℕ) : Prop :=
  ∀ m : ℕ, lo ≤ m → m < hi → 0 < m → m < q → Valid q m

theorem run_sound (q lo hi : ℕ) (cs : List Cert) (h : run q hi lo cs = true) :
    Covered q lo hi := by
  induction cs generalizing lo with
  | nil =>
    simp only [run, beq_iff_eq] at h
    intro m hl hr
    omega
  | cons c cs ih =>
    simp only [run, Bool.and_eq_true] at h
    intro m hl hr h₀ hm
    rcases hl.eq_or_lt with he | hlt
    · subst lo
      exact c.sound h₀ hm h.1
    · exact ih _ h.2 m hlt hr h₀ hm

theorem Covered.join {q lo mid hi : ℕ} (a : Covered q lo mid) (b : Covered q mid hi) :
    Covered q lo hi := by
  intro m hl hr
  rcases lt_or_ge m mid with hm | hm
  · exact a m hl hm
  · exact b m hm hr

end BinomialDescent
