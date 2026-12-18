import Cantor.FourthLevel

/-! The two pairs in a four-row family at two levels. -/
noncomputable section
namespace TritCantor.Paired
open Finset Erdos406Lab.Pressure Delay
open scoped Classical

variable {X : Set Z3} {f g h d : Form} {r l s i n : ℕ}
  {S T L R : Finset Z3} {u t C : ℝ}

/-- A level is available when a fork occurs anywhere in this sample. -/
def live (S : Finset Z3) (i : ℕ) : Bool := decide (∃ x ∈ S, ∃ y ∈ S, dist x y = rad i)

theorem witness : live S i = true ↔ ∃ x ∈ S, ∃ y ∈ S, dist x y = rad i := by
  simp [live]

def Cross (L R : Finset Z3) (i : ℕ) : Prop :=
  ∀ x ∈ L, ∀ y ∈ R, dist x y = rad i

theorem Cross.rev (cr : Cross L R i) : Cross R L i :=
  fun x hx y hy => (dist_comm _ _).trans (cr y hy x hx)

theorem available (h : T ⊆ S) {j : ℕ} (e : live T j = true) : live S j = true := by
  obtain ⟨x,hx,y,hy,hxy⟩ := witness.mp e
  exact witness.mpr ⟨x,h hx,y,h hy,hxy⟩

theorem no_both (bl : Block X r) (hl : ↑L ⊆ X) (hr : ↑R ⊆ X) (cr : Cross L R i)
    (ll : live L (i+r) = true) (rr : live R (i+r) = true) : False := by
  obtain ⟨x,hx,z,hz,hxz⟩ := witness.mp ll
  obtain ⟨y,hy,w,hw,hyw⟩ := witness.mp rr
  exact bl (hl hx) (hr hy) (hl hz) (hr hw) (cr x hx y hy) hxz hyw

/-- The long and complementary delays cannot be realized in opposite children. -/
def Coupled (X : Set Z3) (l s : ℕ) : Prop :=
  ∀ ⦃L R : Finset Z3⦄ ⦃i : ℕ⦄, ↑L ⊆ X → ↑R ⊆ X → Cross L R i →
    live L (i+l) = true → live R (i+s) ≠ true

theorem coupled (wf : Works f X) (wg : Works g X) (wh : Works h X) (wd : Works d X)
    (gf : Gap g f r) (hf : Gap h f l) (dg : Gap d g l)
    (_hr : 0 < r) (hs : 0 < s) (eq : l = s+r) : Coupled X l s := by
  intro L R i hl hu cr hL hR
  obtain ⟨x,hx,z,hz,hxz⟩ := witness.mp hL
  obtain ⟨y,hy,w,hw,hyw⟩ := witness.mp hR
  have hp : 0 < l := by omega
  have fixed (a b : Form) (wa : Works a X) (wb : Works b X) (ab : Gap a b l) :
      trit (b y) (i+l) = trit (b w) (i+l) := by
    have h0 : digit a b x (i+l) = 0 := by
      unfold digit
      rw [forced_equal wa wb hp ab (hl hx) (hl hz) hxz,sub_self]
    have hn : digit a b y (i+l) ≠ 0 :=
      (digit_ne wa wb (hl hx) (hu hy) ab (cr x hx y hy)).symm.trans_eq h0
    exact mixed_fixes (wa _ (hu hy) _) (wb _ (hu hy) _) (wa _ (hu hw) _) (wb _ (hu hw) _)
      (below_zero wa wb (hu hy) (hu hw) ab hyw.le (by omega)) hn
  have e := digit_ne wg wf (hu hy) (hu hw) gf hyw
  rw [show i+s+r=i+l by omega] at e
  exact e (by unfold digit; rw [fixed h f wh wf hf,fixed d g wd wg dg])

theorem trim (h : Spans S i ((sites (n+1)).erase 0)) : Spans S (i+1) (sites n) := by
  intro x hx y hy hne
  obtain ⟨j,hj,e⟩ := h x hx y hy hne
  obtain ⟨jn,hj'⟩ := mem_erase.mp hj
  have := mem_sites.mp hj'
  have ej := Int.toNat_of_nonneg this.1
  have ea := Int.toNat_of_nonneg (show 0 ≤ j - 1 by omega)
  refine ⟨j-1,mem_sites.mpr (by omega),?_⟩
  rwa [show idx (i+1) (j-1) = idx i j by unfold idx; omega]

theorem split (hf : Works f X) (sub : ↑S ⊆ X) (sp : Spans S i (sites (n+1))) :
    ∃ L R : Finset Z3, L ⊆ S ∧ R ⊆ S ∧ S.card = L.card+R.card ∧
      Spans L (i+1) (sites n) ∧ Spans R (i+1) (sites n) ∧ Cross L R i := by
  have h : (0:ℤ) ∈ sites (n+1) := mem_sites.mpr (by omega)
  have hm (j : ℤ) (e : j ∈ (sites (n+1)).erase 0) : 0 < j :=
    lt_of_le_of_ne (mem_sites.mp (mem_erase.mp e).2).1 (mem_erase.mp e).1.symm
  obtain ⟨L,R,hl,hr,e,a,b,c⟩ := partition_sample hf sub le_rfl hm
    (show Spans S i (insert 0 ((sites (n+1)).erase 0)) by rwa [insert_erase h])
  exact ⟨L,R,hl,hr,e,trim a,trim b,by simpa [Cross,idx] using c⟩

/-- A positive weight on samples bounds every cylinder by iteration. -/
theorem weight_growth (hf : Works f X) (ht : 0 < t) (hc : 0 < C)
    (W : Finset Z3 → ℕ → ℝ)
    (bounds : ∀ T j, 1 ≤ W T j ∧ W T j ≤ C)
    (one : ∀ T S : Finset Z3, ∀ i, T ⊆ S → W T (i+1) ≤ t*W S i)
    (two : ∀ S L R : Finset Z3, ∀ i, ↑S ⊆ X → L ⊆ S → R ⊆ S → Cross L R i →
      live S i = true → W L (i+1) + W R (i+1) ≤ t*W S i) : Growth X t C := by
  refine growth_of_samples hc ?_
  intro S i n sub sp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bounds S i).2 (pow_nonneg ht.le n))
  induction n generalizing S i with
  | zero =>
    have he : sites 0 = ∅ := by ext j; simp [mem_sites]
    rw [he] at sp
    rw [pow_zero,one_mul]
    exact le_trans (by exact_mod_cast singleton_case sp : (S.card:ℝ) ≤ 1) (bounds S i).1
  | succ n ih =>
    obtain ⟨L,R,hl,hr,e,sl,sr,c⟩ := split hf sub sp
    have hL := ih L (i+1) (fun _ h => sub (hl h)) sl
    have hR := ih R (i+1) (fun _ h => sub (hr h)) sr
    rw [e,pow_succ,mul_assoc,Nat.cast_add]
    by_cases le : L.Nonempty
    · by_cases re : R.Nonempty
      · obtain ⟨x,hx⟩ := le
        obtain ⟨y,hy⟩ := re
        have hh := witness.mpr ⟨x,hl hx,y,hr hy,c x hx y hy⟩
        refine le_trans (add_le_add hL hR) ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (two S L R i sub hl hr c hh) (pow_nonneg ht.le n)
      · rw [not_nonempty_iff_eq_empty.mp re,card_empty,Nat.cast_zero,add_zero]
        exact le_trans hL (mul_le_mul_of_nonneg_left (one L S i hl) (pow_nonneg ht.le n))
    · rw [not_nonempty_iff_eq_empty.mp le,card_empty,Nat.cast_zero,zero_add]
      exact le_trans hR (mul_le_mul_of_nonneg_left (one R S i hr) (pow_nonneg ht.le n))

end TritCantor.Paired
