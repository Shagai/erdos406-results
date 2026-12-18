import Cantor.Blocks

/-! Exact counts of extendible prefixes in the known triple. -/
noncomputable section
namespace TritCantor.Blocks
open Finset
open scoped Classical

variable {x : Z3} {n r p a d : ℕ}

theorem small (ha : a < 3^d) (hn : n ≤ d) (y : Z3) :
    pre (↑a+3^d*y) n = pre a n := by
  have h := join_pre ha y 0
  rw [Nat.add_zero,pre_zero,mul_zero,add_zero] at h
  have h' : pre (↑a+3^d*y) d = pre a d := by rw [h,nat_pre,Nat.mod_eq_of_lt ha]
  exact pre_eq.mpr ((pre_eq.mp h').trans (rad_decreasing.antitone hn))

theorem left_pre (y : Z3) (n : ℕ) : pre (3*y) (n+1) = 3*pre y n := by
  simpa [add_comm] using join_pre (d:=1) (a:=0) (by decide) y n

theorem right_pre (y : Z3) (n : ℕ) :
    pre (1+3^6*y) (n+1) = 1+729*pre y (n-5) := by
  by_cases hn : 5 ≤ n
  · rw [show n+1=6+(n-5) by omega]
    simpa using join_pre (d:=6) (a:=1) (by decide) y (n-5)
  have h := small (a:=1) (d:=6) (n:=n+1) (by decide) (by omega) y
  have hp : 1 < 3^(n+1) := by
    rw [pow_succ]
    have : 0 < 3^n := by positivity
    omega
  rw [nat_pre,Nat.mod_eq_of_lt hp,Nat.cast_one] at h
  rw [h,show n-5=0 by omega,pre_zero,mul_zero,add_zero]

theorem split (n : ℕ) : boxes X (n+1) =
    (boxes X n).image (fun p => 3*p) ∪
    (boxes X (n-5)).image (fun p => 1+729*p) := by
  ext p
  rw [mem_boxes,mem_union,mem_image,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases alternatives hx with (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
    · exact .inl ⟨pre y n,mem_boxes.mpr ⟨y,hy,rfl⟩,(left_pre y n).symm⟩
    exact .inr ⟨pre y (n-5),mem_boxes.mpr ⟨y,hy,rfl⟩,(right_pre y n).symm⟩
  rintro (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
  · obtain ⟨y,hy,rfl⟩ := mem_boxes.mp hp
    exact ⟨_,(zero y).mpr hy,left_pre y n⟩
  obtain ⟨y,hy,rfl⟩ := mem_boxes.mp hp
  exact ⟨_,(one y).mpr hy,right_pre y n⟩

def F (n : ℕ) := (boxes X n).card

theorem base : F 0 = 1 := by
  have e : boxes X 0 = {0} := by
    ext a
    simp only [mem_boxes,mem_singleton,pre_zero]
    exact ⟨fun ⟨_,_,h⟩ => h.symm,fun h => ⟨0,contains_zero,h.symm⟩⟩
  rw [F,e,card_singleton]

theorem recurrence (n : ℕ) : F (n+1) = F n+F (n-5) := by
  unfold F
  rw [split,card_union_of_disjoint,card_image_iff.mpr,card_image_iff.mpr]
  · intro a _ b _ h
    dsimp at h
    omega
  · intro a _ b _ h
    dsimp at h
    omega
  rw [disjoint_left]
  intro c hc he
  obtain ⟨a,_,rfl⟩ := mem_image.mp hc
  obtain ⟨b,_,h⟩ := mem_image.mp he
  omega

theorem pad (r : ℕ) (hx : x ∈ X) : (3:Z3)^r*x ∈ X := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [pow_succ',mul_assoc,zero]
    exact ih

theorem head (hx : x ∈ X) : ∃ y ∈ X, x = ↑(pre x 1)+3*y := by
  rcases alternatives hx with (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
  · refine ⟨y,hy,?_⟩
    rw [left_pre y 0,pre_zero,mul_zero,Nat.cast_zero,zero_add]
  refine ⟨3^5*y,pad 5 hy,?_⟩
  rw [right_pre y 0,pre_zero,mul_zero,add_zero,Nat.cast_one,← mul_assoc,← pow_succ']

theorem tail (r : ℕ) (hx : x ∈ X) : ∃ y ∈ X, x = ↑(pre x r)+3^r*y := by
  induction r with
  | zero => exact ⟨x,hx,by simp⟩
  | succ r ih =>
    obtain ⟨y,hy,h⟩ := ih
    obtain ⟨z,hz,h'⟩ := head hy
    refine ⟨z,hz,?_⟩
    have he := join_pre (pre_lt x r) y 1
    rw [← h] at he
    rw [he,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    rw [h'] at h
    exact h.trans (by ring)

theorem below (p r n : ℕ) : (boxes (X ∩ cylinder r p) (r+n)).card ≤ F n := by
  have h : boxes (X ∩ cylinder r p) (r+n) ⊆ (boxes X n).image (fun a => p+3^r*a) := by
    intro a ha
    obtain ⟨x,⟨hx,hp⟩,rfl⟩ := mem_boxes.mp ha
    obtain ⟨y,hy,he⟩ := tail r hx
    refine mem_image.mpr ⟨_,mem_boxes.mpr ⟨y,hy,rfl⟩,?_⟩
    change pre x r = p at hp
    have he' := join_pre (pre_lt x r) y n
    rw [← he,hp] at he'
    exact he'.symm
  exact (card_le_card h).trans card_image_le

end TritCantor.Blocks
