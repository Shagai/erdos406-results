import Manuscript.Arithmetic
import Manuscript.Consequences

/-!
Relate the two files of depth-57 leaves to the first-unit census.
The labels below use k = K-1 and d = H-K. A live label has a first
position in the period and a group of offsets within the inclusive span.
-/
namespace LocalBounds.Manuscript
open Certificates
set_option autoImplicit false
set_option maxHeartbeats 2000000

structure Coordinate where
  x : Nat
  p : Nat
  z : Nat
  j : Nat

def coordinate (k d : Nat) (a : Coordinate) : Bool :=
  let N := 3^(k+1+d)
  let t := 1+3^(k+1)*a.z
  decide (a.p < 3^k ∧ a.z < 3^d ∧ a.j < 3^d) &&
    Nat.beq (mpow N 4 (3^k*a.j)) t &&
    Nat.beq (t * mpow N 4 a.p % N) a.x

def start (k d p z : Nat) := (1+3^(k+1)*z)*4^p%3^(k+1+d)

theorem coordinate_sound {k d : Nat} {a : Coordinate} (h : coordinate k d a = true) :
    a.p < 3^k ∧ a.z < 3^d ∧ a.j < 3^d ∧
    label k d a.j = a.z ∧ start k d a.p a.z = a.x := by
  simp only [coordinate,Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq,mpow_eq,label_eq,
    Nat.mul_mod_mod] at h
  obtain ⟨⟨⟨p,z,j⟩,eq⟩,x⟩ := h
  exact ⟨p,z,j,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (Nat.add_left_cancel eq),x⟩

def LiveUnit (k d b m z : Nat) : Prop :=
  z < 3^d ∧ ∃ p < 3^k, Viable b m (k+1+d) (start k d p z)

def LiveExponent (k d b m j : Nat) : Prop :=
  j < 3^d ∧ ∃ p < 3^k, Viable b m (k+1+d) (4^(j*3^k+p)%3^(k+1+d))

theorem start_exp (k d j p : Nat) :
    4^(j*3^k+p)%3^(k+1+d) = start k d p (label k d j) := by
  rw [Nat.pow_add,Nat.mul_comm j,← Nat.mod_mul_mod,label_eq]
  rfl

theorem live_equiv {k d b m j : Nat} (hj : j < 3^d) :
    LiveExponent k d b m j ↔ LiveUnit k d b m (label k d j) := by
  have lt : label k d j < 3^d := Nat.mod_lt _ (Nat.pow_pos (by decide))
  simp only [LiveExponent,LiveUnit,hj,lt,start_exp,true_and]

/-- The map of exponent labels commutes with truncation. Consequently
the same root permutation applies at each deeper level. -/
theorem label_parent {k d e j : Nat} (de : d ≤ e) :
    label k e j%3^d = label k d (j%3^d) := by
  have eq : Cong (3^(k+1+d)) (4^(3^k*j)) (4^(3^k*(j%3^d))) := by
    have per := periods (k:=k+d) (Nat.dvd_mul_right (3^(k+d)) (j/3^d))
    rw [show k+d+1=k+1+d by omega] at per
    have eq := Cong.mul (show Cong (3^(k+1+d)) (4^(3^k*(j%3^d)))
      (4^(3^k*(j%3^d))) from rfl) per
    rw [Nat.mul_one,← Nat.pow_add,Nat.pow_add 3 k d, Nat.mul_assoc, ← Nat.mul_add,Nat.mod_add_div] at eq
    exact eq
  unfold label
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 de),
    ← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (4^(3^k*(j%3^d))),
    ← Nat.pow_add,eq]

def noRepeats : List Nat → Bool
  | [] => true
  | x::xs => xs.all (fun y => !(Nat.beq x y)) && noRepeats xs

theorem noRepeats_sound {xs : List Nat} (h : noRepeats xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [noRepeats, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨fun mem => ?_,ih h.2⟩
    have ne := List.all_eq_true.mp h.1 _ mem
    simp at ne

structure LabelCensus (k d b m n : Nat) (cs : List Coordinate) : Prop where
  size : cs.length = n
  uniqueZ : (cs.map Coordinate.z).Nodup
  uniqueJ : (cs.map Coordinate.j).Nodup
  units : ∀ z, z ∈ cs.map Coordinate.z ↔ LiveUnit k d b m z
  exponents : ∀ j, j ∈ cs.map Coordinate.j ↔ LiveExponent k d b m j

theorem labels_exact {k d b m n : Nat} {xs : List Entry} {cs : List Coordinate}
    (ok : ExactPage b m (k+1+d) xs)
    (coords : cs.all (coordinate k d) = true)
    (matchX : cs.map Coordinate.x = xs.map Entry.x)
    (size : cs.length = n)
    (nz : noRepeats (cs.map Coordinate.z) = true) (nj : noRepeats (cs.map Coordinate.j) = true) :
    LabelCensus k d b m n cs := by
  have valid := List.all_eq_true.mp coords
  have row : ∀ a ∈ cs, Viable b m (k+1+d) a.x := by
    intro a ha
    rw [← ok.iff_viable,← matchX]
    exact List.mem_map_of_mem ha
  have units : ∀ z, z ∈ cs.map Coordinate.z ↔ LiveUnit k d b m z := by
    intro z
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      obtain ⟨hp,hz,_,_,eq⟩ := coordinate_sound (valid _ ha)
      exact ⟨hz,a.p,hp,eq.symm ▸ row _ ha⟩
    · rintro ⟨hz,p,hp,h⟩
      rw [← ok.iff_viable,← matchX] at h
      obtain ⟨a,ha,hx⟩ := List.mem_map.mp h
      obtain ⟨hp',hz',_,_,eq⟩ := coordinate_sound (valid _ ha)
      have f : Cong (3^(k+1+d)) a.x ((1+3^(k+1)*a.z)*4^a.p) := by
        rw [← eq,start,Cong,Nat.mod_mod]
      have g : Cong (3^(k+1+d)) a.x ((1+3^(k+1)*z)*4^p) := by
        rw [hx,start,Cong,Nat.mod_mod]
      exact List.mem_map.mpr ⟨a,ha,(code_unique hp' hp hz' hz f g).2⟩
  refine ⟨size,noRepeats_sound nz,noRepeats_sound nj,units,fun j => ?_⟩
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,hj,eq,_⟩ := coordinate_sound (valid _ ha)
    exact (live_equiv hj).mpr ((units _).mp (List.mem_map.mpr ⟨a,ha,eq.symm⟩))
  · intro h
    have live := (live_equiv h.1).mp h
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp ((units _).mpr live)
    obtain ⟨_,_,hj,eq',_⟩ := coordinate_sound (valid _ ha)
    obtain ⟨i,_,_,unique⟩ := label_bijection k d _ live.1
    exact List.mem_map.mpr ⟨a,ha,(unique _ hj (eq'.trans eq)).trans (unique j h.1 rfl).symm⟩

end LocalBounds.Manuscript
