import Manuscript.Histories

/-!
The span criterion of Section 2. A block in an increasing filtered list
is consecutive in that list. It need not be consecutive among all positions.
-/
namespace LocalBounds.Manuscript
open Certificates
set_option autoImplicit false

def passes (k d z p : Nat) := good (k+1+d) ((1+3^(k+1)*z)*4^p)

def positions (k d b z : Nat) := (List.range (3^k+b)).filter (passes k d z)

/-- A contiguous block starting in the first period, of at least the
target size. Keeping its first m entries gives the span test in the paper. -/
def HasRun (k d b m z : Nat) : Prop :=
  ∃ p < 3^k, ∃ before rest after : List Nat,
    positions k d b z = before ++ (p::rest) ++ after ∧
    m ≤ (p::rest).length ∧ ∀ t ∈ p::rest, p ≤ t ∧ t ≤ p+b

theorem pass_offset (k d p z t : Nat) :
    good (k+1+d) (start k d p z * 4^t) = passes k d z (p+t) := by
  rw [passes,Nat.pow_add 4,← Nat.mul_assoc]
  exact good_congr (Nat.mod_mul_mod ..)

theorem start_unit (k d p z : Nat) : start k d p z % 3 = 1 := by
  have lt : 1 ≤ k+1+d := by omega
  rw [start,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 lt), Nat.mul_mod,
    Nat.pow_one,Nat.pow_succ',Nat.mul_assoc 3, Nat.add_mul_mod_self_left,pow4_unit]

theorem split_span {P p : Nat} (hp : p < P) (b : Nat) :
    List.range (P+b) = List.range' 0 p ++ List.range' p (b+1) ++
      List.range' (p+(b+1)) (P-p-1) := by
  rw [List.range_eq_range',show P+b=p+(b+1)+(P-p-1) by omega]
  simp only [← List.range'_append_1,Nat.zero_add]

theorem run_of_live {k d b m z : Nat} (h : LiveUnit k d b m z) : HasRun k d b m z := by
  obtain ⟨_,p,hp,_,_,ts,zero,nd,sz,ok⟩ := h
  let f := passes k d z
  have pass : ∀ t ∈ ts, f (p+t) = true := fun t ht => (pass_offset k d p z t).symm.trans (ok t ht).2
  have first : f p = true := pass 0 zero
  let rest := (List.range' (p+1) b).filter f
  have segment : (List.range' p (b+1)).filter f = p::rest := by
    rw [List.range'_succ, List.filter_cons_of_pos first]
  refine ⟨p,hp,(List.range' 0 p).filter f,rest,(List.range' (p+(b+1)) (3^k-p-1)).filter f,?_,?_,?_⟩
  · rw [positions,split_span hp b,List.filter_append,List.filter_append,segment]
  · have all : ∀ a ∈ ts.map (p+·), a ∈ p::rest := by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
      rw [← segment]
      have le := (ok _ ht).1
      exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr (by omega), pass _ ht⟩
    have le := subset_size (offsets_size nd) all
    rw [List.length_map] at le
    exact Nat.le_trans sz le
  · intro t ht
    rw [← segment] at ht
    have a := List.mem_range'_1.mp (List.mem_filter.mp ht).1
    omega

theorem live_of_run {k d b m z : Nat} (hz : z < 3^d) (h : HasRun k d b m z) :
    LiveUnit k d b m z := by
  obtain ⟨p,hp,before,rest,after,eq,sz,span⟩ := h
  have nd : (positions k d b z).Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  rw [eq] at nd
  have sub := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1
  refine ⟨hz,p,hp,Nat.mod_lt _ (Nat.pow_pos (by decide)),start_unit ..,
    (p::rest).map (·-p),List.mem_map.mpr ⟨p,by simp,Nat.sub_self _⟩,?_,by simpa using sz,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ sub
    intro a c ha hc neq same
    have lo := (span _ ha).1
    have lo' := (span _ hc).1
    exact neq (by omega)
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    obtain ⟨lo,hi⟩ := span _ ha
    have inList : a ∈ positions k d b z := by
      rw [eq]
      exact List.mem_append_left _ (List.mem_append_right _ ha)
    rw [pass_offset,Nat.add_sub_of_le lo]
    exact ⟨by omega,(List.mem_filter.mp inList).2⟩

theorem span_criterion {k d b m z : Nat} (hz : z < 3^d) :
    LiveUnit k d b m z ↔ HasRun k d b m z := ⟨run_of_live,live_of_run hz⟩

end LocalBounds.Manuscript
