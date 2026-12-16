import Manuscript.Histories

/-!
Short witnesses for each initial root. The witness for a particular root
only supplies the first position and a list of distinct half-offsets.
-/
namespace LocalBounds.Manuscript
open Certificates
set_option autoImplicit false

structure FirstGroup where
  p : Nat
  offsets : List Nat

def initialCheck (k d b m z : Nat) (a : FirstGroup) : Bool :=
  let N := 3^(k+1+d)
  let x := (1+3^(k+1)*z)*mpow N 4 a.p%N
  decide (z < 3^d ∧ a.p < 3^k) && validRow b m (k+1+d) ⟨x,a.offsets⟩

theorem initial_live {k d b m z : Nat} {a : FirstGroup}
    (h : initialCheck k d b m z a = true) : LiveUnit k d b m z := by
  simp only [initialCheck,Bool.and_eq_true,decide_eq_true_eq,mpow_eq,Nat.mul_mod_mod] at h
  obtain ⟨⟨hz,hp⟩,check⟩ := h
  obtain ⟨lt,hx,_,g⟩ := validRow_sound check
  exact ⟨hz,a.p,hp,lt,hx,a.offsets,g⟩

def rootChecks (k d b m : Nat) : Nat → List FirstGroup → Bool
  | _, [] => true
  | i, a::as => initialCheck k d b m i a && rootChecks k d b m (i+1) as

def FullInterval (k d b m lo n : Nat) : Prop :=
  ∀ z, lo ≤ z → z < lo+n → LiveUnit k d b m z

theorem initial_sound {k d b m i : Nat} {xs : List FirstGroup}
    (h : rootChecks k d b m i xs = true) : FullInterval k d b m i xs.length := by
  induction xs generalizing i with
  | nil =>
    intro z lo hi
    simp only [List.length_nil] at hi
    omega
  | cons x xs ih =>
    rw [rootChecks,Bool.and_eq_true] at h
    intro z lo hi
    rw [List.length_cons] at hi
    by_cases eq : z = i
    · rw [eq]
      exact initial_live h.1
    · exact ih h.2 z (by omega) (by omega)

theorem next_interval {k d b m lo n t : Nat} (l : FullInterval k d b m lo n)
    (r : FullInterval k d b m (lo+n) t) : FullInterval k d b m lo (n+t) := by
  intro z lo' hi
  by_cases le : z < lo+n
  · exact l _ lo' le
  · exact r z (by omega) (by omega)

theorem live_wider {k d b b' m z : Nat} (bb : b ≤ b') (h : LiveUnit k d b m z) :
    LiveUnit k d b' m z := by
  obtain ⟨hz,p,hp,lt,hx,ts,o,nd,len,g⟩ := h
  exact ⟨hz,p,hp,lt,hx,ts,o,nd,len,fun t ht => ⟨Nat.le_trans (g _ ht).1 bb,(g _ ht).2⟩⟩

end LocalBounds.Manuscript
