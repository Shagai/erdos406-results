import Wide.Batch
import KernelLong.Basics

/-! The only inputs to a shard are positions and affine forms. Check the
complete list at each cut, including the mask values carried by each row. -/
namespace LocalBounds.Wide
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

def sameMask (a b : Masks) :=
  Nat.beq a.inv b.inv && Nat.beq a.big b.big && Nat.beq a.small b.small

def same : Data → Data → Bool
  | .nil,.nil => true
  | .cons p q w m t,.cons p' q' w' m' t' =>
    Nat.beq p p' && Nat.beq q q' && Nat.beq w w' && sameMask m m' && same t t'
  | _,_ => false

theorem same_eq {xs ys : Data} (h : same xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons p q w m t ih =>
    cases ys with
    | nil => contradiction
    | cons p' q' w' m' t' =>
      cases m
      cases m'
      simp only [same,sameMask,Bool.and_eq_true,Nat.beq_eq] at h
      obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,⟨⟨rfl,rfl⟩,rfl⟩⟩,tail⟩ := h
      rw [ih tail]

theorem join {n z stride : Nat} {xs a b c : Data}
    (a₀ : Handles n z (3*stride) a)
    (a₁ : Handles n (z+stride) (3*stride) b)
    (a₂ : Handles n (z+(stride+stride)) (3*stride) c)
    (cert : (same (split xs).zero a && same (split xs).one b && same (split xs).two c) = true) :
    Handles (n+1) z stride xs := by
  simp only [Bool.and_eq_true] at cert
  apply combine
  · rwa [same_eq cert.1.1]
  · rwa [same_eq cert.1.2]
  · rwa [same_eq cert.2]

def validMask (w : Nat) (m : Masks) : Bool :=
  Nat.beq (Nat.mod (Nat.mul m.inv w) 177147) 1 &&
    Nat.beq m.big (dbl (build 177147 (m.inv%177147) 11) 177147) &&
    Nat.beq m.small (dbl (build 243 (m.inv%243) 5) 243)

def proper (bound : Nat) : Data → Bool
  | .nil => true
  | .cons p _ w m t => Nat.ble (rank p) bound && validMask w m && proper (rank p) t

theorem proper_sound {bound : Nat} {xs : Data} (h : proper bound xs = true) :
    xs.Lawful ∧ xs.Sorted ∧ ∀ t ∈ xs.positions, rank t ≤ bound := by
  induction xs generalizing bound with
  | nil => exact ⟨trivial,.nil,by simp [Data.positions]⟩
  | cons p q w m xs ih =>
    simp only [proper,validMask,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
    obtain ⟨⟨lt,⟨⟨inv,big⟩,small⟩⟩,rest⟩ := h
    obtain ⟨ok,ord,lo⟩ := ih rest
    refine ⟨⟨⟨inv,big,small⟩,ok⟩, List.pairwise_cons.mpr ⟨lo,ord⟩, ?_⟩
    intro t mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact lt
    · exact Nat.le_trans (lo t mem) lt

def sameRows : Rows → Rows → Bool
  | .nil,.nil => true
  | .cons p q w t,.cons p' q' w' t' =>
    Nat.beq p p' && Nat.beq q q' && Nat.beq w w' && sameRows t t'
  | _,_ => false

theorem sameRows_eq {xs ys : Rows} (h : sameRows xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons p q w t ih =>
    cases ys with
    | nil => contradiction
    | cons p' q' w' t' =>
      simp only [sameRows,Bool.and_eq_true,Nat.beq_eq] at h
      obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,tail⟩ := h
      rw [ih tail]

def sideRows (s : Bool) (ys : Rows) : Data → Rows
  | .nil => ys
  | .cons p q w _ xs =>
    let t := sideRows s ys xs
    if second p = s then .cons p q w t else t

theorem side_hit {s : Bool} {ys : Rows} {xs : Data} {n u t : Nat}
    (h : Rows.Active n u t (sideRows s ys xs)) : Rows.Active n u t ys ∨ Usable n u t xs := by
  induction xs with
  | nil => exact .inl h
  | cons p q w m xs ih =>
    rw [sideRows] at h
    split at h
    · rcases h with take|skip
      · exact .inr (.inl take)
      · exact (ih skip).imp_right Or.inr
    · exact (ih h).imp_right Or.inr

def matchesRoot (i : Nat) (pts : Kernel.Points) (xs : Data) : Bool :=
  proper 9565938 xs && sameRows (seed 14 i pts) (sideRows true (sideRows false .nil xs) xs)

def Root (i : Nat) : Prop :=
  ∀ u ps, Cluster ps span 4 → ¬AllSecond ps →
    (∀ t ∈ ps, t < span+span ∧ good 57 ((1+3^(long.k+1)*(i+long.roots*u))*4^t) = true) →
    Accounted (i+81*(u%3^12)) (u/3^12) ps

theorem activate {c : Case} {i u t : Nat} {xs : Rows} (hk : c.k ≤ 18)
    (eq : seed c.k i (anchors c) = xs) (bound : t < c.period+c.span)
    (h : good 57 ((1+3^(c.k+1)*(i+c.roots*u))*4^t) = true) :
    Rows.Active 38 u t xs := by
  rw [← eq]
  exact start_active hk bound h

theorem root {pts all : Kernel.Points} {i : Nat} {xs : Data}
    (scanAll : Kernel.Long.Segment 0 9565938 all)
    (kept : Kernel.Long.Selected i all pts)
    (eq : matchesRoot i pts xs = true)
    (checked : Handles 12 i 81 xs) : Root i := by
  obtain ⟨p,h⟩ := (Bool.and_eq_true _ _).mp eq
  obtain ⟨ok,ord,_⟩ := proper_sound p
  intro u ps cl fst live
  apply checked ok ord u ps cl fst
  intro t ht
  have eqRows : seed 14 i (anchors long) = sideRows true (sideRows false .nil xs) xs := by
    rw [Kernel.Long.anchors_eq scanAll, ← Kernel.Long.retain_eq i all, kept.eq, sameRows_eq h]
  have found : Rows.Active 38 u t (sideRows true (sideRows false .nil xs) xs) := by
    exact activate (c:=long) (i:=i) (u:=u) (by decide) eqRows (live t ht).1 (live t ht).2
  rcases side_hit found with h|h
  · exact (side_hit h).resolve_left (by simp [Rows.Active])
  · exact h

end
end LocalBounds.Wide
