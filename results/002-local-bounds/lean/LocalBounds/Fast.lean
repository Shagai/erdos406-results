import LocalBounds.Coverage
import LocalBounds.Tables

/-!
A second presentation of the four-hit checker for kernel reduction. Primitive
recursors keep proof terms small. The equivalence below justifies every
optimization and avoids trusting any code generator.
-/
namespace LocalBounds.Kernel
open Rows
noncomputable section
def addRow (p q w : Nat) (r : Rows) :=
  Bool.rec (motive:=fun _ => Rows) (Rows.cons p (Nat.div q 3) w r) r (Nat.beq (Nat.mod q 3) 2)
def splitFast : Rows → Children := Rows.rec (motive:=fun _ => Children) ⟨nil,nil,nil⟩
  (fun p q w _ z => ⟨addRow p q w z.zero, addRow p (Nat.add q w) w z.one, addRow p (Nat.add q (Nat.add w w)) w z.two⟩)
def near (p b : Nat) (s : Rows) := Rows.casesOn (motive:=fun _ => Bool) s false fun _ _ _ t =>
  Rows.casesOn (motive:=fun _ => Bool) t false fun _ _ _ v =>
  Rows.casesOn (motive:=fun _ => Bool) v false fun p' _ _ _ => Nat.ble p (Nat.add p' b)
def cut (b : Nat) : Rows → Rows := Rows.rec (motive:=fun _ => Rows) nil
  fun p q w tail t => Bool.rec (motive:=fun _ => Rows) t (Rows.cons p q w tail) (near p b tail)
def fast (b : Nat) (f : Nat → Rows → Bool) : Nat → Rows → Nat → Nat → Bool :=
  Nat.rec (motive:=fun _ => Rows → Nat → Nat → Bool)
    (fun ys r _ => f r ys)
    (fun _ cont ys r s =>
      Rows.casesOn (motive:=fun _ => Bool) (cut b ys) true fun p q w tail =>
        let ch := splitFast (.cons p q w tail)
        let step := Nat.mul 3 s
        (cont ch.zero r step && cont ch.one (Nat.add r s) step) && cont ch.two (Nat.add r (Nat.add s s)) step)
def quickGood : Nat → Nat → Bool :=
 Nat.rec (motive:=fun _ => Nat → Bool) (fun _ => true) (fun _ step q =>
   Bool.rec (motive:=fun _ => Bool) (step (Nat.div q 3)) false (Nat.beq (Nat.mod q 3) 2))
def start (i : Nat) : List (Nat × Nat) → Rows :=
 List.rec (motive:=fun _ => Rows) .nil fun pw _ acc =>
   let w := pw.2
   let q := Nat.add (Nat.div w 531441) (Nat.mul i w)
   Bool.rec (motive:=fun _ => Rows) acc
     (Rows.cons pw.1 (Nat.mod (Nat.div q 2187) 1350851717672992089) (Nat.mod w 1350851717672992089) acc)
     (quickGood 7 q)

theorem quickGood_eq (d q : Nat) : quickGood d q = good d q := by
  induction d generalizing q with
  | zero => rfl
  | succ d ih =>
    change Bool.rec (motive:=fun _ => Bool) (quickGood d (q/3)) false (Nat.beq (q%3) 2) = _
    rw [good, ih]
    cases h : Nat.beq (q%3) 2 with
    | true => rw [Nat.beq_eq] at h; rw [h]; rfl
    | false =>
      have h' : q % 3 ≠ 2 := by intro e; rw [e] at h; contradiction
      simp [h']

theorem start_eq (i : Nat) (as : List (Nat × Nat)) : start i as = seed 11 i as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    let q := a.2 / 531441 + i*a.2
    change Bool.rec (motive:=fun _ => Rows) (start i as)
        (cons a.1 (q / 2187 % 3^38) (a.2 % 3^38) (start i as)) (quickGood 7 q) =
      (if good 7 q then cons a.1 (q / 2187 % 3^38) (a.2 % 3^38) (seed 11 i as)
       else seed 11 i as)
    rw [ih, quickGood_eq]
    cases good 7 q <;> rfl

theorem addRow_eq (p q w : Nat) (rs : Rows) : addRow p q w rs = emit p q w rs := by
  unfold addRow emit
  change Bool.rec (motive:=fun _ => Rows) (cons p (q/3) w rs) rs (Nat.beq (q%3) 2) = _
  by_cases h : q%3 = 2
  · rw [if_pos h, h]; rfl
  · have bad := Bool.eq_false_iff.mpr (show Nat.beq (q%3) 2 ≠ true from
      fun e => h (Nat.beq_eq.mp e))
    rw [if_neg h, bad]

theorem splitFast_eq (rs : Rows) : splitFast rs = rs.split := by
  induction rs with
  | nil => rfl
  | cons p q w rs ih =>
    change Children.mk (addRow p q w (splitFast rs).zero) (addRow p (q+w) w (splitFast rs).one)
      (addRow p (q+(w+w)) w (splitFast rs).two) = _
    simp only [ih, addRow_eq, split, Nat.two_mul]

theorem near_eq (b p : Nat) {rs : Rows} (ord : rs.Desc) :
    near p b rs = close p b 3 rs := by
  cases rs with
  | nil => rfl
  | cons x q w xs =>
    cases xs with
    | nil => simp [near, close]
    | cons y a v ys =>
      cases ys with
      | nil => simp [near, close]
      | cons z d u zs =>
        have h₁ : z ≤ x := (desc_cons.mp ord).1 z (by simp [positions])
        have h₂ : z ≤ y := (desc_cons.mp (desc_cons.mp ord).2).1 z (by simp [positions])
        change Nat.ble p (z+b) = _
        apply Bool.eq_iff_iff.mpr
        simp only [Nat.ble_eq, close, Bool.and_eq_true, decide_eq_true_eq, and_true]
        omega

theorem cut_eq (b : Nat) {rs : Rows} (ord : rs.Desc) : cut b rs = rs.trim b 3 := by
  induction rs with
  | nil => rfl
  | cons p q w xs ih =>
    have t := (desc_cons.mp ord).2
    change Bool.rec (motive:=fun _ => Rows) (cut b xs) (cons p q w xs) (near p b xs) = _
    rw [ih t, near_eq b p t, trim]
    cases close p b 3 xs <;> rfl

theorem cut_desc (b : Nat) {rs : Rows} (ord : rs.Desc) : (cut b rs).Desc := by
  rw [cut_eq b ord]
  induction rs with
  | nil => exact ord
  | cons p q w xs ih =>
    rw [trim]
    split
    · exact ord
    · exact ih (desc_cons.mp ord).2

theorem fast_eq (b : Nat) (f : Nat → Rows → Bool) (n : Nat) {rs : Rows}
    (ord : rs.Desc) (r s : Nat) : fast b f n rs r s = walk b 3 f n rs r s := by
  induction n generalizing rs r s with
  | zero => rfl
  | succ n ih =>
    change Rows.casesOn (motive:=fun _ => Bool) (cut b rs) true
      (fun p q w xs =>
        let c := splitFast (cons p q w xs)
        fast b f n c.zero r (3*s) && fast b f n c.one (r+s) (3*s) &&
          fast b f n c.two (r+(s+s)) (3*s)) = _
    rw [walk, ← cut_eq b ord]
    have sorted := cut_desc b ord
    cases eq : cut b rs with
    | nil => rfl
    | cons p q w xs =>
      rw [eq] at sorted
      simp only [splitFast_eq, split_eq, Nat.two_mul]
      rw [ih (child_desc sorted 0), ih (child_desc sorted 1), ih (child_desc sorted 2)]

end
end LocalBounds.Kernel
