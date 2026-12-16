import Manuscript
import Lean

/-!
Checks of the arithmetic in the saved transcripts, separate from the proof
of the bounds. A reported number need not be the true number of live labels
for the comparisons here to succeed. See also Manuscript.equal_histories.
-/
namespace LocalBounds.Manuscript.Reports
set_option autoImplicit false

structure Pair where
  j : Nat
  z : Nat
  exponentCounts : List Nat
  unitCounts : List Nat
  exponentLeaves : Nat
  unitLeaves : Nat

structure Level where
  depth : Nat
  visited : Nat
  live : Nat
  discarded : Nat
  weight : Nat

def possible (visited : Nat) : List Nat → Bool
  | [] => true
  | a::as => Nat.ble a visited && possible (3*a) as

def agree (k : Nat) (h : Pair) : Bool :=
  let d := 18-k
  Nat.ble (h.j+1) (3^d) &&
  Nat.beq (mpow (3^(k+1+d)) 4 (3^k*h.j)) (1+3^(k+1)*h.z) &&
  Nat.beq h.exponentCounts.length 39 && h.exponentCounts == h.unitCounts &&
  possible 1 h.unitCounts &&
  Nat.beq (h.unitCounts.getLast?.getD 0) h.unitLeaves &&
  Nat.beq h.unitLeaves h.exponentLeaves

theorem agree_sound {k : Nat} {h : Pair} (ok : agree k h = true) :
    h.j < 3^(18-k) ∧ label k (18-k) h.j = h.z ∧
    h.exponentCounts.length = 39 ∧ h.exponentCounts = h.unitCounts ∧
    possible 1 h.unitCounts = true ∧ (h.unitCounts.getLast?.getD 0) = h.unitLeaves ∧
    h.unitLeaves = h.exponentLeaves := by
  simp only [agree,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,beq_iff_eq,mpow_eq,label_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨lt,eq⟩,size⟩,same⟩,poss⟩,e⟩,u⟩ := ok
  exact ⟨lt,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) (Nat.add_left_cancel eq),size,same,poss,e,u⟩

def tally (xs : List Pair) : List Nat :=
  xs.foldl (fun acc row => List.zipWith Nat.add acc row.exponentCounts) (List.replicate 39 0)

def recurrence (d v : Nat) : List Level → Bool
  | [] => Nat.beq d 58
  | row :: rows =>
    Nat.beq row.depth d && Nat.beq row.visited v &&
    Nat.beq (row.live + row.discarded) v &&
    Nat.beq row.weight (row.discarded * 3^(57-d)) &&
    recurrence (d+1) (3*row.live) rows

def sample (rows : List Level) : List Nat :=
  (rows.filter fun r => [19,30,37,45,50,56,57].contains r.depth).map Level.live

def check (k : Nat) (xs : List Pair) (rows : List Level) (paper : List Nat) : Bool :=
  let n := 3^(18-k)
  (xs.map Pair.j == List.range n) &&
  xs.all (agree k) &&
  (tally xs == rows.map Level.live) &&
  recurrence 19 n rows &&
  Nat.beq ((rows.map Level.weight).sum + (rows.map Level.live).getLast?.getD 0) (3^(56-k)) &&
  (sample rows == paper)

structure Consistent (k : Nat) (xs : List Pair) (rows : List Level) (paper : List Nat) : Prop where
  roots : xs.map Pair.j = List.range (3^(18-k))
  pairs : ∀ h ∈ xs, h.j < 3^(18-k) ∧ label k (18-k) h.j = h.z ∧
    h.exponentCounts.length = 39 ∧ h.exponentCounts = h.unitCounts ∧
    possible 1 h.unitCounts = true ∧ (h.unitCounts.getLast?.getD 0) = h.unitLeaves ∧
    h.unitLeaves = h.exponentLeaves
  totals : tally xs = rows.map Level.live
  counts : recurrence 19 (3^(18-k)) rows = true
  total : (rows.map Level.weight).sum + (rows.map Level.live).getLast?.getD 0 = 3^(56-k)
  table : sample rows = paper

theorem check_sound {k : Nat} {xs : List Pair} {rows : List Level} {paper : List Nat}
    (ok : check k xs rows paper = true) : Consistent k xs rows paper := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,Nat.beq_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨roots,same⟩,totals⟩,counts⟩,weight⟩,table⟩ := ok
  exact ⟨roots,fun a ha => agree_sound (same a ha),totals,counts,weight,table⟩

theorem Consistent.units {k : Nat} {xs : List Pair} {rows : List Level} {paper : List Nat}
    (h : Consistent k xs rows paper) (z : Nat) :
    z ∈ xs.map Pair.z ↔ z < 3^(18-k) := by
  constructor
  · intro hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    rw [← (h.pairs a ha).2.1]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  · intro hz
    obtain ⟨j,hj,eq,_⟩ := label_bijection k _ z hz
    have mem : j ∈ xs.map Pair.j := h.roots.symm ▸ List.mem_range.mpr hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨a,ha,(h.pairs a ha).2.1.symm.trans eq⟩

end LocalBounds.Manuscript.Reports

/-!
The two notations parse literal numerical rows only. The paired records
retain both identifiers and all counts from both files. They are checked
by the kernel against the exact permutation, the totals and the table.
-/
open Lean Elab Term

namespace LocalBounds.Manuscript.Reports

private def literal (s : Syntax) : TermElabM String := do
  let .lit (.strVal text) ← elabTerm s (some (Lean.mkConst ``String))
    | throwError "expected literal file text"
  return text

private def naturals (xs : List String) : TermElabM (List Nat) :=
  xs.mapM fun s => do
    let some n := s.toNat? | throwError "expected decimal integer"
    return n

private def rootRows (s : Syntax) : TermElabM (Array (Nat × List Nat × Nat)) := do
  let mut rows : Array (Nat × List Nat × Nat) := #[]
  for line in (← literal s).splitOn "\n" do
    match line.splitOn " " with
    | "root" :: fields =>
      let id :: counts ← naturals fields | throwError "empty row"
      if id != rows.size then throwError "nonconsecutive root"
      rows := rows.push (id,counts,0)
    | ["leaf",r,_] =>
      let some (id,counts,n) := rows.back? | throwError "missing root"
      if r.toNat? != some id then throwError "incorrect leaf owner"
      rows := rows.pop.push (id,counts,n+1)
    | "parameters" :: _ | "exponents" :: _ | ["end"] | [""] => pure ()
    | _ => throwError "unexpected search record"
  return rows

private def vector (type : Name) (values : List Expr) : Expr :=
  let ty := Lean.mkConst type
  values.foldr (fun a t => mkApp3 (Lean.mkConst ``List.cons [.zero]) ty a t)
    (mkApp (Lean.mkConst ``List.nil [.zero]) ty)

elab "paired% " k:num ", " u:term ", " e:term : term => do
  let units ← rootRows u
  let exps ← rootRows e
  let k := k.getNat
  if units.size != exps.size || exps.size != 3^(18-k) then throwError "bad root count"
  let mut pairs := []
  for (j,b,nb) in exps do
    let z := mpow (3^19) 4 (3^k*j) / 3^(k+1)
    let some (id,a,na) := units[z]? | throwError "missing root"
    let nums := fun (ns : List Nat) => vector ``Nat (ns.map mkRawNatLit)
    pairs := (mkApp6 (Lean.mkConst ``Pair.mk) (mkRawNatLit j) (mkRawNatLit id)
      (nums b) (nums a) (mkRawNatLit nb) (mkRawNatLit na)) :: pairs
  return vector ``Pair pairs.reverse

elab "levels% " name:str ", " s:term : term => do
  let mut rows := []
  for line in (← literal s).splitOn "\n" do
    let search :: fields := line.splitOn "\t" | continue
    if search != name.getString then continue
    let [d,v,a,r,w] ← naturals fields | throwError "expected five numbers"
    rows := (mkApp5 (Lean.mkConst ``Level.mk) (mkRawNatLit d) (mkRawNatLit v)
      (mkRawNatLit a) (mkRawNatLit r) (mkRawNatLit w)) :: rows
  return vector ``Level rows.reverse

end LocalBounds.Manuscript.Reports
