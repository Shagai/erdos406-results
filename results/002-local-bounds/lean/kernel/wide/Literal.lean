import Lean
import Wide.Search

/-! Literal notation only. The data constructor, the order, the masks and the
arithmetic in a certificate are all checked by separate Lean proofs. -/
open Lean
namespace LocalBounds.Wide

elab "bits% " a:num ", " h:num : term => do
  let h := h.getNat
  let width := 3^h
  let top := (1 <<< width) - 1
  let inv := a.getNat
  let mut lit : Nat := 1
  for j in [:h] do
    let r := (3^j * inv) % width
    lit := ((lit <<< r) ||| (lit >>> (width - r))) &&& top ||| lit
  return mkRawNatLit (lit ||| (lit <<< width))

/-- The inputs are in increasing rank. Consing them reverses the order. -/
elab "positions% " rows:str : term => do
  let mut t := mkConst ``Data.nil
  for row in rows.getString.splitOn ";" do
    if row.isEmpty then continue
    let [p,q,w] := row.splitOn "," | throwError "expected a triple"
    let some p := p.toNat? | throwError "expected position"
    let some q := q.toNat? | throwError "expected carry"
    let some w := w.toNat? | throwError "expected slope"
    let m := mkConst (Name.str `LocalBounds.Wide.Labels s!"mask{w%177147}")
    t := mkApp5 (mkConst ``Data.cons) (mkRawNatLit p) (mkRawNatLit q) (mkRawNatLit w) m t
  return t

/-- Parse a vector of hexadecimal natural literals without list syntax macros. -/
elab "certificates% " s:str : term => do
  let ty := mkConst ``Nat
  let mut t := mkApp (mkConst ``List.nil [.zero]) ty
  for word in (s.getString.splitOn " ").reverse do
    let mut n : Nat := 0
    for ch in word.toList do
      let k := ch.toNat
      if !((48 ≤ k && k ≤ 57) || (97 ≤ k && k ≤ 102)) then throwError "bad hex digit"
      n := n * 16 + (if k ≤ 57 then k-48 else k-87)
    t := mkApp3 (mkConst ``List.cons [.zero]) ty (mkRawNatLit n) t
  return t

end LocalBounds.Wide
