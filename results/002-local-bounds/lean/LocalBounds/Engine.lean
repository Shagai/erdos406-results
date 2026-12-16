import Std

/-!
Pure checker for the two depth-57 coverage obligations. Every arithmetic value is a
natural number. The compiled program uses these same definitions. In particular,
no external search library or unchecked rewrite of the recursion is installed.
-/
namespace LocalBounds

/-- Check the bottom `width` ternary digits, including leading zeroes. -/
def good : Nat → Nat → Bool
  | 0, _ => true
  | width + 1, x => x % 3 != 2 && good width (x / 3)

/-- Binary modular powering. The ordinary witnesses have up to 48 decimal digits. -/
def mpow (m a n : Nat) : Nat :=
  if n = 0 then 1 % m
  else
    let r := mpow m (a * a % m) (n / 2)
    if n % 2 = 0 then r else a * r % m
termination_by n
decreasing_by omega

structure Entry where
  x : Nat
  offsets : List Nat
  deriving Repr, DecidableEq

/-- Period exponent, inclusive half-span, and largest count not requiring a row. -/
structure Case where
  k : Nat
  span : Nat
  cap : Nat
  deriving Repr

def short : Case := ⟨11, 125000, 3⟩
def long : Case := ⟨14, 4782969, 4⟩
def Case.period (c : Case) := 3 ^ c.k
def Case.roots (c : Case) := 3 ^ (18 - c.k)

/-- A row represents a position p whose remaining word is q + w r for
the same unspecialized natural r at all positions. Largest p comes first. -/
inductive Rows where
  | nil
  | cons (p q w : Nat) (tail : Rows)
  deriving Repr

namespace Rows

def positions : Rows → List Nat
  | nil => []
  | cons p _ _ tail => p :: tail.positions

/-- Do the next n positions lie within b of the current first position? -/
def close (p b : Nat) : Nat → Rows → Bool
  | 0, _ => true
  | _ + 1, nil => false
  | n + 1, cons t _ _ tail => decide (p ≤ t + b) && close p b n tail

def trim (b cap : Nat) : Rows → Rows
  | nil => nil
  | cons p q w tail =>
    if close p b cap tail then cons p q w tail else trim b cap tail

structure Children where
  zero : Rows
  one : Rows
  two : Rows

@[inline] def emit (p q w : Nat) (acc : Rows) : Rows :=
  if q % 3 = 2 then acc else cons p (q / 3) w acc

/-- Fuse all three filters. Rows admitted to two branches may have different carries. -/
def split : Rows → Children
  | nil => ⟨nil, nil, nil⟩
  | cons p q w tail =>
    let t := split tail
    ⟨emit p q w t.zero, emit p (q+w) w t.one, emit p (q+2*w) w t.two⟩

end Rows

/-- A root is one fixed low part of the shared multiplier label.
Accumulate anchors in decreasing position order, keeping the full residue. -/
def anchorsAux (k : Nat) : Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, _, acc => acc
  | n+1, p, a, acc =>
    let next := if good (k+1) a then (p,a) :: acc else acc
    anchorsAux k n (p+1) (4*a % 3^57) next

def anchors (c : Case) :=
  anchorsAux c.k (c.period + c.span) 0 1 []

def install (k root : Nat) (item : Nat × Nat) (acc : Rows) : Rows :=
  let q := item.2 / 3^(k+1) + root * item.2
  if good (18-k) q then
    .cons item.1 ((q / 3^(18-k)) % 3^38) (item.2 % 3^38) acc
  else acc

def seed (k root : Nat) (as : List (Nat × Nat)) : Rows :=
  as.foldr (install k root) .nil

/-- The window includes both endpoints. Test every possible first hit in the
first period, including a group straddling the boundary between periods. -/
def peers (p b : Nat) (xs : List Nat) : List Nat :=
  xs.filter fun t => decide (p ≤ t ∧ t ≤ p + b)

def coveredAt (c : Case) (table : List Entry) (u : Nat) (xs : List Nat) (p : Nat) : Bool :=
  if p < c.period then
    let ys := peers p c.span xs
    if ys.length ≤ c.cap then true
    else
      let x := (u * mpow (3^57) 4 p) % 3^57
      table.any fun e => e.x == x && ys.all fun t => e.offsets.contains (t - p)
  else true

def leaf (c : Case) (table : List Entry) (root r : Nat) (rows : Rows) : Bool :=
  let u := 1 + 3^(c.k+1) * (root + c.roots*r)
  let xs := rows.positions
  xs.all (coveredAt c table u xs)

/-- At positive depth branch on the next digit. The low part r and scale s
are kept separately so that deciding which digit to try never depends on r. -/
def walk (b cap : Nat) (finish : Nat → Rows → Bool) :
    Nat → Rows → Nat → Nat → Bool
  | 0, rows, r, _ => finish r rows
  | n+1, rows, r, s =>
    match rows.trim b cap with
    | .nil => true
    | .cons p q w tail =>
      let children := (Rows.cons p q w tail).split
      let next := 3*s
      walk b cap finish n children.zero r next &&
      walk b cap finish n children.one (r+s) next &&
      walk b cap finish n children.two (r+2*s) next

def rootOK (c : Case) (table : List Entry) (as : List (Nat × Nat)) (i : Nat) : Bool :=
  walk c.span c.cap (leaf c table i) 38 (seed c.k i as) 0 1

def check (c : Case) (table : List Entry) : Bool :=
  (List.range c.roots).all (rootOK c table (anchors c))

end LocalBounds
