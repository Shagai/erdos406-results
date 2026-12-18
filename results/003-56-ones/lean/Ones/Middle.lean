import Ones.Front

/-! The remaining finite tests. Every Boolean is a sufficient exclusion
criterion. Lists are untrusted upper covers of possible successors. -/
namespace Ones
set_option autoImplicit false
noncomputable section

def forbidden : Nat := 2824013958708217496949108842204627863351353911851577524683401930862693830361198499905873920995229996970897865434749497444597432898586995408660054460203939233617322895254115412249956003176277179693320083135095169645267428

def dirty6 (x : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight forbidden (Nat.mod x 729)) 1) 1

def dirty13 (b : Nat) : Bool :=
  dirty6 b || dirty6 (Nat.div b 729) || dirty6 (Nat.div b 531441)

def testLow (a : Nat) (out : List Nat) : Bool :=
  walk low13 1 2 (fun y b => dirty13 b || has y out) 729 a (start low13 a)

/-- Sum of base-3 blocks of width d starting at u. -/
def groups (x u d : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 fun i rest =>
    Nat.add (Nat.mod (Nat.div x (Nat.pow 3 (Nat.add u (Nat.mul i d)))) (Nat.pow 3 d)) rest

/-- The price with phase j in a word of width (k+1)*d.
The two ends have lengths d-j and j. -/
def phase (d k x j : Nat) : Nat :=
  let u := Nat.sub d j
  Nat.add (Nat.mul (Nat.mod x (Nat.pow 3 u)) (Nat.pow 3 j))
    (Nat.add (groups x u d k)
      (Nat.mod (Nat.div x (Nat.pow 3 (Nat.add u (Nat.mul k d)))) (Nat.pow 3 j)))

def high (x y : Nat) : Nat := Nat.add x (Nat.sub y x)

def total (f : Nat → Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 fun i acc => Nat.add (f i) acc

def pair6 (x y : Nat) : Nat :=
  total (fun j => high (phase 6 11 x j) (phase 6 12 y j)) 6

def triple6 (x y z : Nat) : Nat :=
  total (fun j => high (high (phase 6 11 x j) (phase 6 12 y j)) (phase 6 8 z j)) 6

def pair18 (x z : Nat) : Nat :=
  total (fun j => high (phase 18 3 x j) (phase 18 2 z j)) 18

def over (h g score : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.mul (Nat.sub 54 h) g) 1) score

def joint (h x y z : Nat) : Bool :=
  over h 364 (triple6 x y z) || over h 193710244 (pair18 x z)

def testB (a : Nat) : Bool :=
  let b := start low13 a
  let x := trim m72 (adjust m72 b) (start m72 a)
  let y := trim m78 (adjust m78 b) (start m78 a)
  over (w18 b) 364 (pair6 x y)

def testC (a : Nat) (out : List Nat) : Bool :=
  let b := start low13 a
  let h := w18 b
  let x := trim m72 (adjust m72 b) (start m72 a)
  let y := trim m78 (adjust m78 b) (start m78 a)
  let delta := adjust m54 b
  let limit := Nat.sub 55 h
  walk m54 B (p2 m54 B) (fun s r =>
    let z := trim m54 delta r
    Nat.ble limit (w54 z) || joint h x y z || has s out) 1558 a (start m54 a)

def testD (a : Nat) (out : List Nat) : Bool :=
  let u := start m72 a
  let v := start m78 a
  let w := start m54 a
  walk low19 C (p2 low19 C) (fun s b =>
    dirty6 (Nat.div b low13) ||
    (let h := w24 b
     let limit := Nat.sub 55 h
     let x := trim m72 (adjust m72 b) u
     let y := trim m78 (adjust m78 b) v
     let z := trim m54 (adjust m54 b) w
     Nat.ble limit (w72 x) || Nat.ble limit (w78 y) || Nat.ble limit (w54 z) ||
       joint h x y z || has s out)) 729 a (start low19 a)

end
end Ones
