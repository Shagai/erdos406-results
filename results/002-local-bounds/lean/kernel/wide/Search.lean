import LocalBounds

/-!
Simultaneously test many choices for the high digits of one affine label.
Use primitive natural-number operations for efficient reduction in the kernel.
The first pass finds the possible residues modulo 3^11. The second pass
checks proposed intersections with those residues and tests five more trits.
All unresolved cases fall back to the exact ternary search.
-/
namespace LocalBounds.Wide
set_option autoImplicit false
noncomputable section

def top (w : Nat) := Nat.sub (Nat.shiftLeft 1 w) 1
def dbl (x w : Nat) := Nat.lor x (Nat.shiftLeft x w)
def rot (x w r : Nat) := Nat.land (Nat.shiftRight x r) (top w)
def build (w inv : Nat) : Nat → Nat :=
  Nat.rec (motive:=fun _ => Nat) 1 fun j m =>
    Nat.lor m (rot (dbl m w) w (Nat.mod (Nat.mul (Nat.sub w inv) (Nat.pow 3 j)) w))
def roll (w m iw q : Nat) := rot m w (Nat.mod (Nat.mul iw q) w)

structure Masks where
  inv : Nat
  big : Nat
  small : Nat

structure State where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  g : Nat
  h : Nat
  i : Nat

def empty : State := ⟨0,0,0,0,0,0,0,0⟩

def hit (r : State) (m : Nat) (second : Bool) :=
  Bool.rec (motive:=fun _ => State)
    (State.mk (Nat.lor r.a m) (Nat.lor r.b (Nat.land m r.a))
        (Nat.lor r.c (Nat.land m r.b)) (Nat.lor r.d (Nat.land m r.c))
        (Nat.lor r.e (Nat.land m r.d)) r.g r.h r.i)
    (State.mk (Nat.lor r.a m) (Nat.lor r.b (Nat.land m r.g))
        (Nat.lor r.c (Nat.land m r.h)) (Nat.lor r.d (Nat.land m r.i)) r.e
        (Nat.lor r.g m) (Nat.lor r.h (Nat.land m r.g)) (Nat.lor r.i (Nat.land m r.h)))
    second

inductive Data where
  | nil
  | cons (p q w : Nat) (m : Masks) (t : Data)

def second (p : Nat) := Nat.ble 4782969 p

def mask (q : Nat) (m : Masks) := roll 177147 m.big m.inv q

def scan : Data → State :=
  Data.rec (motive:=fun _ => State) empty fun p q _ m _ st =>
    hit st (mask q m) (second p)

def key (r slots : Nat) := Nat.mul (Nat.mod r slots) 243

def part (r q w : Nat) (m : Masks) (slots : Nat) : Nat :=
  Nat.shiftLeft (roll 243 m.small m.inv (Nat.div (Nat.add q (Nat.mul r w)) 177147)) (key r slots)

structure Parts where
  indices : Nat
  out : Nat

def more (r q w slots : Nat) (m : Masks) (prev : Parts) : Parts :=
  ⟨Nat.lor (Nat.shiftLeft 1 r) prev.indices, Nat.lor (part r q w m slots) prev.out⟩

def decode (q w slots : Nat) (m : Masks) : Nat → Nat → Parts :=
  Nat.rec (motive:=fun _ => Nat → Parts) (fun _ => ⟨0,0⟩)
    (fun _ prev buf => more (Nat.land buf 262143) q w slots m (prev (Nat.shiftRight buf 18)))

structure Done where
  valid : Bool
  state : State
  rest : Nat

def accept (p count : Nat) (parts : Parts) (t : Done) (wanted : Nat) : Done :=
  ⟨t.valid && Nat.beq wanted parts.indices,
    hit t.state parts.out (second p), Nat.shiftRight t.rest count⟩

def read (p q w : Nat) (m : Masks) (slots wanted : Nat) (t : Done) : Done :=
  let r := Nat.land t.rest 262143
  Bool.rec (motive:=fun _ => Done)
    (let k := Nat.sub r 177147
     accept p (Nat.add 18 (Nat.mul 18 k)) (decode q w slots m k (Nat.shiftRight t.rest 18)) t wanted)
    (accept p 18 ⟨Nat.shiftLeft 1 r,part r q w m slots⟩ t wanted)
    (Nat.ble r 177146)

def next (p q w : Nat) (m : Masks) (slots bad : Nat) (t : Done) : Done :=
  let wanted := Nat.land bad (mask q m)
  Bool.rec (motive:=fun _ => Done) (read p q w m slots wanted t) t (Nat.beq wanted 0)

def scan2 (slots bad code : Nat) : Data → Done :=
  Data.rec (motive:=fun _ => Done) ⟨true,empty,code⟩ fun p q w m _ t => next p q w m slots bad t

def ready (p q w r : Nat) (m : Masks) (tail : Rows) : Rows :=
  Bool.rec (motive:=fun _ => Rows)
    (Rows.cons p (Nat.div (Nat.add q (Nat.mul w r)) 177147) w tail) tail
    (Nat.beq (Nat.land (mask q m) (Nat.shiftLeft 1 r)) 0)

def half (side : Bool) (r : Nat) (acc : Rows) : Data → Rows :=
  Data.rec (motive:=fun _ => Rows) acc fun p q w m _ t =>
    Bool.rec (motive:=fun _ => Rows) t (ready p q w r m t) (second p == side)

def finish (z r : Nat) (xs : Data) : Bool :=
  let ys := half true r (half false r .nil xs) xs
  walk 4782969 4 (leaf long longTable z) 15 ys (Nat.mul r 531441) 94143178827

def live (q w r s : Nat) (m : Masks) : Bool :=
  Bool.rec (motive:=fun _ => Bool)
    (Nat.beq (Nat.land (roll 243 m.small m.inv (Nat.div (Nat.add q (Nat.mul r w)) 177147))
      (Nat.shiftLeft 1 s)) 0)
    true (Nat.beq (Nat.land (mask q m) (Nat.shiftLeft 1 r)) 0)

def hs (side : Bool) (r s : Nat) (acc : Rows) : Data → Rows :=
  Data.rec (motive:=fun _ => Rows) acc fun p q w m _ t =>
    Bool.rec (motive:=fun _ => Rows) t
      (Bool.rec (motive:=fun _ => Rows)
       (Rows.cons p (Nat.div (Nat.add q (Nat.mul w (Nat.add r (Nat.mul s 177147)))) 43046721) w t) t
       (live q w r s m))
      (second p == side)

def finish2 (z r s : Nat) (xs : Data) : Bool :=
  let ys := hs true r s (hs false r s .nil xs) xs
  walk 4782969 4 (leaf long longTable z) 10 ys ((r+s*177147)*531441) (3^28)

def safe (piece s z r : Nat) (xs : Data) :=
  Bool.rec (motive:=fun _ => Bool)
   (Bool.rec (motive:=fun _ => Bool) (finish z r xs) (finish2 z r s xs)
     (Nat.beq piece (Nat.shiftLeft 1 s))) true (Nat.beq piece 0)

def remaining (slots z extra : Nat) (xs : Data) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive:=fun _ => Nat → Nat → Bool) (fun _ bad => Nat.beq bad 0)
    (fun _ prev buf bad =>
      let r := Nat.land buf 262143
      let s := Nat.land (Nat.shiftRight buf 18) 255
      safe (rot extra 243 (key r slots)) s z r xs &&
        prev (Nat.shiftRight buf 26) (Nat.xor bad (Nat.shiftLeft 1 r)))

def test (z code : Nat) (xs : Data) : Bool :=
  let slots := Nat.land code 65535
  let bad := (scan xs).e
  let t := scan2 slots bad (Nat.shiftRight code 16) xs
  Nat.beq bad 0 || (t.valid && (Nat.beq t.state.e 0 ||
    remaining slots z t.state.e xs (Nat.land t.rest 65535) (Nat.shiftRight t.rest 16) bad))

structure Kids where
  zero : Data
  one : Data
  two : Data

def includeRow (p q w : Nat) (m : Masks) (t : Data) : Data :=
  Bool.rec (motive:=fun _ => Data) (Data.cons p (Nat.div q 3) w m t) t (Nat.beq (Nat.mod q 3) 2)

def split : Data → Kids :=
  Data.rec (motive:=fun _ => Kids) ⟨.nil,.nil,.nil⟩ fun p q w m _ t =>
    ⟨includeRow p q w m t.zero, includeRow p (Nat.add q w) w m t.one,
      includeRow p (Nat.add q (Nat.add w w)) w m t.two⟩

def batch : Nat → Nat → Nat → Data → List Nat → Bool :=
  Nat.rec (motive:=fun _ => Nat → Nat → Data → List Nat → Bool)
    (fun z _ xs cs => test z (cs.headD 0) xs)
    (fun n action z stride xs cs =>
      let kids := split xs
      let step := Nat.mul 3 stride
      let span := Nat.pow 3 n
      action z step kids.zero cs && action (Nat.add z stride) step kids.one (cs.drop span) &&
        action (Nat.add z (Nat.add stride stride)) step kids.two (cs.drop (Nat.add span span)))

end
end LocalBounds.Wide
