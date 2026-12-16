import Wide.Bridge

/-!
The short span needs four positions. The fourth register is a safe
overestimate at both mask stages. Enforce the exact diameter at the
final tree search, including the 125000 endpoint.
-/
namespace LocalBounds.Wide.Mid
set_option autoImplicit false
noncomputable section

def finish (z r : Nat) (xs : Data) : Bool :=
  let ys := half true r (half false r .nil xs) xs
  walk 125000 3 (leaf short shortTable z) 21 ys (Nat.mul r 729) 129140163

def finish2 (z r s : Nat) (xs : Data) : Bool :=
  let ys := hs true r s (hs false r s .nil xs) xs
  walk 125000 3 (leaf short shortTable z) 16 ys ((r+s*177147)*729) (3^22)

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
  let bad := (scan xs).d
  let t := scan2 slots bad (Nat.shiftRight code 16) xs
  Nat.beq bad 0 || (t.valid && (Nat.beq t.state.d 0 ||
    remaining slots z t.state.d xs (Nat.land t.rest 65535) (Nat.shiftRight t.rest 16) bad))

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
end LocalBounds.Wide.Mid
