import Wide.Bridge

/-!
A specialization for the long computation. Inline the rotation and the
cases with one or two indices. The general path still handles any number
of indices. The proof below establishes equality with Wide.batch on
every input, even malformed certificates.
-/
namespace LocalBounds.Wide.Quick
set_option autoImplicit false
noncomputable section

def hit (r : State) (m : Nat) (second : Bool) :=
  State.rec (motive:=fun _ => State) (fun a b c d e g h i =>
    Bool.rec (motive:=fun _ => State)
      (State.mk (Nat.lor a m) (Nat.lor b (Nat.land m a))
          (Nat.lor c (Nat.land m b)) (Nat.lor d (Nat.land m c))
          (Nat.lor e (Nat.land m d)) g h i)
      (State.mk (Nat.lor a m) (Nat.lor b (Nat.land m g))
          (Nat.lor c (Nat.land m h)) (Nat.lor d (Nat.land m i)) e
          (Nat.lor g m) (Nat.lor h (Nat.land m g)) (Nat.lor i (Nat.land m h)))
      second) r

def scan : Data → State :=
  Data.rec (motive:=fun _ => State) empty fun p q _ m _ st =>
    hit st (roll 177147 m.big m.inv q) (second p)

def part (r q w : Nat) (m : Masks) (slots : Nat) : Nat :=
  Nat.shiftLeft
    (Nat.land (Nat.shiftRight m.small
      (Nat.mod (Nat.mul m.inv (Nat.div (Nat.add q (Nat.mul r w)) 177147)) 243)) (top 243))
    (Nat.mul (Nat.mod r slots) 243)

def decode (q w slots : Nat) (m : Masks) : Nat → Nat → Parts :=
  Nat.rec (motive:=fun _ => Nat → Parts) (fun _ => ⟨0,0⟩)
    (fun _ prev buf =>
      let r := Nat.land buf 262143
      let a := prev (Nat.shiftRight buf 18)
      ⟨Nat.lor (Nat.shiftLeft 1 r) a.indices, Nat.lor (part r q w m slots) a.out⟩)

def accept (p count : Nat) (parts : Parts) (t : Done) (wanted : Nat) : Done :=
  ⟨t.valid && Nat.beq wanted parts.indices,
    hit t.state parts.out (second p), Nat.shiftRight t.rest count⟩

def read (p q w : Nat) (m : Masks) (slots wanted : Nat) (t : Done) : Done :=
  let r := Nat.land t.rest 262143
  Bool.rec (motive:=fun _ => Done)
    (Bool.rec (motive:=fun _ => Done)
     (let k := Nat.sub r 177147
      accept p (Nat.add 18 (Nat.mul 18 k)) (decode q w slots m k (Nat.shiftRight t.rest 18)) t wanted)
     (let a := Nat.land (Nat.shiftRight t.rest 18) 262143
      let b := Nat.land (Nat.shiftRight t.rest 36) 262143
      ⟨t.valid && Nat.beq wanted (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b)),
       hit t.state (Nat.lor (part a q w m slots) (part b q w m slots)) (second p),
       Nat.shiftRight t.rest 54⟩)
     (Nat.beq r 177149))
    ⟨t.valid && Nat.beq wanted (Nat.shiftLeft 1 r),
     hit t.state (part r q w m slots) (second p), Nat.shiftRight t.rest 18⟩
    (Nat.ble r 177146)

def scan2 (slots bad code : Nat) : Data → Done :=
  Data.rec (motive:=fun _ => Done) ⟨true,empty,code⟩ fun p q w m _ t =>
    let wanted := Nat.land bad (roll 177147 m.big m.inv q)
    Bool.rec (motive:=fun _ => Done) (read p q w m slots wanted t) t (Nat.beq wanted 0)

def test (z code : Nat) (xs : Data) : Bool :=
  let slots := Nat.land code 65535
  let bad := (scan xs).e
  let t := scan2 slots bad (Nat.shiftRight code 16) xs
  Nat.beq bad 0 || (t.valid && (Nat.beq t.state.e 0 ||
    remaining slots z t.state.e xs (Nat.land t.rest 65535) (Nat.shiftRight t.rest 16) bad))

def batch : Nat → Nat → Nat → Data → List Nat → Bool :=
  Nat.rec (motive:=fun _ => Nat → Nat → Data → List Nat → Bool)
    (fun z _ xs cs => test z (cs.headD 0) xs)
    (fun n action z stride xs cs =>
      let kids := split xs
      let step := Nat.mul 3 stride
      let span := Nat.pow 3 n
      action z step kids.zero cs && action (Nat.add z stride) step kids.one (cs.drop span) &&
        action (Nat.add z (Nat.add stride stride)) step kids.two (cs.drop (Nat.add span span)))

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem hit_eq (r : State) (m : Nat) (s : Bool) : hit r m s = Wide.hit r m s := by
  cases r
  rfl

theorem scan_eq (xs : Data) : scan xs = Wide.scan xs := by
  induction xs with
  | nil => rfl
  | cons p q w m xs ih =>
    change hit (scan xs) (mask q m) (second p) = Wide.hit (Wide.scan xs) (mask q m) (second p)
    rw [hit_eq,ih]

theorem accept_eq (p n : Nat) (bits : Parts) (t : Done) (goal : Nat) :
    accept p n bits t goal = Wide.accept p n bits t goal := by
  unfold accept Wide.accept
  rw [hit_eq]

theorem two_eq (q w slots : Nat) (m : Masks) (x : Nat) :
    let a := Nat.land (Nat.shiftRight x 18) 262143
    let b := Nat.land (Nat.shiftRight x 36) 262143
    Wide.decode q w slots m 2 (Nat.shiftRight x 18) =
      ⟨Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b), Nat.lor (part a q w m slots) (part b q w m slots)⟩ := by
  dsimp only
  have hz : ∀ v, Nat.lor v 0 = v := Nat.or_zero
  have hx : Nat.shiftRight (Nat.shiftRight x 18) 18 = Nat.shiftRight x 36 := (Nat.shiftRight_add x 18 18).symm
  let a := Nat.land (Nat.shiftRight x 18) 262143
  let b := Nat.land (Nat.shiftRight (Nat.shiftRight x 18) 18) 262143
  change Parts.mk (Nat.lor (Nat.shiftLeft 1 a) (Nat.lor (Nat.shiftLeft 1 b) 0))
    (Nat.lor (part a q w m slots) (Nat.lor (part b q w m slots) 0)) = _
  rw [hz,hz]
  unfold b
  rw [hx]

theorem decode_eq (q w slots : Nat) (m : Masks) (n x : Nat) :
    decode q w slots m n x = Wide.decode q w slots m n x := rfl

theorem read_eq (p q w : Nat) (m : Masks) (slots goal : Nat) (t : Done) :
    read p q w m slots goal t = Wide.read p q w m slots goal t := by
  unfold read Wide.read
  dsimp only
  cases h : Nat.ble (Nat.land t.rest 262143) 177146 with
  | true =>
    dsimp only
    rw [hit_eq]
    rfl
  | false =>
    dsimp only
    cases h' : Nat.beq (Nat.land t.rest 262143) 177149 with
    | false =>
      dsimp only
      rw [accept_eq,decode_eq]
    | true =>
      rw [Nat.beq_eq] at h'
      rw [h',show Nat.sub 177149 177147 = 2 by decide,two_eq]
      dsimp only
      rw [hit_eq]
      rfl

theorem scan2_eq (slots bad code : Nat) (xs : Data) :
    scan2 slots bad code xs = Wide.scan2 slots bad code xs := by
  induction xs with
  | nil => rfl
  | cons p q w m xs ih =>
    let t := scan2 slots bad code xs
    let x := Nat.land bad (mask q m)
    change Bool.rec (motive:=fun _ => Done) (read p q w m slots x t) t (Nat.beq x 0) =
      Wide.next p q w m slots bad (Wide.scan2 slots bad code xs)
    rw [read_eq,←ih]
    rfl

theorem test_eq (z code : Nat) (xs : Data) : test z code xs = Wide.test z code xs := by
  unfold test Wide.test
  simp only [scan_eq,scan2_eq]

theorem batch_eq (n z stride : Nat) (xs : Data) (cs : List Nat) :
    batch n z stride xs cs = Wide.batch n z stride xs cs := by
  induction n generalizing z stride xs cs with
  | zero => exact test_eq z (cs.headD 0) xs
  | succ n ih =>
    change (batch n z (3*stride) (split xs).zero cs &&
      batch n (z+stride) (3*stride) (split xs).one (cs.drop (3^n)) &&
      batch n (z+(stride+stride)) (3*stride) (split xs).two (cs.drop (3^n+3^n))) = _
    rw [ih,ih,ih]
    rfl

theorem batch_sound {n z stride : Nat} {xs : Data} {codes : List Nat}
    (h : batch n z stride xs codes = true) : Handles n z stride xs :=
  Wide.batch_sound ((batch_eq n z stride xs codes).symm.trans h)

end
end LocalBounds.Wide.Quick
