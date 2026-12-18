/-!
First-stage arithmetic for the 56-ones proof. No data in this module need to
be trusted. The lookup table and all specializations have proofs in Arithmetic.
-/
namespace Ones
set_option autoImplicit false
noncomputable section

def table : Nat := 50600597282867993637489502190114368897310797259621445704730325676998458076506145742082802331660902608772087166893476976270353233630090700588791169171562378881474704709552115583791534907378084721777732932078552497495608580592834167456408038911721794193996390466429164741838722565344412320918950517676069993546788498759442143309055715971874584579893098315480516030881506868249555675009306817592018171816282714403387372989634522540585161767461334448457176168417738009108287767343035670351625193732916148212475033988848020668809442837502615178689865820245264712693780219320221512687373762649339705501682311358219415698540311612796398068735854298818412017604304253798780446012236681780749079210229918627192888720600297932075502929394100375445492007343569423551138191551853129533452389982288024492297200162019812049811772153013950016288844434871351805294059643598572437649229457003024

def digit6 (x : Nat) := Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod x 729) 4)) 15

def mass (x : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 fun j prev =>
    Nat.add (digit6 (Nat.div x (Nat.pow 729 j))) prev

/-- Specializations with literal divisors keep repeated kernel calls small. -/
def w18 (x : Nat) : Nat :=
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 531441) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 729) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 1) 729) 4)) 15) (
  0)))

def w24 (x : Nat) : Nat :=
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 387420489) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 531441) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 729) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 1) 729) 4)) 15) (
  0))))

def w54 (x : Nat) : Nat :=
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 79766443076872509863361) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 109418989131512359209) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 150094635296999121) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 205891132094649) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 282429536481) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 387420489) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 531441) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 729) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 1) 729) 4)) 15) (
  0)))))))))

def w72 (x : Nat) : Nat :=
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 30903154382632612361920641803529) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 42391158275216203514294433201) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 58149737003040059690390169) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 79766443076872509863361) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 109418989131512359209) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 150094635296999121) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 205891132094649) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 282429536481) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 387420489) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 531441) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 729) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 1) 729) 4)) 15) (
  0))))))))))))

def w78 (x : Nat) : Nat :=
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 22528399544939174411840147874772641) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 30903154382632612361920641803529) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 42391158275216203514294433201) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 58149737003040059690390169) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 79766443076872509863361) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 109418989131512359209) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 150094635296999121) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 205891132094649) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 282429536481) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 387420489) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 531441) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 729) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 1) 729) 4)) 15) (
  0)))))))))))))

def w108 (x : Nat) : Nat :=
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 4638397686588101979328150167890591454318967698009) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 6362685441135942358474828762538534230890216321) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 8727963568087712425891397479476727340041449) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 11972515182562019788602740026717047105681) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 16423203268260658146231467800709255289) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 22528399544939174411840147874772641) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 30903154382632612361920641803529) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 42391158275216203514294433201) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 58149737003040059690390169) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 79766443076872509863361) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 109418989131512359209) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 150094635296999121) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 205891132094649) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 282429536481) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 387420489) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 531441) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 729) 729) 4)) 15) (
  Nat.add (Nat.land (Nat.shiftRight table (Nat.mul (Nat.mod (Nat.div x 1) 729) 4)) 15) (
  0))))))))))))))))))


def low13 : Nat := 1594323
def low19 : Nat := 1162261467
def m72 : Nat := 22528399544939174411840147874772640
def m78 : Nat := 16423203268260658146231467800709255288
def m54 : Nat := 58149737003040059690390168
def m108 : Nat := 3381391913522726342930221472392241170198527451848560
def H : Nat := 1062882
def A : Nat := 70607251260
def B : Nat := 1596218129234820
def C : Nat := 2486907845347849560
def D : Nat := 1812955819258582329240
def F : Nat := 1372407555178746823234680

/-- Repeated squaring. The finite domain used below fits in 86 bits. -/
def binary (m : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.mod 1 m)
    fun _ prev n =>
      let x := prev (Nat.div n 2)
      Nat.mod (Nat.mul (Nat.mul x x) (Nat.add 1 (Nat.mod n 2))) m

def p2 (m n : Nat) := binary m 86 n
def start (m a : Nat) := p2 m (Nat.add a F)
def adjust (m b : Nat) := Nat.sub (Nat.sub m 1) b
def trim (m delta r : Nat) := Nat.add (Nat.mod (Nat.add r delta) m) 1

/-- Test every lift. The index and the modular power advance together. -/
def walk (m d v : Nat) (test : Nat → Nat → Bool) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) fun _ rest a r =>
    test a r && rest (Nat.add a d) (Nat.mod (Nat.mul r v) m)

/-- Split the progression into equal consecutive pieces. -/
def blocks (m d t s : Nat) (test : Nat → Nat → Bool) (a : Nat) :=
  let step := Nat.mul d s
  walk m step (p2 m step) (walk m d (p2 m d) test s) t a (start m a)

def has (a : Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => Bool) false fun b _ rest => Nat.beq a b || rest

def test72 (a : Nat) (out : List Nat) : Bool :=
  let b := start low13 a
  let delta := adjust m72 b
  let limit := Nat.sub 55 (w18 b)
  blocks m72 H 130 511 (fun y x =>
    Nat.ble limit (w72 (trim m72 delta x)) || has y out) a

def test78 (a : Nat) (out : List Nat) : Bool :=
  let b := start low13 a
  let delta := adjust m78 b
  let limit := Nat.sub 55 (w18 b)
  blocks m78 A 47 481 (fun y x =>
    Nat.ble limit (w78 (trim m78 delta x)) || has y out) a

def test108 (a : Nat) : Bool :=
  let b := start low19 a
  let delta := adjust m108 b
  let limit := Nat.sub 55 (w24 b)
  walk m108 D (p2 m108 D) (fun _ x =>
    Nat.ble limit (w108 (trim m108 delta x))) 757 a (start m108 a)

end
end Ones
