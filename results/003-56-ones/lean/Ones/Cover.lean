import Ones.Bounds
import Ones.Traversal

/-! The proof rules used by the generated tree. No implication uses the
generator's claim that it enumerated every surviving class. It must
supply a proof of coverage and prove every listed child separately. -/
namespace Ones
set_option autoImplicit false
noncomputable section

def Excluded (S a : Nat) : Prop := ∀ n, Counter n → n%S = a → False
def Ready (S : Nat) (xs : List Nat) : Prop := ∀ a, a ∈ xs → Excluded S a

theorem empty (S : Nat) : Ready S [] := by
  intro _ h
  contradiction

theorem enter {S x : Nat} {xs : List Nat} (hx : Excluded S x) (rest : Ready S xs) :
    Ready S (x::xs) := by
  intro a ha
  rcases List.mem_cons.mp ha with ha|ha
  · exact ha.symm ▸ hx
  · exact rest a ha

theorem fromE {a : Nat} (test : test108 a = true) : Excluded D a := by
  intro n c ha
  unfold test108 at test
  rw [longer_period.read c.atLeast (by decide) (by decide) (by decide) ha] at test
  have e := walk_pass per108 (by decide) (by decide) test c.atLeast ha
  have b := c.long
  rw [b.r108, w108_eq, b.single (by decide)] at e
  contradiction

theorem fromD {a : Nat} {xs : List Nat} (test : testD a xs = true)
    (ready : Ready D xs) : Excluded C a := by
  intro n c ha
  unfold testD at test
  rw [per72.read c.atLeast (by decide) (by decide) (by decide) ha,
    per78.read c.atLeast (by decide) (by decide) (by decide) ha,
    per54.read c.atLeast (by decide) (by decide) (by decide) ha] at test
  have e := walk_pass longer_period (by decide) (by decide) test c.atLeast ha
  have b := c.long
  dsimp only at e
  have hdirty : dirty6 (Nat.div (2^n%low19) low13) = false := dirty19_false c.low
  rw [hdirty, b.r72, b.r78, b.r54, w72_eq, w78_eq, w54_eq,
    b.single (k := 72) (by decide), b.single (k := 78) (by decide),
    b.single (k := 54) (by decide), b.together] at e
  exact ready _ (has_mem e) n c rfl

theorem fromC {a : Nat} {xs : List Nat} (test : testC a xs = true)
    (ready : Ready C xs) : Excluded B a := by
  intro n c ha
  unfold testC at test
  rw [low_period.read c.atLeast (by decide) (by decide) (by decide) ha,
    per72.read c.atLeast (by decide) (by decide) (by decide) ha,
    per78.read c.atLeast (by decide) (by decide) (by decide) ha] at test
  have e := walk_pass per54 (by decide) (by decide) test c.atLeast ha
  have b := c.short
  dsimp only at e
  rw [b.r72,b.r78,b.r54,w54_eq,b.single (by decide),b.together] at e
  exact ready _ (has_mem e) n c rfl

theorem fromB {a : Nat} (test : testB a = true) : Excluded B a := by
  intro n c ha
  unfold testB at test
  rw [low_period.read c.atLeast (by decide) (by decide) (by decide) ha,
    per72.read c.atLeast (by decide) (by decide) (by decide) ha,
    per78.read c.atLeast (by decide) (by decide) (by decide) ha] at test
  have b := c.short
  dsimp only at test
  rw [b.r72,b.r78,b.pair] at test
  contradiction

theorem fromA {a : Nat} {xs : List Nat} (test : test78 a xs = true)
    (ready : Ready B xs) : Excluded A a := by
  intro n c ha
  unfold test78 at test
  rw [low_period.read c.atLeast (by decide) (by decide) (by decide) ha] at test
  have e := blocks_pass per78 (by decide) (by decide) (by decide) test c.atLeast ha
  have b := c.short
  rw [b.r78,w78_eq,b.single (by decide)] at e
  exact ready _ (has_mem e) n c rfl

theorem fromP {a : Nat} {xs : List Nat} (test : test72 a xs = true)
    (ready : Ready A xs) : Excluded H a := by
  intro n c ha
  unfold test72 at test
  rw [low_period.read c.atLeast (by decide) (by decide) (by decide) ha] at test
  have e := blocks_pass per72 (by decide) (by decide) (by decide) test c.atLeast ha
  have b := c.short
  rw [b.r72,w72_eq,b.single (by decide)] at e
  exact ready _ (has_mem e) n c rfl

/-- Intervals partition the first period, including odd exponents. -/
def Interval (a b : Nat) := ∀ n, Counter n → a ≤ n%H → n%H < b → False

theorem fromLow {a : Nat} {xs : List Nat} (ha : a ≤ F)
    (test : testLow a xs = true) (ready : Ready H xs) : Interval a (a+729) := by
  intro n c lo hi
  change walk low13 1 (p2 low13 1) (fun y b => dirty13 b || has y xs)
    729 a (start low13 a) = true at test
  have e := visit (by decide) ha test (n%H-a) (by omega)
  rw [Nat.mul_one, Nat.add_sub_of_le lo, low_period.shift c.atLeast,
    dirty13_false c.low] at e
  exact ready _ (has_mem e) n c rfl

theorem join {a b c : Nat} (l : Interval a b) (r : Interval b c) : Interval a c := by
  intro n h lo hi
  by_cases g : n%H < b
  · exact l n h lo g
  · exact r n h (by omega) hi

theorem no_counter (all : Interval 0 H) (n : Nat) (c : Counter n) : False :=
  all n c (Nat.zero_le _) (Nat.mod_lt n low_period.pos)

end
end Ones
