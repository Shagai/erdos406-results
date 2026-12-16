import Manuscript

/-!
Small kernel tests directed at likely failure modes of a finite search. These
examples supplement, and are independent of, the quantified correctness proofs.
-/
open LocalBounds

namespace LocalBounds.Tests
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

-- Width 0, leading zeroes, the first forbidden trit and half-open endpoints.
example : good 0 2 = true ∧ good 5 1 = true ∧ good 2 19 = true ∧ good 3 19 = false := by
  decide +kernel

example : hits 1 0 8 12 = [0,2] ∧ hits 1 0 9 12 = [0,2,8] ∧ hits 1 1 8 12 = [2,8] := by
  decide +kernel

-- 6 = 3 * 2. Removing one trailing zero reverses the ordinary parity.
example : (Adic.ofNat 6).passing 1 0 5 1 = [1,3] := by decide +kernel

-- A four-member cluster ending at the inclusive span endpoint. Positions are
-- in decreasing order, and the first position in time is the last of a period.
def config : Case := ⟨2, 5, 3⟩
def fixture : List Nat := [14,13,11,10,8,7]
example : peers 8 5 fixture = [13,11,10,8] := by decide +kernel
example : coveredAt config [⟨65536, [0,2,3,5]⟩] 1 fixture 8 = true := by decide +kernel
example : coveredAt config [] 1 fixture 8 = false := by decide +kernel
example : coveredAt config [⟨65536, [0,2,3,4]⟩] 1 fixture 8 = false := by decide +kernel
example : coveredAt config [⟨65537, [0,2,3,5]⟩] 1 fixture 8 = false := by decide +kernel

def sparse : Rows := .cons 30 0 1 (.cons 13 1 1 (.cons 11 2 1
    (.cons 10 0 1 (.cons 8 0 1 .nil))))
example : (sparse.trim 5 3).positions = [13,11,10,8] := by decide +kernel
example : (sparse.trim 4 3).positions = [] := by decide +kernel
example : sparse.split.zero.positions = [30,13,10,8] ∧
    sparse.split.one.positions = [30,11,10,8] ∧
    sparse.split.two.positions = [13,11] := by decide +kernel

-- All three carry classes obstruct every shared lift. Removing just one
-- obstruction creates a surviving choice. An empty search depth proves nothing.
example : dies 1 [(0,1),(1,1),(2,1)] = true ∧ dies 1 [(0,1),(1,1)] = false ∧
    dies 0 [(0,1),(1,1),(2,1)] = false := by decide +kernel

-- A genuine terminal cluster from the paper. A missing anchor or a shorter
-- span changes the reason for acceptance. All three common lifts are tested.
def terminal : Entry := ⟨44551397030268859832285993881 % 3^57, [0,16323,16324,16327]⟩
example : resolved 25000 3 6 terminal = true ∧ resolved 25000 3 5 terminal = false ∧
    resolved 16326 3 5 terminal = true := by decide +kernel

-- Changing the initial power or deleting a genuine boundary row cannot validate.
example : anchorsAux 11 5 0 1 [] = [(4,256),(1,4),(0,1)] ∧
    anchorsAux 11 5 0 1 [] ≠ [(4,256),(1,4),(0,4)] := by decide +kernel
example : Certificates.advance 61 Certificates.small61 ≠ Certificates.small62.drop 1 := by
  decide +kernel

open Manuscript

-- Method B with M=9 and digits a=7, b=7, c=2, λ=4, μ=3.
-- Omitting either carry changes the top digit.
def demo (carry quotient : Nat) :=
  (2+carry+4*(quotient+7*4+7*3)+tri 4*1*4+2*1)%9
example : 232*280^22/9^2%9 = 3 ∧ demo 1 3 = 3 ∧ demo 0 3 = 2 ∧ demo 1 0 = 0 := by
  decide +kernel

-- The first coordinate from the short transcript. Changing any of the
-- four fields fails, even when shifting the exponent by a full period.
def first : Coordinate :=
  ⟨3323113962419500035670, 78444, 2309363719095636324394, 541448615384103142621⟩
example : coordinate 11 45 first = true ∧
    coordinate 11 45 {first with x := first.x+1} = false ∧
    coordinate 11 45 {first with p := first.p+1} = false ∧
    coordinate 11 45 {first with z := first.z+1} = false ∧
    coordinate 11 45 {first with j := first.j+1} = false ∧
    coordinate 11 45 {first with j := first.j+3^45} = false ∧
    noRepeats [first.j, 0, first.j] = false := by decide +kernel

end LocalBounds.Tests
