import Wide.Bridge
import KernelWide.Labels

/-! Small, adversarial tests of the long-window accelerator. -/
namespace LocalBounds.Wide.Tests
open Labels
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section

-- All rows here have the same artificially chosen affine form. In rank
-- order a later-period hit must precede the tied earlier-period hit.
noncomputable def touching : Data := positions% "4782970,0,1;1,0,1;2,0,1;3,0,1;4,0,1"
noncomputable def separated : Data := positions% "1,0,1;4782971,0,1;2,0,1;3,0,1;4,0,1"
noncomputable def reversedTie : Data := positions% "1,0,1;4782970,0,1;2,0,1;3,0,1;4,0,1"
noncomputable def secondOnly : Data :=
  positions% "4782970,0,1;4782971,0,1;4782972,0,1;4782973,0,1;4782974,0,1"

example : proper 9565938 touching = true ∧ proper 9565938 separated = true ∧
    proper 9565938 reversedTie = false := by decide +kernel

example : (scan touching).e.testBit 0 = true ∧ (scan separated).e = 0 ∧
    (scan secondOnly).e = 0 := by decide +kernel

-- For the single candidate r = 0, the required index is zero on every
-- row. A wrong or omitted index cannot validate the intersection.
example : (scan2 1 1 0 touching).valid = true ∧
    (scan2 1 1 1 touching).valid = false ∧ (scan2 1 3 0 touching).valid = false := by
  decide +kernel

-- An empty fallback stream is accepted only for an empty residual set.
example : remaining 1 0 1 touching 0 0 1 = false ∧
    remaining 1 0 1 touching 0 0 0 = true ∧ test 0 2 touching = false := by decide +kernel

-- Replacing a mask or its inverse, changing a carry, or dropping a row.
example : validMask 1 mask1 = true ∧ validMask 4 mask1 = false ∧
    validMask 1 { mask1 with small := 0 } = false ∧
    validMask 1 { mask1 with big := 0 } = false := by decide +kernel

example : same touching (split touching).zero = true ∧
    same touching (split touching).two = false ∧
    same (.cons 1 0 1 mask1 .nil) (.cons 1 1 1 mask1 .nil) = false ∧
    same (.cons 1 0 1 mask1 .nil) (.cons 1 0 1 mask4 .nil) = false := by decide +kernel

-- The initial four digits, the starting period and the entire list matter.
example : matchesRoot 0 [(0,1)] (.cons 0 0 1 mask1 .nil) = true ∧
    matchesRoot 0 [(0,1)] .nil = false ∧ matchesRoot 2 [(0,1)] (.cons 0 0 1 mask1 .nil) = false := by
  decide +kernel

-- The two valid indices 0 and 1 deliberately collide in slot 0.
-- Repeating 0 in place of 1 must fail the exact intersection check.
def singleton : Data := .cons 0 0 1 mask1 .nil
example : (scan2 1 3 (177149+2^36) singleton).valid = true ∧
    (scan2 1 3 (177149+2^36) singleton).state.a.testBit 0 = true ∧
    (scan2 1 3 177149 singleton).valid = false := by decide +kernel

example : finish2 0 0 0 touching = false ∧ finish2 0 0 0 separated = true := by
  decide +kernel

end
end LocalBounds.Wide.Tests
