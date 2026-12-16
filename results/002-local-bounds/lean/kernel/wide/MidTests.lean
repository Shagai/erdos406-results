import Wide.MidRoot
import KernelWide.Labels
import KernelShort.Pass0

/-! The first two masks may overestimate. The leaf check must use the
actual inclusive span and retain the first position. -/
namespace LocalBounds.Wide.Mid.Tests
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section

def atEdge : Data := positions% "0,0,1;1,0,1;2,0,1;125000,0,1"
def beyond : Data := positions% "0,0,1;1,0,1;2,0,1;125001,0,1"

example : (scan atEdge).d.testBit 0 = true ∧ (scan beyond).d.testBit 0 = true ∧
    (scan atEdge).e = 0 := by decide +kernel

-- Artificial carries keep all four positions alive along the all-zero path.
-- Only the first list fits, and its fabricated cluster has no table entry.
example : finish2 0 0 0 atEdge = false ∧ finish2 0 0 0 beyond = true := by decide +kernel

example : matchesRoot 0 [(0,1)] (.cons 0 0 1 Labels.mask1 .nil) = true ∧
    matchesRoot 0 [(0,1)] .nil = false ∧
    matchesRoot 2 [(0,1)] (.cons 0 0 1 Labels.mask1 .nil) = false := by decide +kernel

-- Real 27-word batch from the first root, followed by a corrupt replacement.
open Proof
example : batch 3 0 59049 (split (split (split v6_0).zero).zero).zero hints0 = true := by
  decide +kernel
example : batch 3 0 59049 (split (split (split v6_0).zero).zero).zero
    (List.replicate 27 0) = false := by decide +kernel

end
end LocalBounds.Wide.Mid.Tests
