import KernelWide.S6_0

/-! Real 27-word batch from the long run and an all-zero replacement. -/
namespace LocalBounds.Wide.Tests
open Proof
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

example : batch 3 6 1594323 (split (split (split v6_6).zero).zero).zero hints6 = true := by
  decide +kernel
example : batch 3 6 1594323 (split (split (split v6_6).zero).zero).zero
    (List.replicate 27 0) = false := by decide +kernel

end LocalBounds.Wide.Tests
