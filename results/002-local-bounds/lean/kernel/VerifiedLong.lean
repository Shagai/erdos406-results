import KernelLong.Complete
import LocalBounds.Certificates.Report

/-!
The input generation and filters have closed proofs. This file stops at
the roots of the remaining depth-38 search. The premise is explicit.
-/
namespace LocalBounds
open Kernel.Long

theorem long_checked_iff : Remaining pages ↔ LongOK := checked

theorem long_coverage_of_remaining (h : Remaining pages) : Covered long longTable :=
  check_sound (by decide) (long_checked_iff.mp h)

end LocalBounds
