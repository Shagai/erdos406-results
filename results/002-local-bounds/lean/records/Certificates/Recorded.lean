import Certificates.Transcripts

/-!
Transcribe the 39 levels from the files themselves. The seven sample
depths and their totals are the table printed in Section 4.
-/
namespace LocalBounds.Manuscript.Reports
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

noncomputable def longPairs : List Pair :=
  paired% 14,
    (include_str "../../../certificates/units/long.txt"),
    (include_str "../../../certificates/exponents/long.txt")
noncomputable def longRows : List Level :=
  levels% "long", (include_str "../../../certificates/coverage.tsv")

theorem long_consistent : Consistent 14 longPairs longRows
    [81,14348907,6206966439,35980032,383431,1565,620] :=
  check_sound (by decide +kernel)

noncomputable def shortPairs : List Pair :=
  paired% 11,
    (include_str "../../../certificates/units/short.txt"),
    (include_str "../../../certificates/exponents/short.txt")
noncomputable def shortRows : List Level :=
  levels% "short", (include_str "../../../certificates/coverage.tsv")

theorem short_consistent : Consistent 11 shortPairs shortRows
    [2187,27607501,2113172,41817,4189,376,260] :=
  check_sound (by decide +kernel)

end LocalBounds.Manuscript.Reports
