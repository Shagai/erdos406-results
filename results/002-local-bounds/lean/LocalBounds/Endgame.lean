import LocalBounds.Tail
import LocalBounds.Tables

/-!
Kernel reduction on all 880 published starts. The short table is reused at
both spans. No execution of the large coverage search is requested here.
-/
namespace LocalBounds

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem table_sizes : shortTable.length = 260 ∧ longTable.length = 620 := by decide +kernel

theorem tail_small : shortTable.all (resolved 25000 3 6) = true := by decide +kernel

theorem tail_short : shortTable.all (resolved 125000 3 28) = true := by decide +kernel

theorem tail_long_five : longTable.all (resolved 4782969 5 0) = true := by decide +kernel

theorem tail_long_four : longTable.all (resolved 4782969 4 6) = true := by decide +kernel

/-- Exactly the two Boolean calculations remaining outside kernel reduction. -/
def ShortOK : Prop := check short shortTable = true
def LongOK : Prop := check long longTable = true

theorem small_offsets (h : ShortOK) : OffsetBound 25000 63 3 :=
  close_table (check_sound (c:=short) (table:=shortTable) (by decide) h)
    (by decide) (by decide) tail_small

theorem short_offsets (h : ShortOK) : OffsetBound 125000 85 3 :=
  close_table (check_sound (c:=short) (table:=shortTable) (by decide) h)
    (by decide) (by decide) tail_short

theorem long_offsets_five (h : LongOK) : OffsetBound 4782969 57 5 :=
  close_table (check_sound (c:=long) (table:=longTable) (by decide) h)
    (by decide) (by decide) tail_long_five

theorem long_offsets_four (h : LongOK) : OffsetBound 4782969 63 4 :=
  close_table (check_sound (c:=long) (table:=longTable) (by decide) h)
    (by decide) (by decide) tail_long_four

end LocalBounds
