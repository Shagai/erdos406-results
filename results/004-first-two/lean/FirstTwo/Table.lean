import FirstTwo.Rows

/-!
# Finite witnesses for three powers of three

Computed by modular powering. Each line gives one row of
witness offsets. The last offset is at most the corresponding gap, so the
certificate covers the entire remaining tail. All rows and the inequalities
for the two shifts are checked by reduction.
-/

namespace FirstTwo

theorem across0 : Across 0 0 := by
  refine across_next [0, 1] (by decide) ?_
  refine across_next [2, 1] (by decide) ?_
  refine across_next [2, 1] (by decide) ?_
  refine across_next [2, 1] (by decide) ?_
  refine across_next [2, 1] (by decide) ?_
  exact across_end 2 [2, 1] (by decide)

theorem across1 : Across 1 1 := by
  refine across_next [0, 1] (by decide) ?_
  refine across_next [5, 1] (by decide) ?_
  refine across_next [4, 1] (by decide) ?_
  refine across_next [4, 1] (by decide) ?_
  exact across_end 4 [4, 1] (by decide)

theorem across2 : Across 2 2 := by
  refine across_next [8, 1] (by decide) ?_
  refine across_next [3, 1] (by decide) ?_
  refine across_next [1, 11, 2] (by decide) ?_
  exact across_end 3 [3, 1] (by decide)

theorem across3 : Across 3 3 := by
  refine across_next [6, 1] (by decide) ?_
  refine across_next [5, 1] (by decide) ?_
  refine across_next [1, 2, 8, 10, 10, 9, 9, 11, 11, 9] (by decide) ?_
  refine across_next [1, 2, 5, 7, 4] (by decide) ?_
  refine across_next [1, 2, 4, 3] (by decide) ?_
  refine across_next [1, 3, 3, 4, 8, 5] (by decide) ?_
  refine across_next [3, 4, 2] (by decide) ?_
  intro n l hl _
  have h : digit (Q 3) 10 = 2 := by decide
  exact ⟨10, by omega, (T_low (by omega) hl).trans h⟩

theorem diagonal0 : Diagonal 4 4 := by
  refine diagonal_next [6, 1] (by decide) ?_
  exact diagonal_end 6 [6, 1] (by decide)

theorem diagonal1 : Diagonal 4 5 := by
  exact diagonal_end 4 [4, 1] (by decide)

theorem diagonal2 : Diagonal 4 6 := by
  refine diagonal_next [1, 2, 5, 3] (by decide) ?_
  exact diagonal_end 4 [1, 2, 4, 3] (by decide)

theorem diagonal3 : Diagonal 4 7 := by
  refine diagonal_next [1, 5, 5, 3] (by decide) ?_
  refine diagonal_next [1, 3, 3, 4, 13, 5] (by decide) ?_
  refine diagonal_next [1, 3, 3, 5, 5, 11, 6] (by decide) ?_
  refine diagonal_next [1, 3, 3, 7, 6, 6, 15, 7] (by decide) ?_
  refine diagonal_next [1, 3, 3, 9, 8, 7, 7, 13, 8] (by decide) ?_
  refine diagonal_next [1, 3, 3, 11, 18, 9, 8, 8, 12, 9] (by decide) ?_
  refine diagonal_next [1, 3, 3, 8, 14, 10, 11, 9, 9, 12, 14, 13, 12] (by decide) ?_
  refine diagonal_next [1, 3, 3, 8, 9, 20, 10, 10, 13, 11, 10] (by decide) ?_
  refine diagonal_next [1, 3, 3, 8, 9, 12, 12, 11, 10, 10, 14, 11] (by decide) ?_
  refine diagonal_next [1, 3, 3, 8, 9, 11, 14, 12, 10, 10, 11, 17, 14, 14, 16, 16, 17, 18, 20, 19] (by decide) ?_
  refine diagonal_next [1, 3, 3, 8, 9, 11, 13, 13, 10, 10, 11, 14, 12] (by decide) ?_
  refine diagonal_next [1, 3, 3, 8, 9, 11, 15, 16, 10, 10, 11, 13, 12] (by decide) ?_
  refine diagonal_next [1, 3, 3, 8, 9, 11, 17, 14, 10, 10, 11, 13, 12] (by decide) ?_
  refine diagonal_next [1, 3, 3, 8, 9, 11, 16, 14, 10, 10, 11, 13, 12] (by decide) ?_
  refine diagonal_next [1, 3, 3, 8, 9, 11, 23, 14, 10, 10, 11, 13, 12] (by decide) ?_
  refine diagonal_next [1, 3, 3, 8, 9, 11, 18, 14, 10, 10, 11, 13, 12] (by decide) ?_
  refine diagonal_next [1, 3, 3, 8, 9, 11, 25, 14, 10, 10, 11, 13, 12] (by decide) ?_
  exact diagonal_end 19 [1, 3, 3, 8, 9, 11, 19, 14, 10, 10, 11, 13, 12] (by decide)

theorem diagonal4 : Diagonal 4 8 := by
  refine diagonal_next [6, 5, 5, 8, 9, 5] (by decide) ?_
  refine diagonal_next [3, 10, 2] (by decide) ?_
  refine diagonal_next [4, 3, 2] (by decide) ?_
  refine diagonal_next [9, 3, 2] (by decide) ?_
  refine diagonal_next [6, 3, 2] (by decide) ?_
  refine diagonal_next [8, 3, 2] (by decide) ?_
  exact diagonal_end 7 [7, 3, 2] (by decide)

end FirstTwo
