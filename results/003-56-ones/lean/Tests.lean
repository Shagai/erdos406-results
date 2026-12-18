import Ones.Cover

/-! Boundary and negative controls. These are successful proofs that
specific invalid inputs fail the Boolean acceptance tests. -/
namespace Ones.Tests
open Ones
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false

theorem zero_residue : trim m54 (adjust m54 1) 1 = m54 ∧ w54 m54 = 108 := by
  decide +kernel

theorem small_solution : cleanBool (2^8) 19 = true ∧
    (word (2^8) 9).count 1 = 4 := by decide +kernel

theorem transient : p2 m72 (8+A) = p2 m72 8 ∧
    p2 m72 (A+1) ≠ p2 m72 1 ∧ p2 m72 (8+A+1) ≠ p2 m72 8 := by decide +kernel

theorem prefix_splice : testLow 0 [0,2,8,186,332] = true ∧
    testLow 0 [2,8,186,332] = false ∧ testLow 0 [0,2,8,186,333] = false := by
  decide +kernel

theorem child_omission :
    testD 12937508416633842
      [527237400722160740562,872917591225511829402,1141503638523079581882,
       1467288566263647874242,1477236197645039272482,1735874613561215626722,
       1745822244942607024962] = false := by decide +kernel

theorem terminal : test108 258651353424592988082 = true := by decide +kernel

theorem toy_prices :
    rep 4 3660 = 60 ∧ rep 6 3660 = 20 ∧ s3 3660 8 = 6 ∧
    phase 2 1 60 0 = 12 ∧ phase 2 1 60 1 = 4 ∧
    phase 2 2 20 0 = 4 ∧ phase 2 2 20 1 = 12 := by decide +kernel

theorem lift19 : p2 low19 C = 1 + 668 * 3^13 := by decide +kernel

/-- A spot check at a terminal input. This does not assert minimality. -/
theorem terminal_example :
    let a := 152028316788367329473058
    let x := trim m72 (adjust m72 1) (start m72 a)
    let y := trim m78 (adjust m78 1) (start m78 a)
    let z := trim m54 (adjust m54 1) (start m54 a)
    let r := trim m108 (adjust m108 1) (start m108 a)
    a < F ∧ start low13 a = 1 ∧ start low19 a = 1 ∧
      w72 x = 49 ∧ w78 y = 49 ∧ w54 z = 41 ∧ w108 r = 61 ∧
      triple6 x y z = 53 * 364 ∧ pair18 x z = 53 * 193710244 := by
  decide +kernel

end Ones.Tests
