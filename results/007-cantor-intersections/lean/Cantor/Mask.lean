import Cantor.Residual

/-! The local integer certificate. A mask is (due now, due after k, due
after 2k). A row is (P is nonzero, Q is nonzero, regular). The Boolean
conditions deliberately include combinations which do not arise. -/
namespace TritCantor.Delay

abbrev Bits := Bool × Bool × Bool

def W (j : Bits) : ℕ :=
  if j.2.2 then
    if j.2.1 then (if j.1 then 1000000 else 1660993)
    else (if j.1 then 1775919 else 2436911)
  else
    if j.2.1 then (if j.1 then 1512876 else 2686745)
    else (if j.1 then 2288795 else 3462664)

def U (j : Bits) : ℕ :=
  if j.2.2 then
    if j.2.1 then (if j.1 then 10000000 else 15255630)
    else (if j.1 then 15830012 else 21106683)
  else
    if j.2.1 then (if j.1 then 14270412 else 22590080)
    else (if j.1 then 20364467 else 29060933)

def move (j a : Bits) : Bits := (j.2.1 || a.1,j.2.2,a.2.1)

abbrev oneRow (j a : Bits) : Prop :=
  (a.2.2 = true ∨ a.2.1 = true ∨ a.1 = true ∧ j.2.1 = false) ∧
  (a.2.2 = true → (j.1 = false ∨ a.2.1 = false) ∧ (j.2.1 = true ∨ a.1 = a.2.1))

abbrev twoRows (j a b : Bits) : Prop :=
  oneRow j a ∧ oneRow j b ∧ j.1 = false ∧
  (a.1 = true ∨ b.1 = true) ∧ (a.2.1 = true ∨ b.2.1 = true) ∧
  (a.2.1 ≠ b.2.1 → (j.2.1 = true ∨ a.1 = a.2.1 ∧ b.1 = b.2.1) →
    a.2.2 = true ∧ b.2.2 = true)

def fee (j a : Bits) := W (move j a) * (if a.2.2 then 10 else 11)
def stepCost (j a : Bits) (d c : Bool) :=
  U (move j a) * (if d then 3 else 4) * (if c then 4 else 3)

abbrev freeRow (j a : Bits) := j.1 = false ∧ a.2.2 = true

theorem scales : ∀ j : Bits, 1000000 ≤ W j ∧ W j ≤ 4000000 ∧
    10000000 ≤ U j ∧ U j ≤ 40000000 := by decide

set_option maxHeartbeats 3000000 in
theorem single_check : ∀ j a : Bits, oneRow j a →
    fee j a * 100000 ≤ W j * 151288 * 10 ∧
    ∀ c : Bool, (c = true → freeRow j a) →
      stepCost j a false c * (53*100000) ≤ U j * (50*151288*12) := by decide

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 5000000 in
theorem pair_check : ∀ j a b : Bits, twoRows j a b →
    (fee j a + fee j b) * 100000 ≤ W j * 151288 * 10 ∧
    (a.2.2 = b.2.2 →
    ((a.2.2 = true →
      (stepCost j a true a.2.1 + stepCost j b true b.2.1) *
        (53*100000) ≤ U j * (50*151288*12) ∧
      ∀ d e : Bool, (d = true ∨ e = true) →
      (stepCost j a d false + stepCost j b e false) *
        (53*100000) ≤ U j * (50*151288*12)
    ) ∧ (a.2.2 = false →
      (stepCost j a false false + stepCost j b false false) *
        (53*100000) ≤ U j * (50*151288*12)))) := by decide

end TritCantor.Delay
