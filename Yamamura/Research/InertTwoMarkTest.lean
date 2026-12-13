import Mathlib.Data.ZMod.Basic

namespace Yamamura.Research.InertTwoMarkTest

/-- For two-adic places of residue degree one and one ramified place,
the exponents of the absolute norm are the sum and the last label. -/
theorem all_probe_parities (v₀ v₁ w : ZMod 2) :
    (v₀ + v₁) + w + (v₀ + (v₁ + w)) = 0 := by decide +revert

set_option maxRecDepth 12000 in
/-- A single inert place can replay both dyadic probe signs and the
ramified probe sign, even though the rational unit is a square. -/
theorem actual_residue_symbols :
    (2 : ZMod 1669)^834 = -1 ∧ (167 : ZMod 1669)^834 = -1 ∧
    (-167 : ZMod 1669)^834 = -1 ∧ (-1 : ZMod 1669)^834 = 1 ∧
    ((903 : ZMod 1669)^2-4)^834 = -1 ∧
    (1287 : ZMod 1669)^834 = 1 ∧ (1575 : ZMod 1669)^834 = -1 ∧
    (12 : ZMod 19)^9 = -1 := by decide

/-- Norm of a divided digit in the given irreducible quadratic:
for roots r,s with r+s=-903 and rs=1 the norm is
a²-903ab+b². The arithmetic is kept separate from the digit theorem. -/
theorem divided_norms :
    ((944 : ZMod 1669)^2-903*944*735+735^2) = 1101 ∧
    ((223 : ZMod 1669)^2-903*223*1611+1611^2) = 1094 ∧
    (1101 * 360 * (167 : ZMod 1669)^112190) = 1287 ∧
    (1094 * 1315 * (167 : ZMod 1669)^173294) = 1575 := by decide

end Yamamura.Research.InertTwoMarkTest
