module

public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

public section

namespace Yamamura.Research.PrimePowerTorsionDichotomy

/-- A degree at least q binomial is too large in a harmonic band at q²
    whenever the local prime is greater than q. -/
theorem cannotFitBinomial {q b P : Nat} (hp : q < P) (hb : q ≤ b) (hq : 0 < q) :
    ¬ b * P ≤ q * q := by
  have H : q * (q+1) ≤ b * P := Nat.mul_le_mul hb hp
  nlinarith

/-- The four odd prime-power torsion candidates in the norm-one table do
    not land in their required bands at degree q². -/
theorem candidateAlignment :
    3^2 < 11 ∧ 5^2 / 19 = 1 ∧ 5^2 < 19^2 ∧ 3^2 < 17 ∧
    43^8 ≤ 3500201^2 ∧ 3500201^2 < 2*43^8 := by decide

/-- The higher-prime-power anchor is genuinely in strict Q3 and Band 5. -/
theorem higherAnchorRange :
    6 * 2^85 ≤ 4 * 3^54 ∧ 4 * 3^54 < 7 * 2^85 ∧
    5 * 11^24 ≤ 3^54 ∧ 3^54 < 6 * 11^24 ∧ 3^54 / 11^23 = 64 := by decide

/-- The Phi_3 norm x²−xy+y² gives the unshifted angular sign. -/
theorem anchorNorm :
    (4^2 + 6^2 - 4*6) % 11 = 6 ∧ 6^5 % 11 = 10 := by decide

end Yamamura.Research.PrimePowerTorsionDichotomy
