module

public import Yamamura.Target

/-!
# Band `m = 2` resultant congruence candidate (Lean 4)

Verification status: **not run** (Lean 4 / Elan unavailable in this environment).
First unresolved goal: prove the `ZMod p` polynomial reduction of `p^e * truncatedLog n`
for `2 * p^e ≤ n < 3 * p^e`, and evaluate the resultant with `G_n(X) = ∑ j < n, X^j`.
Next command in a Lean environment:
  `lake exe cache get && lake env lean Yamamura/Research/OddSquareBandM2.lean`
-/

namespace Yamamura.Research.OddSquareBandM2

open Polynomial

/-- The derivative polynomial `G_n(X) = 1 + X + ⋯ + X^{n-1}` over `ZMod p`. -/
def geomPoly (p n : ℕ) : Polynomial (ZMod p) :=
  ∑ j ∈ Finset.range n, X ^ j

/--
Candidate statement for Lemma 1 (`research/strategies/odd-square-density-one.md`):
For an odd prime `p ≥ 5` with `p ∤ n`, `n % 4 = 1`, and `2 * p^e ≤ n < 3 * p^e`,
the mod-`p` reduction of `Res(G_n, p^e * F_n)` equals `(2^n + 1) / (3 * 2^(n - 1))` in `ZMod p`.
-/
theorem band_m2_resultant_mod_p_candidate
    (p n e : ℕ) [Fact p.Prime]
    (hp5 : 5 ≤ p) (hn4 : n % 4 = 1) (hndiv : ¬ p ∣ n)
    (hlo : 2 * p ^ e ≤ n) (hhi : n < 3 * p ^ e) :
    (geomPoly p n).resultant (X ^ (p ^ e) + C ((2 : ZMod p)⁻¹) * X ^ (2 * p ^ e)) =
      ((2 : ZMod p) ^ n + 1) * ((3 : ZMod p) * (2 : ZMod p) ^ (n - 1))⁻¹ := by
  sorry

end Yamamura.Research.OddSquareBandM2
