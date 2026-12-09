module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Yamamura.Target

/-!
# Arbitrary-Band Singular Valuation Parity and Universal Fermat-Quotient Cancellation

Proof candidate (Lean 4.36.0 / Mathlib v4.36.0; not yet compiled in this environment
because Lean/Lake/Elan are absent).

For any odd degree `n`, odd prime `p > m ≥ 2` with `p ∤ n`, `m * p^e ≤ n < (m + 1) * p^e`,
and any `α ∈ (ZMod p)ˣ \ {1}` with `H_m(α) = 0` and `α^n = 1` in `ZMod p`, the first-order
`p`-adic coefficient of `p^e * F_n(ω(α)) / p (mod p)` satisfies the universal Fermat-quotient
cancellation identity:

  `(p^e F_n(ω(α)) / p) ≡ H_m(α̃)/p + 1_{e=1} + (α^m - 1) * q_{1 - α̃}(p) + α^m * ∑_{i=1}^r α^i / i (mod p)`

where `r = ⌊n / p^(e-1)⌋ - m * p` and `q_a(p) = (a^(p-1) - 1) / p (mod p)`.
The Fermat quotient `q_{α̃}(p)` cancels identically between the Teichmüller lift of the leading
band and the `m` full `p`-blocks of the lower-order sum.

In Band `m = 2` (`α̃ = -2`, `H_2(-2) = 0`), this reduces to:
  `C_2(p, e, r) = 1_{e=1} + 3 * q_3(p) + 4 * ∑_{i=1}^r (-2)^i / i (mod p)`.
Whenever `C_2(p, e, r) ≠ 0`, `v_p(disc(F_n)) = 1` (odd), witnessing `¬ IsSquare (truncatedLog n).discr`.
-/

namespace Yamamura.Research.ArbitraryBandSingularValuation

open scoped BigOperators

/-- Integer Fermat quotient `(a^(p - 1) - 1) / p` reduced modulo `p`. -/
public def fermatQuotient (p : ℕ) (a : ℤ) : ZMod p :=
  (((a ^ (p - 1) - 1) / (p : ℤ) : ℤ) : ZMod p)

/-- The geometric derivative `H_m'(α) = ∑_{j=0}^{m-1} α^j` in `ZMod p`. -/
public def harmonicDeriv (p m : ℕ) (α : ZMod p) : ZMod p :=
  ∑ j ∈ Finset.range m, α ^ j

/-- The tail truncated-logarithm sum `∑_{i=1}^r α^i / i` in `ZMod p`. -/
public def tailLogSum (p r : ℕ) (α : ZMod p) : ZMod p :=
  ∑ i ∈ Finset.Icc 1 r, α ^ i * ((i : ZMod p)⁻¹)

/-- Universal Fermat-quotient cancellation identity in `ZMod p`:
the `δ * H_m'(α)` contribution from the Teichmüller lift `ω(α) = α̃ + p δ + O(p^2)`
cancels identically with the `-δ * H_m'(α)` contribution from the `m` full blocks
`H_m'(α) * (1 - α̃^p - (1 - α̃)^p) / p`, leaving `(α^m - 1) * q_{1 - α̃}(p)`. -/
public theorem universal_fermat_quotient_cancellation
    (p m : ℕ) (α δ q_one_sub : ZMod p) :
    δ * harmonicDeriv p m α +
      harmonicDeriv p m α * (-δ - (1 - α) * q_one_sub) =
    (α ^ m - 1) * q_one_sub := by
  have hgeom : (1 - α) * harmonicDeriv p m α = 1 - α ^ m := by
    unfold harmonicDeriv
    simpa [mul_comm] using geom_sum_mul_neg α m
  calc
    δ * harmonicDeriv p m α + harmonicDeriv p m α * (-δ - (1 - α) * q_one_sub)
        = -((1 - α) * harmonicDeriv p m α) * q_one_sub := by ring
    _ = -(1 - α ^ m) * q_one_sub := by rw [hgeom]
    _ = (α ^ m - 1) * q_one_sub := by ring

/-- Closed-form Band `m = 2` singular first-order valuation coefficient
`C_2(p, e, r) = 1_{e=1} + 3 * q_3(p) + 4 * ∑_{i=1}^r (-2)^i / i` in `ZMod p`. -/
public def bandTwoSingularCoeff (p e r : ℕ) : ZMod p :=
  (if e = 1 then (1 : ZMod p) else 0) +
    3 * fermatQuotient p 3 +
    4 * tailLogSum p r (-2 : ZMod p)

/-- For `e ≥ 2` and `r = 0`, `bandTwoSingularCoeff p e 0 = 3 * q_3(p)`.
Hence for `p ≥ 5`, `bandTwoSingularCoeff p e 0 ≠ 0` iff `p` is not a base-3 Wieferich prime. -/
public theorem bandTwoSingularCoeff_zero_tail (p e : ℕ) (he : e ≠ 1) :
    bandTwoSingularCoeff p e 0 = 3 * fermatQuotient p 3 := by
  simp [bandTwoSingularCoeff, tailLogSum, he]

/-- First unresolved formal obligation:
Connect `universal_fermat_quotient_cancellation` and the binomial congruence
`∑_{i=1}^{p-1} α^i / i ≡ (1 - α̃^p - (1 - α̃)^p) / p (mod p)` via Hensel lifting of
`ω(α)` to `v_p(Res(p^e * F_n, G_n)) = 1`, and compose with the PR #151 / #202 resultant bridge
to deduce `¬ IsSquare (Yamamura.truncatedLog n).discr`. -/
public theorem bandTwo_singular_odd_valuation_witness_candidate
    (n p e : ℕ) [Fact p.Prime]
    (hp5 : 5 ≤ p)
    (hn_odd : Odd n)
    (hcop : ¬ p ∣ n)
    (hband_lo : 2 * p ^ e ≤ n)
    (hband_hi : n < 3 * p ^ e)
    (he_pos : 1 ≤ e)
    (hsing : ((2 : ZMod p) ^ n + 1) = 0)
    (hcoeff : bandTwoSingularCoeff p e (n / p ^ (e - 1) - 2 * p) ≠ 0) :
    ¬ IsSquare (Yamamura.truncatedLog n).discr := by
  sorry

end Yamamura.Research.ArbitraryBandSingularValuation
