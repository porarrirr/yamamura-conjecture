# Integer cyclotomic factors of the actual truncated logarithm

The [current graph](../proof_graph.json) tracks the implication as `conductor-odd`.
[OddSquareConductor.lean](../../Yamamura/Research/OddSquareConductor.lean) uses it for both prime and composite roots.
The unresolved input is an odd valuation of the full product for each residual root.

Five Lean modules establish in the kernel:

1. `CyclotomicResultantIntegralNorm.resultant_eq_integral_norm`: for any integer polynomial A and any primitive d-th root in a cyclotomic number field over ℚ, the **signed integer resultant** Res(Φ_d,A) equals the integer norm of A evaluated at that integral root. Map the integer norm to ℚ, use the norm product over embeddings, and reindex by primitive roots using the actual Mathlib equivalence. The result is equality of integers, not merely equality of squareclasses, and does not assume A is nonzero.
2. `ClearedTruncatedLog.map_leastCommonMultiple`: the integer polynomial formed using D=lcm(1,…,n) maps exactly to D times the **unchanged** `Yamamura.truncatedLog n`.
3. `BinaryMonomialResultant.resultant_ne_zero_of_binary_monomial` plus `ClearedTruncatedLog.nonzero_actual_resultant`: for n≥2 the mod-2 reduction of the actual cleared polynomial is X^(2^floor(log₂ n)). The proof checks the degree **padding** in a resultant after reduction, so every nontrivial conductor resultant is nonzero even when the right polynomial loses degree mod 2.
4. `TruncatedLogConductorProduct.conductorProduct_eq_actual_discriminant`: for n>0 the actual product over d>1 dividing n is D^(n−1)(−1)^(n(n−1)/2)·disc(F_n)/n. The critical derivative, degree, leading coefficient, and swap sign are all from the fixed polynomial definition.
5. `TruncatedLogConductorProduct.discr_not_isSquare_of_odd_conductorProduct`: for n=s² with s odd, any odd prime exponent in the absolute actual integer product implies that the rational discriminant is not a square. This includes the rational-to-integer square step; no positivity of the individual factors is assumed in this implication.

## Verification

Run `lake build Yamamura.Research.OddSquareConductor` for the consumer and
`python3 scripts/verify.py` for the complete replay and graph audit.
The [original verification record](https://github.com/porarrirr/yamamura-conjecture/blob/4d155a701462a29a1045e38ac3936c8c791712cc/research/strategies/actual-cyclotomic-resultant-integral-norm.md)
describes the five modules as they stood in #539.
