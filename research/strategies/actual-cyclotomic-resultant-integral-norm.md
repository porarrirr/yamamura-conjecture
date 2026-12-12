# Integer cyclotomic factors of the actual truncated logarithm

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7577175971)), #24, #532, #535, #536 and #537. Formalization only; no Target, Result, proof graph, route, lockfile, workflows or verifier changes.

Five Lean modules establish in the kernel:

1. `CyclotomicResultantIntegralNorm.resultant_eq_integral_norm`: for any integer polynomial A and any primitive d-th root in a cyclotomic number field over ℚ, the **signed integer resultant** Res(Φ_d,A) equals the integer norm of A evaluated at that integral root. Map the integer norm to ℚ, use the norm product over embeddings, and reindex by primitive roots using the actual Mathlib equivalence. The result is equality of integers, not merely equality of squareclasses, and does not assume A is nonzero.
2. `ClearedTruncatedLog.map_leastCommonMultiple`: the integer polynomial formed using D=lcm(1,…,n) maps exactly to D times the **unchanged** `Yamamura.truncatedLog n`.
3. `BinaryMonomialResultant.resultant_ne_zero_of_binary_monomial` plus `ClearedTruncatedLog.nonzero_actual_resultant`: for n≥2 the mod-2 reduction of the actual cleared polynomial is X^(2^floor(log₂ n)). The proof checks the degree **padding** in a resultant after reduction, so every nontrivial conductor resultant is nonzero even when the right polynomial loses degree mod 2.
4. `TruncatedLogConductorProduct.conductorProduct_eq_actual_discriminant`: for n>0 the actual product over d>1 dividing n is D^(n−1)(−1)^(n(n−1)/2)·disc(F_n)/n. The critical derivative, degree, leading coefficient, and swap sign are all from the fixed polynomial definition.
5. `TruncatedLogConductorProduct.discr_not_isSquare_of_odd_conductorProduct`: for n=s² with s odd, any odd prime exponent in the absolute actual integer product implies that the rational discriminant is not a square. This includes the rational-to-integer square step; no positivity of the individual factors is assumed in this implication.

These close the concrete norm, nonvanishing and signed-resultant bridges left in prose by #536. They do not prove that a projected residue is nonsquare at some probe for every prescribed odd square degree, or close any final theorem. The main proof graph intentionally remains unchanged.

## Verification

Lean v4.36.0, Mathlib pinned `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Targeted `lake exe cache get` covered the imports. Eight Python harness tests and the full project `scripts/verify.py` passed: **7,374 Lake jobs**, fresh kernel replay of all five research modules and the fixed Target, and the project axiom/import audit. The reported target status remains open. The final-endpoint-only flag `--require-result` is not claimed or run.

```sh
lake exe cache get Mathlib.NumberTheory.NumberField.Norm \
    Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots \
    Mathlib.NumberTheory.NumberField.Cyclotomic.Basic \
    Mathlib.RingTheory.Polynomial.Resultant.Basic
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

## Lean verification status

All five modules compile under Lean 4.36 and are kernel-checked: `CyclotomicResultantIntegralNorm` (resultant equals signed integral norm at primitive roots), `ClearedTruncatedLog` (LCM-cleared harmonic polynomial maps exactly to `D·F_n`), `BinaryMonomialResultant` (binary monomial reduction forces nontrivial conductor resultants nonzero), `ActualBinaryResultant` (nonvanishing actual resultants), and `TruncatedLogConductorProduct` (the conductor product is `D^(n−1)(−1)^(n(n−1)/2)·disc(F_n)/n`, and at odd square degrees an odd prime exponent in its absolute integer product implies the rational discriminant is not a square). Registered as graph nodes `cyclotomic-resultant-integral-norm-input`, `cleared-truncated-log-input`, `binary-monomial-resultant-input`, `actual-binary-resultant-input`, `truncated-log-conductor-product-input`. Existence of a successful probe for every strict-Q3 odd square remains unformalized.
