# Growing-precision factorwise local tests do not give universal witnesses

See [strategy and proof](../strategies/growing-precision-actual-norm-escape.md).

This is an obstruction for the **actual** normalized cyclotomic norms, not an abstract CRT integer model. For fixed prime factorization pattern and fixed leading-band bound, every sufficiently large third dyadic quarter contains a degree with all norm factors locally square at every prime up to H = floor(c k^(1/3)), and with the stronger simultaneous congruences R_d = C_p^mu(d) (mod p^(H^2)). At larger primes H < p <= H^3, the specified bounded leading bands also give R_d = 1 (mod p). For prime-square degrees the upper norm is 1 modulo a modulus at least n^eta.

Consequently a test based only on finding a local nonsquare at these primes (or only on failure of the upper norm to be 1 modulo that simultaneous modulus) cannot succeed universally. This does not exclude using exact residue information in conjunction with global estimates, nor does it assert that either actual norm is a rational square. In particular no counterexample to the Yamamura conjecture has been constructed.

Compared to #332 (fixed precision) and #334 (growing pool at first precision), the precision and pool both grow here; all divisor conductors share the Mobius-exponent congruence pattern. This is not a proof of the required global column-sum inequality.

Remaining obligations: rule out common nontrivial squarefree kernels, including shallow and large prime support, and independently exclude the case of both actual norms being rational squares, or obtain a genuinely degree-adaptive witness outside the escaping ranges. No proof-graph edge should be marked closed on the basis of this result.

Verification: written mathematical argument using an unconditional published prime-in-progressions theorem; exact modular determinant controls passed (36 prime-power and 4 mixed conductor residues). These controls do not prove the theorem and cover only monic truncated-harmonic cases. Lean 4.36.0 / Mathlib 4.36.0 compilation was not performed (Lean toolchain unavailable in the execution environment; git network access failed). An initial broader overlapping mod-p experiment timed out and was replaced with smaller checks. No universal discriminant theorem is claimed.
