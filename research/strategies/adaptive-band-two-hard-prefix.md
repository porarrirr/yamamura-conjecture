# Moving second-band certificates in six further hard windows

This is a finite formalization under issue #1 (exploration), not
an unrestricted proof of Yamamura. It continues the Lean-checked
hard-odd-square frontier of #347 and uses the actual band-two
discriminant theorem of #106/#124, as in #250. Large nonformal
searches, including #220, are not a substitute for the checks here.

For every odd integer s with 10001 ≤ s ≤ 61304 whose square lies
in the third dyadic quarter, a separately chosen prime p in
(s²/3,s²/2) gives a nonsquare discriminant. The exhaustive windows
and data counts are:

| Dyadic exponent k | Odd roots | Certificates | Prime roots (external count) | Prime trials | Maximum per root |
|---:|---:|---:|---:|---:|---:|
| 26 | 10035–10835 | 401 | 85 | 860 | 9 |
| 27 | 14189–15325 | 569 | 121 | 1219 | 11 |
| 28 | 20067–21673 | 804 | 164 | 1727 | 10 |
| 29 | 28379–30651 | 1137 | 219 | 2405 | 14 |
| 30 | 40133–43347 | 1608 | 306 | 3483 | 17 |
| 31 | 56757–61303 | 2274 | 414 | 4597 | 12 |
| **Total** | | **6793** | **1309** | **14291** | **17** |

The proof covers every odd root in the stated windows, not merely
roots marked prime or a list of successful examples. The final
Lean interval inequalities also prove that no k outside 26–31
is possible between the two root bounds. The largest covered
degree is 61303² = 3758057809 (the upper root bound 61304 is even).

## What Lean verifies

- The prime certificate is a Lucas tree: small leaf primality
  is checked directly; each internal factorization and witness is
  checked against Mathlib's proved Lucas criterion. The constructor
  data are not trusted, nor is the list presumed complete.
- Every witness prime is at least 5 and satisfies the two strict
  band inequalities. Binary modular exponentiation checks the
  Euler sign of 3·s²·(2^(s²)+1) without expanding the huge power.
  The existing true discriminant result transfers the nonsquare.
- Each shard is checked with kernel evaluation, not native
  compilation, and the index proof accounts for every odd root.
- The final Galois module obtains alternating-group containment
  using the existing prime-window and local-degree theorems, then
  the nonsquare discriminant gives the full symmetric group.

The SymPy candidate generator is untrusted. A second Python
checker parses the Lean data, verifies each factor and modular
Lucas identity recursively using only the standard library,
uses a reciprocity Jacobi symbol rather than Euler's exponent to
check the sign, and confirms the exact six window lengths.

## Reproduce

The unchanged field-theory artifacts are pinned to
DiscriminantObstructions from #392 at 95439e0808c2d1c9602d492434fa38586552cdea;
DiscriminantGaloisBridge from #117 at e5a1731966538a1850e8a373952104946b1224af;
JordanPrimeCycle from #132 at f052c6636c8086126981e89080c6bbb47b9a94ee;
LongPrimeLocalDegree and JordanPrimeInterval from #372 at
6bc0bdcbc226bb261d0e5448cb64a53da834badd. The fixed Target,
Result, proof graph, verifier and workflows are unchanged.

~~~sh
python3 Yamamura/Research/generate_adaptive_band_two.py
python3 Yamamura/Research/check_adaptive_band_two.py
lake exe cache get Mathlib.NumberTheory.Bertrand Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol Mathlib.Tactic.Primality.Lucas Mathlib.Tactic Mathlib.RingTheory.Polynomial.Resultant.Basic
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/imports.json
~~~

The exact remaining mathematical obstacle is a pointwise witness
argument for every larger residual degree, or a different proof
of nonsquareness. Success in these finite windows is not proof of
a uniform bound on the number of prime trials.

Lean 4.36 build of the actual symmetric-group endpoint: 6885
Lake jobs. A representative 128-degree shard compiled in 4.5 s
on the research environment. Shards were split so no certificate
proof requires reducing the combined data table at once.
