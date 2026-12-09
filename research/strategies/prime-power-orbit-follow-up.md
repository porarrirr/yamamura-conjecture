# Active higher-degree orbits at arbitrary prime powers

Work under #1 and #435. The generic `PrimePowerHenselOrbitEnd` theorem
associates a finite certificate to the **actual** integral critical
product, not to a proxy polynomial. If the band polynomial is the
reduction of the degree-(d) lifted orbit, the geometric identity
has certified exponent (Tmid n), (p
mid n), and every needed
two-layer remainder has normalized first digit coprime to the band,
then the integral critical product has exact valuation (d).
The complement is a unit by separability and (G_n(0)=1).
Odd (d) therefore excludes a square discriminant at odd square (n).

## Exact cubic instances in Lean

| (p) | band | (T) | condition on odd (s), with (n=s^2) and (p
mid s) | third-quartile example (s) |
|---|---:|---:|---|---:|
| 13 | 4 | 549 | (183mid s) | 1,281 |
| 29 | 4 | 6,097 | (6,097mid s) | 7,627,347 |
| 37 | 4 | 12,663 | (4,221mid s) | 645,813 |
| 41 | 4 | 8,615 | (8,615mid s) | 921,805 |

In every row require (ege1) and (4p^ele s^2<5p^e).
The finite certificates use 78, 174, 222, and 246 cells. The Lean
endpoints connect the nonsquare discriminant to the full symmetric group.
The 13 and 29 rows follow up the prior arithmetic notes, including
`9d0223c3bcb16bec4292a102e45761231f023132` (13) and
`43d2d49d67b5cb9aaf1b9c8dc1f88b6949c2df53` (29).

## New 31-adic twelfth band: exact computations, not yet Lean

For (p=31), (m=12), (d=11), the script verifies the conditions of
the generic theorem with (T=12,704,238,448,202,415), modulus
(31^{12}) for the high-precision lift, and modulus (31^2) for the
682 normalized remainder cells. The selected-band experiment in
`82b6eec418bd72a3cbc815947550f893627c114e` did not examine this band.
The checks do not assume irreducibility or trust a black-box resultant:
the normalized residues are tested by polynomial Euclidean division
modulo 31. They imply exact valuation 11 at degrees satisfying
(12cdot31^ele n<13cdot31^e), (ege1), (Tmid n) and
(31
mid n). For example (s=88,929,669,137,416,905) gives
a third-quartile (n=s^2) at (e=22). The concrete 31-adic table is still **not** formalized as a full lifted orbit table. Lean 4.36.0 now contains `Yamamura.Research.PrimePower31Band12Controls` with kernel-reduced exact orbit factorization, example square/divisibility data, hard-quarter scale, exponent-22 band comparisons, and replay dimensions.

Replay both independent arithmetic checks using Python 3:
```sh
python3 research/experiments/prime_power_cubic_orbits.py
python3 research/experiments/p31_band12_odd_orbit.py
```

Local verification after the added arithmetic module: PASS `python3 research/experiments/p31_band12_odd_orbit.py` (682 normalized remainder cells and the displayed third-quartile example); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 6802 Lake jobs completed successfully, all kernel replays passed, and the forbidden-construct/import audit exited successfully. The full Euclidean-division remainder table, lifted orbit certificate, and generic active-orbit hypotheses remain unformalized for the 31-adic row.

The active-orbit result does not cover all odd squares: in particular,
these orders with multiple distinct prime divisors cannot divide any
prime square. A route toward universal coverage still needs witnesses
that depend on the degree, or a structural parity argument. For the
31-adic table, reduce kernel cost by certifying the monic remainder
after each binary step, then either split the prefix table or transport
the row for (a=0) via the lifted Frobenius on the quotient.
