# Restricted growing-prime witness pools do not cover all hard squares

Refs #1, #5/#8/#87/#163/#202/#227/#228/#278/#265/#276. Exact refuted auxiliary claim: every sufficiently large hard-quarter odd square degree n has either a local nonsquare prime p <= (log n/16)^(1/3), or an actual second-band local nonsquare prime p <= log n/16. Logarithms are natural.

The construction in [quantitative-multiband-crt-escape.md](../strategies/quantitative-multiband-crt-escape.md) produces unbounded hard-quarter degrees with log n < 16 z^3, simultaneously locally square at all p <= z and all actual second-band p <= z^3. It works with the actual discriminant, excludes singular witnesses in the stated second-band range, and does not rely on a fictitious conductor or a density estimate.

Exact local arithmetic replay: python3 Yamamura/Research/check_quantitative_multiband_crt.py (Python 3.13.5, 4.05 s, 15 actual odd-prime bands, 61 all-digit remainders, 641 seed residues). Lean and repository verification not run. This refutes only the restricted growing-prime coverage claim, not larger adaptive pools, #228/#278, or Yamamura. No global finite exception bound is claimed.
