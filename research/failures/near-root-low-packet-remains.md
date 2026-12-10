# The dominant-prime exclusion does not remove the low conductor

At \(n=165^2=27225\) in strict Q3, with \(s=15\cdot11\) and
\(p=181\), the forward harmonic reduction is Band 150. Its distinct
nontrivial common torsion roots with \(S_n\) are all in a single
linear factor of order three, outside the \(11\)-divisible
conductors. The exact reciprocal gcd is \(X-48\);
the forward root is 132. This is a finite control
illustrating necessity of separately examining the low packet,
not an application of the asymptotic dominant-prime theorem.

The root lifts to 313 modulo \(32761=181^2\). Grouping the exact
coefficients of \(181F_n\) by exponent mod 3, excluding its
constant 181, gives residues 31424, 9640, 22188. Thus the lifted
value is \(13213=181\cdot73\) modulo \(181^2\). A separate direct
coefficient loop verifies the same value. Since \(S_n\) is
separable mod 181 and the other residue roots give units, the
valuation of the rational discriminant is exactly \(-27223\),
an actual nonsquare certificate at this one degree.

Reproduce with
`python3 Yamamura/Research/check_near_root_torsion_gap.py --limit 10000`.
Lean checks the folded arithmetic, not the full finite-field gcd.
Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1) and
[the torsion gap](../strategies/near-root-torsion-gap.md).
