# Three independent above-degree valuation rows at 26,286,129

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7589556584)),
#312, #412, #580 and #582. The fixed target, result, graph, toolchain,
workflow and verifier are unchanged.

For \(n=9\cdot1709^2=26,286,129\), the three actual geometric-resultant
packets of #582 have **three linearly independent parity rows at primes
strictly exceeding \(n\)**. At least one prime above \(n\) therefore has
odd valuation in the full rational discriminant. This does not identify
any of the three primes, or assert that all three are odd for the full
discriminant. It is a pointwise upgrade of the square-root cutoff in #582.

## Complete lower audit

Write \(A=9,q=1709\). The base packet uses conductors 3 and 9,
and the two tower packet polynomials are \(\Phi_q(X^9)\) and
\(\Phi_{q^2}(X^9)\). The checker includes the exact square-root
audit: all three parity columns are zero through 5127. This includes
the special prime \(p=q\), and the only base nonunit \(p=19\) in that
range, of valuation 2.

Above 5127 and through \(n\) the leading exponent is 1. In
\(n/(b+1)<p\le n/b\), the reduction of \(pF_n\) is \(H_b(X^p)\)
with \(H_b=\sum_{i=1}^b X^i/i\). The factor \(p^e\) and passing instead
to the integral clearing denominator normalize by a unit, so neither
changes the valuations of the integer packets. Frobenius replaces
\(H_b(X^p)\) by \(H_b(X)\) in the residue resultant.

* **Base:** Take the integral \(L_bH_b\), \(L_b=\mathrm{lcm}(1,\dots,b)\),
  folded in the nine cyclic coordinates. Here \(p>b\) and hence
  \(L_b\) is a unit. The determinant for \(S_9=\Phi_3\Phi_9\)
  is the norm at \(\omega^2+\omega+1=0\) times the quadratic norm of
  \(u^3+\omega v^3+\omega^2 w^3-3\omega uvw\), grouping the \(\Phi_9\)
  coefficients by exponents modulo 3. Both norms are exact integers.
  Testing these precomputed band values against every one of the
  1,640,545 primes strictly above 5127 and at most \(n\) gives **no**
  singular base row. Independent integer multiplication and resultant
  comparisons check the norm formula on exact folded data.
* **Upper:** If the residue degree on \(q^2\) can contribute odd
  valuation, \(h=\operatorname{ord}_q(p)\) is odd and
  \(\operatorname{ord}_{q^2}(p)\le b-1\). If lifting does not multiply
  the order by \(q\), the residue of \(p\) is the unique lift \(a^q\bmod q^2\)
  of its nonzero residue \(a\bmod q\) satisfying \(x^{q-1}=1\).
  Uniqueness follows by expanding \((a+qk)^{q-1}\bmod q^2\).
  Sieve all representatives of these lifts through \(n/(h+1)\);
  none is prime above 5127. If the order is multiplied by \(q\),
  \(3q\) already exceeds the maximum \(b\), so \(h=1\). The
  remaining progression \(p\equiv1\bmod q,\ p\le n/(q+1)\) also
  has no prime above 5127. Thus the upper parity column is zero
  below or at the degree.
* **Lower:** If \(\operatorname{ord}_q(p)=h\) is odd and \(h\le b-1\),
  test the gcd of \(H_b/X\) with \(\Phi_q(X^9)\) for \(p\equiv1\bmod 3\),
  or only \(\Phi_q(X)\) when \(p\equiv2\bmod3\) (then the omitted
  mixed conductors have even residue degree). A binary geometric
  sum in the polynomial quotient gives the exact remainder without
  building the cyclotomic polynomial. In 3,741 gcds the only
  nonunits, both degree one, are \(p=20509,133303\). Their actual
  valuation parities are not needed and are not asserted.

## Independence despite unknown lower parities

The three prime probes \(59,227,8762051\) are in Band 2 at this
degree and are units on all three packets. Direct finite-field
values of the corresponding geometric factors give respective
character-bit rows \((0,1,0),(0,0,1),(1,1,0)\), with columns in
base/lower/upper order and bit 1 meaning nonsquare.

Strip all odd valuation factors at or below \(n\). Only the lower
column can change. Both potential lower primes \(20509,133303\)
are squares modulo 59, so the first signature is unchanged.
Regardless of their parities at the other probes, the corrected
rows have form \((0,1,0),(0,u,1),(1,v,0)\). These are independent
for all \(u,v\). Consequently the large parity columns themselves
have rank 3, which forces three distinct above-degree primes with
independent rows. Some row has odd sum, since the even-sum subspace
is only two-dimensional. In fact the first corrected signature
proves existence of an odd row in the nonresidue sector modulo 59.

## Reproduction and limits

    g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/check_above_degree_rank_lower.cpp -lgmpxx -lgmp -o /tmp/above-degree-rank-lower
    python3 Yamamura/Research/check_above_degree_rank.py /tmp/above-degree-rank-lower
    lake env lean Yamamura/Research/AboveDegreePacketRank.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Python/SymPy and C++17/GMP are used. C++ packs nonnegative
polynomial coefficients in 64-bit limbs for exact GMP convolution.
Products are reduced modulo \(p\); the bound on any integer convolution
coefficient is at most \(2b p^2\le2n^2<2^{64}\). Reversal and a
Newton inverse give the remainder, with the final ordinary
Euclidean gcd computed independently of that inverse. The checker
asserts the degree of every remainder. The optional sector command
(/tmp/above-degree-rank-lower 26286129 sector) independently limits
the lower search to nonresidues at 227, but the proof uses the
complete search.

Lean checks the cubic norm, correction-independent sign rank and
fixed anchor numerals. The arithmetic search and cyclotomic valuation
assembly are separate verified calculations and a paper proof, not
a Lean endpoint. The reason there are so few lower collisions here
is special to these actual numbers; extending the cutoff to arbitrary
degree is open.

## Lean verification status

`Yamamura.Research.AboveDegreePacketRank` compiles under Lean 4.36 and is kernel-checked: the cubic norm identity, correction-independent rank forcing three independent valuation rows, and anchor arithmetic. Registered as graph node `above-degree-packet-rank-input`. The exhaustive prime scans, Teichmüller enumeration, and general cancellation remain unformalized.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.AboveDegreePacketRank` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).
