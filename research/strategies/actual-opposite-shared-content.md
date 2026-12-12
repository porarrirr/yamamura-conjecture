# Two real shared-odd sites satisfy opposite quadratic content channels

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7649403076).
Refs #719, #720, #752, #753, #756. Actual harmonic controls,
not a counterexample to the conjecture.

## The same degree realizes both channels

At the strict-Q3 degree \(n=s^2\), with
\[
 s=138092796998468805865121295,\qquad
 n=19069620582860315238331553297102916945839805062477025,
\]
the full rational discriminant is locally square at **both**
131 and 211. At each prime there is a lower degree-one
contact in conductor 5 and a single higher conductor
degree-one contact, each of exact depth one. At 131 the
two contacts have the same quadratic label in
\(E=\mathbb Q(\sqrt5)\); at 211 they have opposite labels.
Their Legendre symbols of 2 are both negative.

Let \(A=L_n F_n\), \(\alpha=N_{\mathbb Q(\zeta_5)/E}A(\zeta_5)\),
and let \(\beta\) be the product of the two actual relative norms
at conductors 65 and 105 into \(E\). For the direct/reflected
products \(\alpha\beta,\bar\alpha\beta\) of #719, the exact
split-prime ledger is:

| prime | lower conductor | other conductor | lower/other labels | content parity (direct, reflected) | full unit |
| --- | ---: | ---: | --- | --- | ---: |
| 131 | 5 | 65 | same | \((0,1)\) | 60 |
| 211 | 5 | 105 | opposite | \((1,0)\) | 120 |

Indeed at 131 the direct branch depths are \((2,0)\) and
the reflected depths are \((1,1)\), up to label swaps.
At 211 this is reversed. Thus the two required *types*
of content contribution in #719 can occur simultaneously
at real shared-odd contacts of the same polynomial,
rather than only in a synthetic local model. Inclusive
global content signs can involve other primes, so the
table is not an assertion of a global sign or global
square hypothesis. All other conductors are units at
these two sites, and both listed full units are
quadratic residues in their respective fields.
A different prime, 179, sees the full discriminant as a
nonsquare unit by Band 2, residue 159 after square factors.
No global cancellation of all witnesses is claimed.

## Exact calculation of the two local classes

The leading harmonic digits are 29 at \(131^{24}\) and
14 at \(211^{22}\). Omitting the noncritical root 1, the
entire gcd of the corresponding digit with \(X^n-1\) is
\((X-58)(X-9)\) mod 131 and \((X-188)(X-36)\) mod 211.
The orders of these roots are exactly \((5,65)\) and
\((5,105)\). The sector label is obtained by comparing the
two roots' order-5 powers in the usual embedding:
at 131 they agree; at 211 the exponent relating them is
3, a quadratic nonresidue modulo 5. All four roots have
prime-to-residue-characteristic order and are simple in the
critical divisor.

For each prime \(p\), if \(P=p^a\) is the maximal
power \(\le n\), reduce \(p^a F_n\) modulo \(p^2\)
at the actual root-of-unity lifts. Only denominators
\(j=p^{a-1}m\) survive. The normalized coefficient is
\(p/m\) if \(p\nmid m\), and \(1/(m/p)\) otherwise.
Here \(p\equiv1\) modulo the relevant conductor, so the
lift itself equals its \(p^{a-1}\)-st power.
Ascending evaluation and independent Horner evaluation
give the divided digits \((2,69)\) mod 131 and
\((200,157)\) mod 211; these are nonzero.
Both full rational discriminant valuations are therefore
exactly two. The nonsingular factor of the angular product
is the resultant of the complementary critical divisor
with the leading harmonic digit. We compute that resultant
from a small remainder, with the leading-coefficient
power retained, in two ways: from \(X^n-1\) followed by
exact division, and by binary doubling of the geometric
sum followed by exact division. This gives regular/singular
unit factors \((46,7)\) and \((143,172)\) respectively.
Changing the LCM unit or accounting for the odd-square
discriminant prefactor does not change squareclass.

## This simultaneous local pattern recurs infinitely often

This is an application of the compact-log recurrence, with
higher precision retained instead of just Band number. Fix the
template \(n_0=n\), the three primes, the conductor labels,
and all three local unit signs. At 131 and 211 retain the
integer leading index
\(\lfloor n'/p^{a'-1}\rfloor\), namely 3829 and 2954 in the
template. This also retains the leading Band index \(b\)
and the exact surviving coefficient list mod \(p^2\).
Preserving the critical root labels needs only fixed integer
congruences. In fact let \(T=H_b(X)(X-1)g(X)\) over
\(\mathbb F_p\) with \(g\) the displayed critical gcd.
The factor \(X\) is simple in \(T\); on \(T/X\), \(X\) is
a unit of a finite ring, of finite order \(C\).
Taking \(n'\equiv n_0\bmod C\) preserves
\(X^{n'}-1\bmod T\) and the complementary resultant residue.
Include \(p-1\) for the leading coefficient power, \(p\)
for unramifiedness and the two conductor orders; all are
fixed congruences. At 179 retain Band 2 and \(n'\equiv n_0\)
modulo \(179(179-1)\). They can all be imposed by
\(s'\equiv s\bmod M\) for a single fixed even integer \(M\).

The logarithms of the fixed size ratios at the three
primes and at 2 are interior to their respective required
intervals at \(n_0\). Near-zero returns of the continuous
log flow on the compact closure of these four clocks have
bounded gaps. Hence there are arbitrarily late windows of
fixed positive log width where all four size requirements
hold. Each contains a growing interval of positive square
roots, eventually containing an odd \(s'\equiv s\bmod M\).
The three signed Laurent evaluations and two opposite
content contributions then recur on the actual strict-Q3
degrees \(n'=(s')^2\). The third prime continues to
certify nonsquareness. The root set actually has positive lower
relative density among positive odd integers: below every large
endpoint there is a full favorable log window within bounded
multiplicative distance, contributing a fixed positive proportion
of roots in the fixed progression. No independence of reciprocal
logarithms, prime distribution, or high-degree norm
factorization is required for this argument.

## Verification and remaining obligation

Run python3 Yamamura/Research/check_actual_opposite_shared_content.py
with Python 3.12, FLINT 0.9 and SymPy 1.14. Full short gcds,
orders, actual lift digits and two angular computations pass.
The script additionally constructs and verifies an 838361-bit
return of the same arithmetic template, using integer endpoints
and residual periods so no giant polynomial is needed. Lean checks
normalized digits, labels, unit residues and the two parity channels. The prime-place
linkage and infinite recurrence arguments
are written.

The actual shared-odd pair and opposite difference-two
mechanisms can coexist while *these two places* are both
locally square. This does not resolve the surviving-place
selection problem for every prescribed degree.
