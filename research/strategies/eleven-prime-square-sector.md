# Eleven-adic prime-square projection and large witnesses across adjacent bands

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7587367537)),
#400, #487, #565, #572, #576 and #577. The fixed target, graph, result,
toolchain, workflow and verifier are unchanged.

## Exact angular profiles

Fix \(t\ge0\), let \(A=11^{2t}\), and take degrees \(n=Aq^2\) with prime
\(q\ne11\). Let \(e=\lfloor\log_{11} n\rfloor\), \(b=\lfloor n/11^e\rfloor\).
With \(L=\mathrm{lcm}(1,\ldots,n)\), define
\(R_d=\mathrm{Res}(\Phi_d,LF_n)\) and \(T=R_qR_{q^2}\). Then for every
row below and every \(q\) not dividing its period, \(T\) is an 11-unit.
The following exact table counts the reduced prime-root residue classes
giving \((T/11)=-1\).

| Band | Period \(M\) | Negative classes / reduced classes mod \(M\) |
| --- | ---: | ---: |
| 1 | 1 | 0 / 1 |
| 2 | 5 | 2 / 4 |
| 3 | 5 | 2 / 4 |
| 4 | 120 | 0 / 32 |
| 5 | 15 | 0 / 8 |
| 6 | 80,525 | 32,200 / 64,400 |
| 7 | 1,330 | 144 / 432 |
| 8 | 9,743,585 | 3,802,064 / 7,613,424 |
| 9 | 885,780 | 92,736 / 186,624 |
| 10 | 60 | 0 / 16 |

This is a classification for prime roots outside finitely many primes,
not for all odd squares or the full local class at ramified degrees.
For \(A=1\), it gives the entire 11-adic squareclass because the rational
multiplier relating \(T\) to the discriminant is square. For \(A>1\) we use
only the retained projection, not the full 11-adic angular residue.

Write \(S_m=1+Z+\cdots+Z^{m-1}\) and \(H_b(Z)=\sum_{j=1}^b Z^j/j\)
over \(\mathbf F_{11}\). Modulo 11, \(11^eF_n=H_b(Z^{11^e})\).
Frobenius permutes the primitive \(q\) and \(q^2\) roots. The scalar
from passing to \(LF_n\) occurs to the even power \(q^2-1\); the
factor \(Z\) contributes 1. Thus the desired character equals that of
the product of \(S_{q^2}(x)\) over roots of \(H_b(Z)/Z\), counted with
multiplicity. The scalar leading coefficient also occurs to even power.
The resultant switch has positive sign since \(\deg S_{q^2}\) is even.

On each irreducible factor, let \(x\) have order \(d\). At \(x\ne1\) take
the multiplicative character of the norm of \((x^{q^2}-1)/(x-1)\);
it equals the character of that ratio in the finite field, since the
norm exponent is \((11^{[F:\mathbf F_{11}]}-1)/10\). This is nonzero for
\(q\nmid d\), and depends only on \(q\bmod d\). At \(x=1\) the geometric
sum gives the square \(q^2\) mod 11, and repeated factors contribute
their actual exponent. This explains why the table uses the lcm of
the orders and reduced classes, not an unweighted table of square
residues. In Bands 2 and 3 the factorizations are
\(6Z(Z-9)\) and \(4Z(Z-3)(Z-1)\); their order-five roots give
geometric values \(6,7\) respectively for \(q^2=4\bmod5\),
and 1 for \(q^2=1\bmod5\). Thus the shared criterion there is
exactly \(q\equiv\pm2\bmod5\).

The small C++ certificate checks the ten polynomial factorizations
and exact root orders, marks square field elements, and counts
the complete reduced classes. In the large fields the displayed root
itself generates the index-two subgroup, so enumerating powers of
\(Z\) suffices and takes linear time in the order. The separate
Python verifier checks irreducibility and periods with SymPy, and
compares the signs to determinants of finite-field multiplication
and actual coefficient folds.

## From negative projection to a genuine odd discriminant valuation

Every omitted conductor is 11-divisible. For \(p\ne11\) in the
sector \((p/11)=-1\), its residue degree in any omitted cyclotomic
field is even: the field contains \(\mathbf Q(\zeta_{11})\), where
the order of \(p\bmod11\) is even, and residue degrees multiply.
So all omitted norms contribute even valuations there, including
for primes ramifying in another conductor layer. The square rational
prefactor \(n/L^{n-1}\) also contributes only even valuations.
A negative retained character hence forces an odd full-discriminant
valuation in that sector. For fixed \(A\), the degree prime \(q\)
itself is eventually not such a witness: at \(q>A\) the leading
\(q\)-band is \(A\), and the normalized \(S_{q^2}\)-resultant
is a unit unless \(q\) divides the numerator of the fixed nonzero sum
\(\sum_{j=1}^A1/j\). This follows by evaluating at 1 because
\(S_{q^2}\) reduces to \((Z-1)^{q^2-1}\). Only a finite set is excluded.

Set \(\alpha=3/2,\ \beta=7/4,\ X=2^k,\ Y=\sqrt{X/A}\) and
\(\delta=\sqrt\beta-\sqrt\alpha\). Use the adaptive primitive
budget of #577, with \((p/11)=-1\) in place of \((p/7)=-1\).
To recall its exact premise, a sector prime \(p<q\) of odd
retained valuation comes from a residual factor of odd degree
\(d\le b_p-1\), \(b_p=\lfloor n/p^{\lfloor\log_p n\rfloor}\rfloor\).
Hence \(q\mid \Phi_h(p)\) for odd \(h=\mathrm{ord}_q(p)\le d\).
The logarithmic cost is bounded by charging
\(\varphi(h)\log(p+1)\) for each possible odd \(h\).

For \(p\le B_6=(\alpha X)^{1/6}\), split at \(C=(\beta X)^{1/7}\).
The lower range costs \(O(C^3)\), while \(C<p\le B_6\) has
\(b_p\le\beta X/p^6\) and costs \(O(X^2 C^{-11})\).
Thus \(O(X^{3/7})=o(Y)\) total. For \(B_6<p\le B_5=(\alpha X)^{1/5}\)
use \(b_p\le\beta X/p^5\). The odd-totient sum is
\(2z^2/\pi^2+O(z\log(2z))\), and
\(\sum_{p>B_6,(p/11)=-1}\log(p+1)/p^{10}\sim B_6^{-9}/18\)
by the prime number theorem for the five fixed nonresidue classes
modulo 11. This gives the same additional absolute cost as #577:
\((\beta^2/(9\pi^2\alpha^{3/2})+o(1))\sqrt X\).
No distribution assertion about prime divisors of the primitive
values is needed.

## Uniform block coverage and mean

Let \(f_b\) be the table's fractions. With block \([\alpha X,\beta X)\),
the proportion with negative sign is
\[
 D_k+o(1),\qquad
 D_k=\frac{1}{\delta}\int_{\sqrt\alpha}^{\sqrt\beta}
     f_{\lfloor Xu^2/11^{\lfloor\log_{11}(Xu^2)\rfloor}\rfloor}\,du .
\]
Indeed a block intersects only boundedly many bands; the prime
number theorem in the finite fixed residue moduli applies to each
subinterval, with error \(o(Y)\) uniform in its endpoints, by
subtracting two endpoint counts. At least \(D_k-o(1)\) of the prime
roots have a genuine witness beyond \(B_6\) for each fixed \(A\).
For \(A=1\) the fraction beyond \(B_5\) is at least
\[
 \max(0,D_k-\beta^2/(9\pi^2\alpha^{3/2}\delta))-o(1).
\]

The positive bands are exactly the adjacent groups \([2,4)\) and
\([6,10)\) in normalized degree. The normalized left endpoints
for a whole block inside one group lie in \((2,24/7)\) or \((6,60/7)\).
Their dyadic index density under the irrational rotation
\(k\log_{11}2\) is \(\log_{11}(120/49)\), about 37.35%.
In every sufficiently large such block at least 33% of each fixed
pattern have an odd witness beyond \(B_6\); for unramified prime
squares at least **14%** have an odd witness beyond \(B_5\), since
\(f_b\ge1/3\) on both groups and the subtracted constant is less than
\(1/3-0.14\). The latter comparison follows using
\(\pi>3.14,\sqrt{27/8}>1.837,\delta>0.0981\) and a rational inequality
checked in Lean.

Positive overlap (without being an entire contained block) occurs
at normalized left endpoints in \((12/7,4)\) or \((36/7,10)\),
with dyadic index density \(\log_{11}(245/54)\), about 63.07%.
Here the lower bound is \(D_k-o(1)\), not a uniform positive
constant as the overlap shrinks. For the mean, integrate over the
uniform logarithmic phase for each fixed \(u\) in the displayed
formula. Translation in a single irrational rotation preserves
its distribution. Thus the Cesàro mean of \(D_k\) is
\(\sum_b f_b\log_{11}((b+1)/b)\), about **24.16%**. It is the exact
mean of the *negative eleven-projected selector* and a lower bound
on the mean fraction with an odd prime beyond \(B_6\). No joint
independence of the septimal and eleven-adic phases is used.
This is not a uniform selector for the remaining phases or roots.

## Reproduction

    g++ -std=c++17 -O3 -Wall -Wextra Yamamura/Research/check_eleven_prime_square_sector.cpp -o /tmp/eleven-sector-check
    python3 Yamamura/Research/check_eleven_prime_square_sector.py /tmp/eleven-sector-check
    lake env lean Yamamura/Research/ElevenPrimeSquareSector.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The exact C++ table exhausts all stated reduced classes; Python
gives 306 independent determinant controls and 20 direct true
normalized folds. Lean checks the factorizations and residue
values in Bands 2 and 3, two nonsquares, the residue-class count
and the exact rational margin. The big table and analytic/field
arguments remain separate from the Lean endpoint.

## Lean verification status

`Yamamura.Research.ElevenPrimeSquareSector` compiles under Lean 4.36 and is kernel-checked: the low-band factorizations and residues modulo 11, the geometric period recurrence of order-5 roots, the negative-class bands 2/3 character transfer, and the rational fifth-root margin. Registered as graph node `eleven-prime-square-sector-input`. Field transfer, the complete ten-band table, and the distribution argument remain unformalized.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.ElevenPrimeSquareSector` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,198 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).
