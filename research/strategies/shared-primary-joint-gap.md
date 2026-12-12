# Two simultaneous gap-two cancellations, with a third-place witness

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7661314569),
[#719](https://github.com/porarrirr/yamamura-conjecture/pull/719),
[#851](https://github.com/porarrirr/yamamura-conjecture/pull/851) (one-site orientation),
[#856](https://github.com/porarrirr/yamamura-conjecture/pull/856) (geometric support),
and [#857](https://github.com/porarrirr/yamamura-conjecture/pull/857)
(partial complete collision census at a different degree).

**Actual, fixed constant one:** there are infinitely many strict third-dyadic-quarter
odd squares for which *both* 109 and 379 have two critical contacts of depths 3
and 1, one in each of the lower and upper layers. At both primes the full rational
discriminant is locally square. The two Hasse pairs on these sites have product
$(-1,+1)$. This does **not** exhaust the collision support: a separate contact-free
13-adic nonsquare unit proves the rational discriminant is nonsquare at every
degree constructed here. The all-prime simultaneous exclusion and the
residual of #796 stay open.

The unconditional full odd-place Hasse products for these forms are
$(-1,+1)$ by [#693](https://github.com/porarrirr/yamamura-conjecture/pull/693).
Consequently the product over **all remaining odd places** is exactly
$(+1,+1)$ in this family. This statement is about their product, not the
individual signs, or the product restricted to other collision primes.
The 13-adic nonsquare unit is not detected by that aggregate.

## 1. Exact overlap, including its multiplicities

Let $W_d=\operatorname{Res}(\Phi_d,L_nF_n)>0$ and let $M$ be a positive carrier.
Suppose we can evaluate $V=W_e$ modulo any power permitted by the carrier.
Set $g=\gcd(M,V\bmod M)$ and $h=M/g$. For every prime $p\mid M$,
$v_p(g)=\min(v_p(M),v_p(V))$. If $p\mid h$, that exponent is *strictly below*
the current precision and therefore exact. The remaining part of $g$ is
the full primary part of $g$ coprime to $h$, found by repeatedly dividing
by the gcd with $h$. Save the exact factors; square **only** the remaining
modulus and repeat. The certified and remaining supports are disjoint at
each step, and every remaining positive precision doubles. The result is
the entire primary part of $V$ on the input carrier, not merely
$\gcd(M,V)$. In particular it distinguishes $v_p(V)=v_p(M)$ from larger
exponents, a distinction needed to decide parity.

The relative norm in the replay has $e=3d$. On singleton first-jet support
the weighted lower root $a$ is known modulo the carrier, as in #849/#856.
Its lift modulo newly requested powers uses Newton on $a^d=1$, whose
derivative is a unit at tame primes. For each primitive parent $b=a^j$,
write the actual folded polynomial as $U+TV+T^2W$ modulo $T^3-b$.
If $3\mid d$, the relative norm is
$U^3+bV^3+b^2W^3-3bUVW$. Otherwise first delete the unique *lower* lift
$y=b^{3^{-1}\bmod d}$. The quadratic factor is $T^2+yT+y^2$, and the
relative norm there is $u^2-yuv+y^2v^2$ for $u=U-y^2W$, $v=V-yW$.
In particular no division by the harmonic value at the deleted root is
required at a collision. The product over primitive parents is precisely
the upper scalar norm modulo the requested carrier. On the small
non-singleton residual in these examples a direct resultant of already
reduced coefficients suffices; this does not construct the actual
upper integer norm.

| Actual degree | Pair $d,e$ | Complete common tame support | Exponents at the common prime |
|---|---|---|---|
| $231^2$ | $7,21$ | $\{43\}$ | $(1,1)$ |
| $315^2$ | $63,189$ | $\{379\}$ | $(1,1)$ |

At $315^2$, the singleton lower carrier exceeds 5.15 million bits, but the
second lift is only modulo $379^2$. The separate rank-two lower carrier is
$127^2$ and gives no upper contact (the two lower roots are 81 and 71);
it is not discarded. The exact $379$ overlap is new for this pair, not a
proof of the complete support involving all other conductors.
An independent below-degree census checks 9,521 odd tame primes and
the three odd degree primes at $315^2$. The tame colliders are exactly
127, 379, 22051 through the degree. Their local square flags are
square, square, nonsquare; their pairs are $(-,+),(+,+),(+,-)$,
respectively. Both roots at 22051 have order 11025, so it is neither of
the two packets in the all-prime cross calculation. The degree prime 7
also has a contact-free nonsquare unit. No above-degree census is inferred.

## 2. Control the last digit without changing the depth pattern

At a split critical root $z$, take its Teichmüller lift ($z^p=z$) and let
$P=p^e$ be the largest power at most $n$. If $e\ge k$ then modulo $p^k$
the actual normalized value $P F_n(z)$ depends on just the first $k$
base-$p$ digits $b_0,\ldots,b_{k-1}$:
$$
 \sum_{j=0}^{k-1}p^j
   \sum_{\substack{1\le i\le B_j\\p\nmid i}}\frac{z^i}{i},
 \qquad B_j=\sum_{i=0}^{j}p^{j-i} b_i .
$$
The constant term $P$ vanishes at the stipulated precision. For a new
last digit only the last summand changes, and its change is a short
finite logarithm in the residue field. Complete blocks split
$i=pq+r$ and expand $(pq+r)^{-1}$; since $z^p=z$, the resulting weighted
geometric moments are computed by binary doubling rather than long
coefficient sums. There are literal scalar controls for this step.

The $315^2$ site 379 has exactly the two critical roots $196,225$
of orders $63,189$. Keeping them and choosing the prefix
$(261,140,121,c)$ yields the same depths $(3,1)$ and upper divided
unit 102 both at $c=3$ and at $c=0$. At the seed residue of the
single-site construction, changing $c$ from 3 to 0 changes the full
normalized discriminant unit from the square 191 to the nonsquare 53
and the signs from $(+,+)$ to $(-,-)$. The resulting two explicit
2377-bit square roots are produced by the checker and independently
checked by the pinned trace evaluator of #851. At the square-local
example a different prime 13 has odd valuation. This tests the
difference between two actual angular outcomes, not only synthetic perturbations.

## 3. Couple the two square-local gap-two patterns

For fixed $p$ and leading digit $b$, let $H_b$ be the leading finite
logarithm, and let $G$ cut out the selected critical roots at a seed exponent.
The regular product of $H_b$ on all noncontact stationary roots can be
computed by reduction of $(X^n-1)/((X-1)G)$ modulo $H_b$. It depends only
on the exponent class modulo the multiplicative orders of the nonzero
factors of $H_b(X)(X-1)G(X)$, with a factor of $p$ to cover the repeated
factors here (all multiplicities are $<p$). The factor $X$ causes no
condition for the positive exponents used. Include $p-1$ for the leading
coefficient power. The corresponding checks are in the exact replay.
Frobenius powering in the leading term permutes the critical roots and
thus does not change the regular norm. The two split roots themselves are
fixed by the exponent change.

Use the following residue and leading-digit conditions:

| Place | Residue seed for $s$ | Leading digits | Orders of the two roots | Normalized unit | Signs |
|---|---:|---|---|---:|---|
| 109 | 980876310381 | $(37,31,10,1)$ | $9,27$ | 61 (square) | $(-,+)$ |
| 379 | 94941 | $(261,140,121,3)$ | $63,189$ | 185 (square) | $(+,+)$ |
| 13 | 21 | $(5)$ | none | 11 (nonsquare) | not needed |

The three respective periods are
$$
 T_{109}=\operatorname{lcm}(2,109,108,109^{34}-1),\qquad
 T_{379}=\operatorname{lcm}(2,379,378,379^{25}-1,379^{26}-1,379^{86}-1,379^{121}-1),
 \qquad T_{13}=371280 .
$$
The residue seed 94941 is only a seed for the regular product at
$b=261$, not a claim that its square has that leading digit.
The reduction has exactly the listed 379 roots and regular unit 231
there. In the joint class the two divided units at 379 are 222 and 102;
at 109 they are 17 and 61. The full angular units are their products
times the regular units 231 and 77, respectively. For two simple split
odd-depth contacts $x,y$ with divided units $u,v$, the first Hasse sign
reduces to $\chi_p(-uv)$ and the ratio of the signs is
$\chi_p((1-x)(1-y))$ (the full unit is squared in the first sign and the
contact discriminant is a square). This gives exactly the table.
At 13 the regular product itself is 11 and has no contact factors;
normalizing the discriminant changes it by a square because the degree
is an odd square.

Let $r$ be the least nonnegative simultaneous CRT residue for the
three rows and let $T=\operatorname{lcm}(T_{109},T_{379},T_{13})$.
The CRT modulus has 2417 bits. Set
$$
 E=624115217,\qquad F=789902347,\qquad K=5346204708,
 \qquad B_{379}=14228979681,\qquad B_{109}=48285475.
$$
The **whole** interval
$$
 I=[B_{379}379^E,(B_{379}+1)379^E)
$$
lies strictly inside
$[B_{109}109^F,(B_{109}+1)109^F)$, the strict Q3 window
$(3\cdot2^{K-1},7\cdot2^{K-2})$, and the base-13 leading-band-5 window
$(5\cdot 13^{1444748493},6\cdot 13^{1444748493})$.
The Python replay verifies these comparisons by **exact rational intervals
for logarithms**, not floating-point estimates. For range-reduced $x\in[1,2]$,
the power series in $z=(x-1)/(x+1)$ has all nonnegative terms
and the tail after $m=66$ terms is bounded by
$2z^{2m+1}/((2m+1)(1-z^2))$.
The Euclidean floor-sum routine only locates a candidate exponent;
all final interval comparisons are independent of that locator.

Take the least $s\equiv r\pmod T$ at or above
$\lceil\sqrt{B_{379}379^E}\rceil$. The square-root interval has length
$$
 \frac{379^{E/2}}{\sqrt{B_{379}+1}+\sqrt{B_{379}}} > T+2 .
$$
So $n=s^2$ is a specific actual odd square in $I$, defined without writing
a literal five-billion-bit degree. All CRT and strict order conditions
are checked before using the table. In particular the lower roots really
are lower and the order-27/order-189 roots really are upper.

To repeat, scale $I$ by $379^t$ with a positive simultaneous near-return
of $(t\log_{109}379,t\log_{13}379,t\log_2 379)$ modulo 1. Such near-returns
exist arbitrarily late by pigeonhole on the compact three-torus: a
bounded subsequence of return times would give an exact period, whose
multiples also return. The strict interval margins above persist under
sufficiently close returns, the base-379 leading digits are unchanged,
and the square-root interval still contains a representative of the
same CRT class. This proves infinitude of the explicit type, without
assuming independence of any logarithms.

## Replay and scope

Python 3.12.16, SymPy 1.14.0, python-flint 0.9.0 (libFLINT 3.6.0).
The checkers verify their pinned helper hashes.

~~~sh
curl -fsSLo /tmp/trace851.py https://raw.githubusercontent.com/porarrirr/yamamura-conjecture/25f1e5d83795184514e2f3364a49dd17b9f562eb/Yamamura/Research/check_trace_shallow_orientation.py
curl -fsSLo /tmp/tensor848.py https://raw.githubusercontent.com/porarrirr/yamamura-conjecture/623363f23b00f41cfdc1ba65fb51883cb81a3daa/Yamamura/Research/check_tensor_cyclotomic_collision_cuts.py
curl -fsSLo /tmp/local846.py https://raw.githubusercontent.com/porarrirr/yamamura-conjecture/7867061406ef5363af8d8d06edb67614e682f05e/Yamamura/Research/check_ramified_collision_radicals.py
python3 Yamamura/Research/check_split_collision_digits.py --trace-helper /tmp/trace851.py
python3 Yamamura/Research/check_joint_gap_certificate.py --trace-helper /tmp/trace851.py
python3 Yamamura/Research/check_shared_primary_lift.py /tmp/tensor848.py --census-helper /tmp/local846.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
~~~

Lean verifies gcd/valuation precision, doubling, relative polynomial identities,
rounding inequality and terminal character arithmetic. The local-field
interpretation, exact rational logarithm certificate, compact recurrence
and large modular norms are written proofs plus exact external arithmetic,
not Lean endpoint proofs. Neither the pairwise norm reconstruction nor the
finite-place compatibility decides full angular or sign conditions at every
collision prime. The first open goal remains the #796 prescribed-degree witness.
