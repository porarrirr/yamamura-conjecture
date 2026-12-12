# Exact quadratic branch cuts and the limit of the conductor swap

For [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1) ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7658170704)), exploration
at the fixed target. Builds on [#762](https://github.com/porarrirr/yamamura-conjecture/pull/762),
[#787](https://github.com/porarrirr/yamamura-conjecture/pull/787),
[#809](https://github.com/porarrirr/yamamura-conjecture/pull/809)
and [#839](https://github.com/porarrirr/yamamura-conjecture/pull/839).
The branch cuts below are exact at **every depth** and require no
prime factorization. The square-blind probe from a single
anti-trace is unchanged; its **swapped difference** has a simpler
rational description and is not an independent nonlinear probe.

## Recover the exact common support with orientation

Take \(k=\mathbf Q(\sqrt{\Delta})\), \(\Delta=q^*=(-1)^{(q-1)/2}q\)
for odd prime \(q\), and the integral basis \(1,\eta\), with
\(\eta^2+\eta+k_0=0\) and \(k_0=(1-\Delta)/4\).
Let \(L=g_L(a+b\eta)\), \(U=g_U(c+d\eta)\) be nonzero integral
packet norms in \(k\), with positive integer contents \(g_L,g_U\);
\(a,b\) are coprime, as are \(c,d\). Assume that the primitive norms
are units at the ramified prime. This holds for the actual lower
and upper packets of \(n=q^2\), since the \(q\)-normalized weight
reduces to 1 on their torsion. Write \(W=a^2-ab+k_0b^2\),
\(V=c^2-cd+k_0d^2\), and \(G=\gcd(W,V)>0\). Then
\[
  A=ad-bc,\quad B=ad+bc-bd,\qquad
            AB=d^2W-b^2V.
\]
The **whole** norm overlap, including its multiplicities, splits
as
\[
    S=\gcd(G,A),\quad O=\gcd(G,B),\quad
       \boxed{\ G=SO,\quad\gcd(S,O)=1,\quad
       \operatorname{cont}(LU)=g_Lg_U O,\quad
       \operatorname{cont}(L\bar U)=g_Lg_U S.\ }
\]

Indeed a prime dividing both primitive norms must split: at an
inert prime a zero norm makes both coordinates zero, and the
degree prime was excluded by hypothesis. Since the coordinates
are primitive, exactly one local branch of each factor has
positive depth, and \(b,d\) are units. If the first packet vanishes
at \(\eta=\rho\), then \(a=-b\rho\bmod p\). Hence \(A\) equals
\(-b(c+d\rho)\) and \(B\) equals \(b(c+d(-1-\rho))\) there.
Exactly one of the areas vanishes, distinguishing the same branch
from the opposite branch. The other is a unit; the identity for
\(AB\) implies divisibility by the **entire** power of \(p\) in
\(G\) in the vanishing area. Finally the valuation of a
quadratic integer's content is the minimum of its two split
depths, so multiplying opposite branches adds that entire minimum
to the product content, while multiplying same branches adds none.
Inert primes do not add content after primitivization. The
argument includes split characteristic two and does not divide
by 2. It separates orientations even when the two depths tie;
it does not assert that the associated angular units are unequal.

For instance, an independent integral CRT control realizes
same-branch depths \((3,5)\) at 11 and opposite-branch depths
\((1,3)\) at 19 in the quadratic field of conductor 5; the exact
cuts put \(11^3\) in \(S\) and \(19\) in \(O\). On actual harmonic
weights, [#834](https://github.com/porarrirr/yamamura-conjecture/pull/834)'s
\(37^{57634}\) at 5477 has lower and upper contacts aligned in
the same quadratic branch, whereas [#838](https://github.com/porarrirr/yamamura-conjecture/pull/838)'s
\(5^{46298}\) at 1051 meets opposite branches. The replay recomputes
the actual lifted depths and both areas modulo the indicated primes,
without computing the enormous norm integers. These are two-packet
controls, not complete support audits for their degrees.

### What content swapping can and cannot impose

At a split prime, the change in content parity under conjugating
one packet is, **if the total rational valuation is even**, the
parity of that packet's norm valuation. Indeed either branch then
has the same parity as the minimum; swapping adds the difference
of that packet's branch depths. At inert primes all packet norm
valuations are even, and swapping changes nothing. Thus if the
full rational norm is square, the rational squareclass of the
ratio of the new and old contents is the norm of the swapped
packet (or product of such norms for multiple swaps). The analogous
exact local identity without the parity assumption uses the sum
of the two minima: it equals twice the sum of individual minima
plus the minimum of the two absolute depth gaps.

For actual \(q^2\) with \(q>3\), the two relative packet norms are
individually rational modulo 8 in strict Q3, by #809 (the
upper packet's side sums vanish and its mod-8 word is scalar;
the lower word follows from that and the displayed total).
At \(q\) each branch has nonzero square residue because the
relative degree \(\varphi(q^j)/2\) is even when \(q\equiv1\bmod4\);
when \(q\equiv3\bmod4\) the two degrees are odd and their sum is
even, and conjugation does not change residue. Thus the
quadratic-content gates for hypothetical rational square apply
to **both** products: the full overlap \(G\) must satisfy
\((q/G)=+1\), and for \(q\equiv1\bmod4\), \(G\equiv1\bmod4\);
when \(q\equiv1\bmod8\), \(G\equiv1\bmod8\). Here the denominator
is odd and prime to \(q\), and \(g_L^2g_U^2\) has no effect.
This is only a necessary condition for a rational square,
not a sufficient exclusion of all locally square colliders.

## The swapped anti-trace is a packet norm pairing

Use unnormalized coordinates for this identity. Write \(D=N(LU)\),
and, with \(t=2\eta+1\),
\(R_+=-t(LU-\overline{LU})\), \(R_-=-t(L\bar U-\overline{L\bar U})\)
as in #839. Then for **every place of \(\mathbf Q\)**,
\[
       \boxed{\ (D,R_+)_p(D,R_-)_p=(D,N(U))_p.\ }
\]
In fact \(R_+R_-=-\Delta^2 AB\), which is square-equivalent
to \(b^2N(U)-d^2N(L)\). If \(b,d\ne0\), factor
\(b^2N(U)\) out of this difference. The remaining factor is
\(1-d^2N(L)/(b^2N(U))\), whose symbol against \(D\) is trivial
by Steinberg: the fraction and \(D\) have the same squareclass.
Thus only \(N(U)\) remains. If \(d=0\) the probes agree and
\(N(U)\) is square. If \(b=0\) the probes are negatives, so
the product is \((D,-1)_p=(D,D)_p=(D,N(U))_p\).
If a probe is zero, its corresponding packet product is rational,
hence \(D\) is square and the defined degenerate signs are trivial.

This gives the conductor swap directly from norms, including
ramified places, without extracting anti-trace coefficients.
For several packets, switching any selection is equivalent to
a single swap of its product, so all switch differences lie
in the span of the ordinary pairings \((D,N(B_j))_p\).
This is a limitation on generating new constraints just by
varying those same switches. It does **not** collapse an
individual unswapped probe (which sees inert angular units)
or the cyclic higher half-turn construction of #840.

### The precise higher cyclic correction is not identically trivial

For the half-turn in [#840](https://github.com/porarrirr/yamamura-conjecture/pull/840)
let \(F\) be the cyclic field and \(K=F^{\langle\iota\rangle}\)
its index-two fixed field. Write \(X=N_{F/K}L\), \(Y=N_{F/K}U\),
\(D=N_{K/\mathbf Q}(XY)\), and here put \(a=L-\iota L\),
\(b=U-\iota U\). Suppose \(a,b\ne0\) and neither probe vanishes.
For products \(C=LU\), \(C'=L\iota U\), the product of the two
relative differences is \(Ya^2-Xb^2\).
Since \(b/a\in K\), put \(\theta=(b/a)^2 X/Y\in K\).
The norm of \(a^2\) from \(K\) is \(\Delta\) times a rational
square: a product of representatives of the conjugate pairs of
\(a\) is anti-invariant under the rational generator.
This \(\Delta\) goes together with the \(\Delta\) from the two
radicals in \(R_F(C)R_F(C')\). By the Hilbert projection formula
and Steinberg over \(K\), the exact residual is
\[
 \Xi_p(C)\Xi_p(C')
   =(D,N_{K/\mathbf Q}Y)_p
       \prod_{w\mid p}(D/(XY),\,1-\theta)_w .
\]
In rank two, \(K=\mathbf Q\) so the extra factor disappears. In
higher rank it genuinely need not disappear; replacing \(XY\)
by its rational norm inside each local symbol is not justified.

An exact **synthetic** control in \(F=\mathbf Q(\zeta_5)\) at 19
shows the boundary. In the power basis take
\(L=(2075,5867,1096,4553)\) and \(U=(2192,731,2922,1461)\).
They come from CRT in the two degree-two orbit rings: in the
first take \(L=19z(1+19z),U=z\bmod19^3\); in the second take
\(L=13+10z,U=1\bmod19^3\). Direct cyclotomic norm and probe
arithmetic gives normalized \((\text{valuation},\text{unit})\)
pairs \(D=(2,18)\), \(R_F(C)=(1,9)\), \(R_F(C')=(2,7)\),
and \(N(U)=(0,1)\). Thus the ordinary rational norm pairing is
trivial and the product of the two half-turn symbols is negative.
These coefficients are not harmonic, and the control is only a
counterexample to a proposed formal collapse in higher degree.

## Exact terminal projection without the dense last product

Let \(g\) generate \((\mathbf Z/q)^\times\). To compute the
quadratic norm pencil down from \(\mathbf Q(\zeta_q)\), take
the product of the \((q-1)/2\) conjugates in the square
subgroup, in the first-order dual algebra. Split the orbit
into two halves and form the two prefix products using
ordinary exact cyclic reduction. Instead of expanding the
last dense product, use the cyclic convolution
\[
   c_j(PQ)=\sum_{i=0}^{q-1}P_i Q_{j-i\bmod q}
\]
**only at \(j=0,1,g\)**, and use the corresponding two
convolutions for each first jet. The output of the subgroup
norm is fixed by the square subgroup. A cyclic representative
then has coefficients constant on the two nonzero cosets:
changing representatives modulo \(\Phi_q\) adds an equal
constant to every coefficient, and every Galois permutation
fixes the exponent-zero coefficient. Thus the three
coordinates give exactly \((c_0-c_g)+(c_1-c_g)\eta\).
The same proof works with one representative per orbit for
another subfield; no matrix determinant or dense final output
is needed. The binary prefix can still be expensive. This
projection reduces the terminal memory footprint, not the
preceding upper relative orbit calculation.

Writing the quadratic dual pencil as
\((a+b\eta)+T(c+d\eta)\) gives
\(W=a^2-ab+k_0b^2\) and \(J=2ac-ad-bc+2k_0bd\).
The exact identity \(bJ-2dW=(2a-b)(bc-ad)\) cross-checks
the area interpretation, following #787. Away from the
degree prime, the common zero support of \(W,J\) is the
actual within-packet collision support: with the monic
stationary algebra étale, over the algebraic closure
the two coefficients are those of the product of the
individual linear factors in \(T\). A single zero of
the constant product leaves one nonzero first-jet term;
two or more make the first jet vanish.

## Safe prime sector: the sub-degree upper signs are neutral when square

For \(q=2\ell+1>5\) with \(\ell\) an odd prime and \(n=q^2\),
suppose \(p<n\), \(p\ne 2,q\), meets an upper critical root.
The largest \(p\)-power \(P\le n\) gives first band
\(b=\lfloor n/P\rfloor<q\): for \(p\le q\), use \(b<p\);
for \(p>q\), use \(b=\lfloor q^2/p\rfloor<q\).
The polynomial \(H_b(X)/X\) of degree \(b-1\) contains every
nonidentity contact, modulo Frobenius. The upper root's residue
degree divides \(2q\ell\) but is smaller than \(q\); degrees
1 and 2 would require \(p\equiv\pm1\bmod q^2\), impossible
for an odd \(p<q^2\). So the degree is \(\ell\) or \(2\ell\).
If \(p\le q\) and \(b-1\ge\ell\), then \(p>\ell\) and
\(P\ge p^2\), implying \(b<4\), a contradiction even at
\(\ell=3\). Thus \(p>q\), and \(b-1<2\ell\); the upper
residue degree is exactly \(\ell\). Also
\(p\le q^2/(\ell+1)\), so \(q<p\le2q-3\).
These one-sided safe-prime range and orbit estimates are
consistent with [#307](https://github.com/porarrirr/yamamura-conjecture/pull/307)
and [#308](https://github.com/porarrirr/yamamura-conjecture/pull/308).

The lower projection has the same residue degree \(\ell\).
Because \(b-1<2\ell\), the first band contains **only one**
orbit across the full stationary algebra as soon as it meets
an upper root. This orbit is upper and odd-dimensional.
If the full determinant is locally square, its depth has
to be even; all other depths are zero. At an odd unramified
prime, both trace forms then diagonalize into square powers
of \(p\) times units, so both Hasse signs are \(+1\).
Thus even without any bound on high primes, an upper contact
below the degree of a safe prime square cannot contribute
to the requested unequal-sign cancellation while the
determinant there is square. This does not exclude
multiple lower contacts or above-degree upper contacts.

## Preliminary exact audit at \(83^2=6889\)

For the actual strict-Q3 degree 6889 the complete odd-prime
stationary census up to the degree gives only lower singletons
at 167, 997, 2657. The ramified prime 83 is a unit case.
The lifted digits and the odd-place Hasse signs here are exact,
with the latter computed for the original common clearing factor
\(L_{6889}\), rather than just the \(p\)-normalized weight.

| \(p\) | root | divided normalized digit | both actual Hasse signs | upper norm residue for the local swap sign |
|---:|---:|---:|:---:|---:|
| 167 | 147 | 55 | \((-,-)\) | 152 (square) |
| 997 | 798 | 996 | \((-,+)\) | 398 (nonsquare) |
| 2657 | 2655 | 224 | \((-,+)\) | 83 (square) |

All three valuations of the rational discriminant are odd;
subtracting the common denominator's contribution changes
them by an even integer. At the other primes through the degree,
the swapped sign \((D,N(U))_p\) is trivial (units at the tame
places and a square \(D\) at 2 and 83). The complete low
product is therefore negative, forcing a different **rational
nonsquare place above 6889**. Without a separate all-prime
collision audit, it could be angular rather than odd-valuation:
at any tame place with even \(v_p(D)\), the rational swap
bit is \(v_p(N(U))\bmod2\) times the normalized angular
bit of \(D\). A negative even-valuation site would hence
require an actual **cross-packet** collision with both packet
valuations odd, not simply two contacts internally in one
packet. The basic low census by itself does not exclude it.

### Complete all-prime collision cut at 6889

The full projected calculation uses the actual upper relative
channel followed by the three-coefficient terminal contraction.
Let \(W,J\) be the lower norm and first jet and \(V,K\) the
upper ones. The exact GCDs are
\[
       \gcd(W,J)=\gcd(V,K)=\gcd(W,V)=1.
\]
Therefore **there is no tame collision prime anywhere**: each
packet has at most one vanishing geometric critical value at
any tame prime, and the two packet supports are disjoint.
At the degree prime the weight is a unit. Equivalently in the
Hankel description of #693, modulo \(q\) the full cyclic forms
on \(\mathbf F_q[X]/(X-1)^n\) have radicals those of
multiplication by \((1-X)^k\), of dimension \(k=1,2\).
The highest-degree radical direction lies outside the
degree-at-most-\(n-2\) restriction, so this restriction plus
the full radical is the whole space. The restricted radicals
have dimensions 0 and 1, not collision rank. Thus the complete
odd collision support for both forms is empty, so the pair of
products on it is **\((+1,+1)\), not \((-1,+1)\)**.
This excludes the requested simultaneous scenario over every
collision prime of this actual degree, but not at arbitrary
degree.

Exact bit lengths and positive-integer digests (absolute values
for jets, unsigned big endian):

| value | bit length | SHA-256 |
| --- | ---: | --- |
| \(W\) | 816773 | `3fee2882f6fb2a36b2c42798ec9c5710c3ff7982806a005a04e04db90b5b0e9d` |
| \(J\) | 806819 | `087d1913f45f3182169344f61e14da136191012e062086e987422a967e73558c` |
| \(V\) | 67792354 | `b2c831c0653e13d13081aac91707ab19b24f27de64f4842ad918d80a66cfaba6` |
| \(K\) | 67782406 | `3805b65e46f18474738176661a13d98903db65524d2433504236c048578bb54b` |

Independent direct evaluations at 68891, 358229 and 482231
reproduce both actual norm-and-jet pairs by multiplying the
original harmonic values at all split roots or differentiating
the small products. The relative checkpoint SHA-256 is
`1dbf3483150f8b1137c63543c5ea3a82b3b94a152b6af4c0b71329fd17519c30`;
on the tested worker, the relative channel took about 678 s
and the terminal projection about 284 s. This is exact
Python/FLINT arithmetic; the large cut itself is not claimed
as a Lean certificate.

### Private primes at both conductors above \(10^{10}\)

Since the all-prime cut has no collisions, every prime divisor
of the lower and upper norms is fully split at its respective
conductor. A complete progression-product gcd through \(10^{10}\)
uses 5,548,780 primes for conductor 83 and 66,973 for conductor
6889. After removing the full low-prime powers, the lower and
upper cofactors are both nonsquares. The only removed primes
are 167, 997 and 2657 (lower), and 978239 (upper), each to
exponent one. Therefore there are **two distinct private
rational odd-valuation primes above \(10^{10}\)**, one per packet,
in addition to those four identified primes. The two cofactor
swap Jacobi signs are both positive; a negative swapped
signature is not claimed for either unnamed prime.

The prime 978239 also has a direct exact certificate independent
of the large resultants. The full stationary gcd is \(X-469002\)
modulo 978239. The root has exact order 6889 (its 83rd power is
321875), and evaluating the actual harmonic polynomial at its
torsion lift modulo \(978239^2\) gives divided digit 803435.
Its full rational valuation is one.

Use `--full --bound 10000000000 --emit packet-pencils.bin`
in the replay for the full cut, with e.g.
`YAMAMURA_JET_BLOCK_BYTES=125829120` on a machine with ample RAM.
The emitted pencils also permit `--pencils packet-pencils.bin`
to repeat the long progression-product audit without rebuilding
the upper channel. The square checks and counts are integer
computations on the two actual cofactors, not density heuristics.

## Replay

Run `python3 Yamamura/Research/check_quadratic_terminal_collision_cut.py`
with Python-FLINT and the pinned
[relative-channel helper](https://github.com/porarrirr/yamamura-conjecture/blob/ff88c4d61935246ae023278fcbeb65d603c02b2c/Yamamura/Research/check_q79_relative_base.py)
on the Python path. The small checks compare 24 independent
terminal products, two actual split packet orientations,
and exact CRT content with prescribed depths.
Lean checks the two area identities, split coordinate
tests and the integer min/valuation parity identities.
Number-field, Hilbert and exact large-integer computations
are written arguments or Python replays, not Lean formalizations.
Fixed target, result, graph and verifier unchanged.
