# Exterior-power sieve for the relatively split mixed sector

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7654466518).
At \(n=q^2\) with \(q\) odd prime, a **mixed contact**
means an odd prime hitting both the lower conductor \(q\)
and the upper conductor \(q^2\), without making any
assumption on their valuation depths. This proves:
there are no mixed contacts below degree in the first
**14** leading prime-power bands, uniformly for all \(q\).
More generally every mixed contact must obey a
factorization-free exterior-power gcd sieve; in
particular the number of eliminated initial bands grows
unboundedly with \(q\). This constrains but does not
eliminate relatively split overlaps.

## Two disjoint norm-one orbits, not one reciprocal pair

Take odd \(p\le q^2\), \(p\ne q\), let
\(\nu=\lfloor\log_p(q^2)\rfloor\) and
\(b=\lfloor q^2/p^\nu\rfloor<p\). Nonzero stationary
contacts are detected by
\[
                       H_b(X)=\sum_{j=1}^bX^{j-1}/j
\]
after raising the roots to a power of Frobenius; their
orders are unchanged. By the relative Frobenius
restriction of [#305](https://github.com/porarrirr/yamamura-conjecture/pull/305)
and [#811](https://github.com/porarrirr/yamamura-conjecture/pull/811),
at any upper contact both packets have residue degree
\(f=\operatorname{ord}_{q}(p)=\operatorname{ord}_{q^2}(p)\).
For an odd \(p<q^2\) we cannot have \(f=1,2\):
the only such residue representatives modulo \(q^2\)
are \(1\) and \(q^2-1\), neither an odd prime.
Thus a mixed contact gives two disjoint \(f\)-root
orbits in \(H_b\), \(f\ge3\).
For each orbit of order \(q\) or \(q^2\), its root
product is 1, since
\(q^a\mid p^f-1\) and \(p-1\) is coprime to \(q\),
hence \(q^a\mid1+p+\cdots+p^{f-1}\).
Its union with the other orbit also has product 1.
This treats all equal-degree Frobenius orbits, including
ones not containing reciprocal pairs; it is different
from the inert reciprocal-pair sieve of
[#809](https://github.com/porarrirr/yamamura-conjecture/pull/809).

In the minimum band \(b=2f+1\), the whole monic
polynomial would have constant 1, since both monic
irreducible factors have constant \((-1)^f\). But the
monic constant of \(H_b\) is \(b\ne1\bmod p\).
So \(b\ge2f+2\) is necessary. At \(b=2f+2\), the
remaining linear factor must have root \(-b\).
Both observations agree with the more general sieve below.

## Exact sparse compressed exterior determinant

Let \(P_b=L_bH_b=\sum_{i=0}^m a_i X^i\) over
\(\mathbb Z\), \(m=b-1\), \(\ell=a_m\), and \(C\)
the companion of \(P_b/\ell\) with coordinates
\(e_0,\ldots,e_{m-1}\), so that \(\ell C e_i=\ell e_{i+1}\)
for \(i<m-1\), and
\(\ell C e_{m-1}=-\sum_{i=0}^{m-1}a_i e_i\).
For any \(1\le k\le m\), an orbit subset with product 1
gives eigenvalue \(\ell^k\) of the \(k\)-th exterior
power of \(\ell C\) modulo \(p\).
This is valid with repeated roots by triangularization
over the algebraic closure; the two actual orbits are
sets of distinct roots.

Compute the determinant of
\(\ell^k I-\bigwedge^k(\ell C)\) using only the terminal
subsets (containing \(m-1\)). For a nonterminal subset
\(S\) its column is \(\ell^k(e_S-e_{S+1})\), where
\(S+1\) shifts all indices by one. Since \(p>b\) and
\(\ell\) is a \(p\)-unit, eliminate these columns
by identifying each row basis vector with its
terminal shift. There are no cycles; the eliminated
directions are independent. In each remaining column
divide by \(\ell^{k-1}\). In this compressed integer
matrix the diagonal term is \(\ell\); the remaining
terms are the \(\pm a_i\) obtained in the last column
of the companion, with the usual wedge insertion signs
and terminal shift of the resulting basis subset.
Call the absolute determinant \(D_{b,k}\). The
compressed determinant has dimension
\(\binom{b-2}{k-1}\). In characteristic zero all complex
roots of \(H_b\) have modulus \(>1\), as follows
from the strictly decreasing coefficients and the
triangle inequality applied to \((1-X)H_b(X)\).
Thus no \(k\)-subset product equals 1, and these
determinants are nonzero. The checker tests the
compressed/full determinant identity exactly on
small polynomials as an independent implementation check.

Consequently every below-degree mixed contact obeys
\[
                   p\ \big|\ \gcd(D_{b,f},D_{b,2f}).
                   \tag{1}
\]
The first term comes from either norm-one orbit; the
second comes from their disjoint union.
Equation (1) is a small-band rational-prime sieve,
independent of \(q\) or the valuation depth.

## Uniform exclusion, finite certificate, and growth

The exact compressed gcd calculations for \(7\le b\le14\)
remove factors at most \(b\), because \(p>b\).
The only surviving candidates \((b,f,p)\) are:
\[
 (8,3,13),\ (10,3,11),\ (10,4,11),\
 (12,3,13),(12,3,17),(12,4,13),(12,4,19),(12,5,13),\
 (14,4,41),(14,6,17).
\]
The checker factors \(p^f-1\) at these few primes and
tests \(q^2\mid p^f-1\), \(\operatorname{ord}_q(p)=f\)
and \(p\le q^2\). The only arithmetic survivor before
checking the band is \((b,f,p,q)=(14,4,41,29)\).
Its actual band at \(29^2\) is 20, not 14, so no candidate
remains. Bands below 7 already fail the two-orbit degree
budget. This proves the all-\(q\) fourteen-band assertion;
it is not an empirical range of input degrees.

It also gives an unbounded band exclusion without
ever factoring a large determinant. Each compressed
column has \(\ell_1\)-norm at most \((b+1)L_b\le2^{5b}\)
(the bound \(L_b\le4^{2b}\) follows by binomial doubling,
as in #809). Therefore \(D_{b,f}\le2^{5b2^{b-2}}\).
As \(p^f-1\) is a positive multiple of \(q^2\),
(1) implies the loose but explicit necessary inequality
\[
                        \log_2 q < 5b^2\,2^b .
\]
In particular, for every fixed \(\epsilon>0\), all bands
\(b\le(1-\epsilon)\log_2\log_2 q\) are free of mixed
contacts once \(q\) is sufficiently large.
No assumption about distribution of primes or GRH is used.
Above-degree fully split sites, and below-degree bands
outside these bounds, remain open.

Replay `python3 Yamamura/Research/check_split_mixed_exterior_band.py`
with FLINT/SymPy. Lean proves the coprime exponent norm-one
kernel and the minimal-band constant obstruction; the exterior
power and arithmetic links are proved in the written argument.
Target and proof graph are unchanged.

## Rank and multi-orbit refinement

The determinant tests can also keep multiplicity.
If \(t\) disjoint \(f\)-orbits all have product one,
then for each \(k\le t\) the unions of \(k\) of those
orbits provide \(\binom{t}{k}\) independent eigenvectors
with eigenvalue \(\ell^{kf}\). Indeed one may choose an
independent eigenvector for each of their distinct roots
in the companion module over an algebraic closure;
the wedge products of different subsets of those basis
vectors are independent. Other repeated roots of the
polynomial do not affect this argument. Removing the
nonterminal columns preserves nullity, and scaling by
a \(p\)-unit preserves nullity. Thus the compressed
matrix at \(kf\) has nullity at least \(\binom tk\)
modulo \(p\). Its integer determinant is divisible by
\(p^{\binom tk}\), by choosing a mod-\(p\) independent
basis and lifting the basis change to \(\mathbb Z_p\),
where at least that many columns of the matrix are
multiples of \(p\). In particular a mixed contact needs
\(p^2\mid D_{b,f}\), as well as \(p\mid D_{b,2f}\).
The proof of the fourteen-band exclusion intentionally
uses only the weaker gcd condition (1).

## Stronger consequences for all contacts in the same range

The argument with two disjoint \(f\)-orbits does not
require that they come from different packets. If
there is one upper contact, the order condition
\(q^2\mid p^f-1\) is already available, and a second
orbit in *either* packet imposes exactly the same
sieve (1). Hence at any below-degree upper-supported
prime in bands \(b\le14\), the upper orbit is the
**only** orbit in both packets. This makes any such
contact of odd residue degree and odd depth an
independent rational witness.

The one-orbit necessary condition \(p\mid D_{b,f}\)
already gives the same growing bound
\(\log_2 q<5b^2 2^b\) for the existence of **any**
below-degree upper contact, not just mixed ones.
In bands 1–7 the one-orbit determinant factorization
is small enough to give complete exclusion uniformly:
the only numerical candidate is \((b,f,p,q)=(6,4,7,5)\),
but its actual band is 3, not 6. This is separate from
the larger 14-band collision/isolation result.

Combining the isolation with the **even-orbit** screen
of [#809](https://github.com/porarrirr/yamamura-conjecture/pull/809)
gives a direct statement about the square-case signs.
That screen checked all even Frobenius contact orbits
of odd \(q\)-power order, not just primes inert in the
quadratic subfield: any even cyclic Frobenius subgroup
contains inversion. In bands \(b\le10\) and \(q\ge5\)
its only even-degree candidate at a reciprocal pair
was \(b=6,p=19,q=5\), with root order 5, not 25.
This is not in its actual band at \(n=q^2=25\) either.
For \(q=3,n=9\) the tame primes below degree have band 1.
Thus whenever the upper packet actually contributes
at \(b\le10\), there is exactly one contact orbit and
its residue degree is odd. A locally square determinant
then requires **even** contact depth. The regular part
has only unit orthogonal weights and the contact block
has even depth; the two ordered odd-prime Hasse signs
are consequently both trivial (the derivative twist
\(1-X\) is a unit on the whole tame cyclotomic algebra).
So these upper-supported below-degree primes cannot
supply either negative sign in the simultaneous square
scenario. This is a local isolation implication, not
a claim that the remaining bands or the lower-only
sectors cannot supply the global signs.
