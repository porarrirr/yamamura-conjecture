# Strip the two same-layer scalars before testing the two alignments

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1)
([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7644925247)),
[#719](https://github.com/porarrirr/yamamura-conjecture/pull/719),
[#720](https://github.com/porarrirr/yamamura-conjecture/pull/720).
Exploration; no target, route or verifier change.

## Exact content decomposition

Use the notation of #719 for the two actual values projected to the
quadratic subfield, alpha and beta. Divide each by its positive integral
content and denote the primitive values by alpha₀ and beta₀. Let H
be the product of the two contents. Let S be the ideal index of
(alpha₀)+(beta₀), and T that of (alpha₀)+(conjugate(beta₀)).

The indices S,T are coprime. In fact at a split prime each primitive
value has at most one positive branch, so any overlap is either same
label or opposite label, not both. At an inert prime primitive values
are units, and at the ramified q they are units for the actual inputs.
The proved identities are

    content(alpha beta) = H T,
    content(conjugate(alpha) beta) = H S.

For example if a,b,c,d are the original branch valuations, subtract
min(a,b) and min(c,d) first. If only the two opposite primitive
branches are occupied, their shared scalar valuation is precisely the
minimum of the two residual depths; if they occupy the same branch,
the direct product has no further scalar content. Reflection interchanges
these cases. The Lean module checks the general identities on integer
valuations and the disjointness.

There is a residual-square criterion for the actual harmonic input:
divide the two primitive rational norms by S T. The resulting integers
have coprime support and their product equals the original rational norm
product divided by the square (H S T)^2. Indeed, at each split p the
primitive rational exponent in each layer is its unique positive
depth, and exactly their minimum is removed by S T. The ramified q
and inert primes contribute nothing. Hence the original quotient has
squareclass 1 iff both residuals are squares. This is a test on the
actual coefficients, not a claim that one residual must be nonsquare.

In particular, for strict Q3 q=17 mod24, the square hypothesis implies
HS=HT=5 mod8 by #717/#719. If H is not 5 mod8, **both disjoint
primitive alignments must carry nontrivial squareclass**. Under the
square hypothesis their odd exponent primes are exactly shared odd
layer primes, since the two input depths have equal parity and the
minimum retains it. Thus there must be distinct shared odd primes
of the two alignments when H is not 5 mod8. Conversely
both alignments can be empty if H supplies the condition; a proof
based on their emptiness must not silently discard the same-layer
scalar content. The independent exact overlap algorithm below tests
raw (unstripped) ideals; when their overlap vanishes it excludes
primitive overlap as well. A residue beta modulo W_1 cannot in general
recover its full primitive content, and the script makes no such claim.

## An exact limitation even with both primitive alignments fixed

At q=41 in Q(sqrt(41)), set

    a=2051+10 sqrt(41), b=8611+98 sqrt(41), c=2953+176 sqrt(41).
    alpha=a conj(b)c², beta=ab.

The three norms 4202501, 73755557, 7450193 are distinct primes,
each 1 modulo 1681 (fully split in both conductors). Both primitive
inputs have content 1. S is the first prime (same-label), T the
second (opposite-label), both 5 mod8. The third prime supplies a
depth-two branch difference in both orientations without any upper
contact. The two rational norms are nonsquares with identical
squareclass, and the products in the two orientations explicitly
equal 73755557(ac)² and 4202501(b conj(c))². Their norm is 1 mod16.
The dyadic branch values of alpha and beta are (5,5) and (1,1).
Thus the branch defect, two distinct alignments, scalar congruences
and splitting requirements coexist in a square model. These are
not actual harmonic values (the actual 41² pair is coprime by
#719), and no Hasse constraints of #720 are claimed for this model.

## Capped-memory exact all-prime test

As in #719, reduce the upper relative norm modulo the exact lower norm
W_1. At q² use the basis degrees below d=q²−q. For input product
coefficients reduce first modulo X^(q²)−1, then subtract the final
q-coordinate from each coefficient in its residue class mod q.
Splitting the two inputs into blocks produces exactly the same
linear convolution and folding, while bounding the size of each
polynomial multiplication. Centered modular representatives are
chosen throughout. No list of candidate rational primes and no
factorization of W_1 is required. An optional carry-only last product
uses the row projection of #671: row i times row -i contributes
to row zero with one carry Y if i is nonzero. Small exact resultant
controls check both implementations.

At the actual 83² degree the exact all-prime gcd is **1**,
and both ideal overlaps are also 1. The previously killed #719
case completed with block size 2048 in 504.91 seconds, peak
6522692 KiB (6.22 GiB), using the full blocked product. This
excludes cross-layer cancellation at all rational primes, including
those larger than any cutoff. The lower norm has 816773 bits,
content 1, and residue 3
modulo 5. In fact the leading 5-adic harmonic band has length 2.
Writing n=83², multiplication of x(1+x/2) over the critical roots
uses the geometric products (2^83+1)/(3·2^82) and the complementary
factor. Before the rational clearing scale, these are 2 and 3
modulo 5. Thus both norm factors are nonsquares, but their product
is a unit square at 5: this simple local detector cannot distinguish
the two global squareclasses. Use the global overlap computation
rather than treating the individual nonresidues as independent.
The direct finite-field resultant check of the L-cleared factors gives
residues (3,2).

The additional cutoff replay, using the upper order-41 exclusion of
[#674](https://github.com/porarrirr/yamamura-conjecture/pull/674),
identifies the only eligible lower support through 47,458,321 as
167, 997 and 2657, all of depth one. The exact residual lower norm is
nonsquare. There are 424 fully split upper candidate primes through
that cutoff, and the only contact is 978239, with root 469002 and depth
one (digit 803435). Upper even residue degrees do not affect parity.
That prime is 4 mod 5, so after its removal the upper residual remains
a nonresidue mod 5. This replays a subset of #687's cutoff result by a
different arithmetic path. In combination with the all-prime gcd,
it now proves two distinct private primes of odd full-discriminant
valuation above 47,458,321, one from each layer. The already replayed
independent parity rows beyond 10^10 in
[#687](https://github.com/porarrirr/yamamura-conjecture/pull/687)
likewise imply **two private odd full valuations beyond 10^10**
when combined with the new all-prime gcd. This last threshold uses
that earlier computation rather than a new scan through 10^10.

Replay with Python 3.12, python-flint 0.9 and SymPy 1.14:
`python3 Yamamura/Research/check_blocked_primitive_overlap.py`,
and `python3 Yamamura/Research/check_blocked_primitive_overlap.py --block 2048 --cut83 83`.
Lean verifies the valuation identities, not the number-field linkage
or the numerical resultant. Open: an actual coefficient-dependent
obstruction that rules out both primitive overlap alignments together
with the same-layer content for arbitrary prescribed Q3 odd squares.
