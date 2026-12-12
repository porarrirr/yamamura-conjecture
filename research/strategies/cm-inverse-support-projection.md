# A compact CM projection for even residue-degree support

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7645538454),
[#671](https://github.com/porarrirr/yamamura-conjecture/pull/671),
[#674](https://github.com/porarrirr/yamamura-conjecture/pull/674),
[#686](https://github.com/porarrirr/yamamura-conjecture/pull/686),
[#717](https://github.com/porarrirr/yamamura-conjecture/pull/717),
[#721](https://github.com/porarrirr/yamamura-conjecture/pull/721).
Exploration, no endpoint, route, or verification changes.

For odd prime q and a conductor q^j, let K be its cyclotomic
field, A the L-cleared actual harmonic value at its primitive root,
and E the fixed field of the odd-order subgroup of Gal(K/Q).
It is a CM field of degree d=2^v₂(q−1), including the quadratic
imaginary case d=2. Set alpha=N_(K/E)(A). The compositum or full
resultant need not be built to test even-order support.

If a prime ideal over p≠q divides A and the residue order of p in
K is even, the Frobenius subgroup in E contains its unique involution
(complex conjugation). Thus at the descended place alpha and
conj(alpha) both vanish. In particular p divides the explicit
rational gcd

    gcd(N_E(alpha), N_E(alpha+conj(alpha)), N_E(alpha−conj(alpha))).

This is a sufficient support cut, not a characterization: different
places over the same rational prime can cause extraneous gcd factors.
The projected involution is nontrivial at this maximal 2-power
layer; it becomes trivial after descending to any smaller 2-power
layer. For instance the real quadratic norm in #717 cannot by
itself see the paired inversion contact when q=113; the degree-16
CM quotient can retain it.

In d=2 write alpha=a+b omega in the integral quadratic basis.
At an unramified odd prime, simultaneous vanishing of alpha and
its conjugate at the same place forces b(omega−bar omega)=0.
The difference is a unit at p≠q, so p divides both integer
coordinates. Equivalently an inert residue field norm vanishes
only at the zero vector. Hence content 1 excludes all even
residue-degree support in the full layer. The Lean lemmas check
the quadratic residue norm and the inverse involution; the
field/ideal linkage is the written argument above.

### A half-sized exact cap

Let sigma generate Gal(E/Q) and m=d/2. Put
T=product_(0<=i<m) sigma^i(alpha+bar alpha) and
J=product_(0<=i<m) sigma^i(alpha−bar alpha).
Because sigma^m is conjugation, sigma fixes T and sends J to −J.
So T is rational integral, while J=c sqrt(q*) has integer c in
the quadratic subfield. At any common zero of alpha and bar alpha
above p≠q, both T and J vanish. Thus gcd(T,c), with 2 and q
ignored since the actual norm is a unit there, is a sufficient
cap. This uses only half-sized products and avoids computing
the full norm. At 113 lower cap 1 is obtained by both algorithms
(the half-sized check took 5.77 s in the concurrent benchmark).
In a Gaussian-period basis the cap can instead be finished in d
coordinates. If C_i are the cosets of the odd subgroup, the
coefficient of period C_k in eta_i eta_j is the number of pairs
(a,b) in C_i×C_j summing to one representative of C_k, minus
the number summing to zero (because the periods sum to −1).
The generator rotates the basis. At 113 the independent period
computation gives cap 1 in 3.11 s. The bare coefficients for the final quadratic projection can
also be recovered from only three cyclic convolution diagonals;
reduction modulo Phi_q subtracts one common offset and so does
not change the two coordinate differences.

## Exact lower anchors

At q=41,113 the actual lower projections in degrees 8,16 give
the three-integer gcd equal to 1. The latter eliminates **all** even
lower residue orders at 113², not just an odd-valuation subset.
The parent lower norm was compared to the exact ordinary
cyclotomic resultant.

The existing #674/#717 odd-subgroup moment idea complements this.
When the odd group order l of q−1 is prime, an order divisible
by l forces simultaneous vanishing of two same-place traces of
A and z A over that subgroup in E. Their rational norm gcd
therefore bounds that sector. Direct q=113 gives gcd 1 for l=7;
together the two tests show **every prime of the lower norm at
113² splits completely at conductor 113**. A common prime of
the lower and upper norms at this degree must then split fully
at 113², by the no-order-jump bound of #660. Since q is not 3, the first progression k=2 gives a composite
2q²+1, so a common prime is at least 4q²+1. This is a condition
on all positive common valuations, not a claim that such a
prime exists or that the upper odd sector is empty.

At 233² the degree-8 CM period/half cap is 1 (120.97 s).
The slower full computation at that degree exited 137 and is not
used. Its two lower order-29 moment norms have gcd 64, which
excludes all odd primes in that order sector. Therefore *all*
lower prime divisors at 233² split at conductor 233 as well;
any inter-layer common prime is fully split at 233² and at least
4·233²+1. Here 233² lies in an upper Q3 sub-band, so a hypothetical
even-order imbalance from the #722 criterion could only come from
the upper factor; it cannot be combined with any lower contact.
The independent below-degree scan of the marked even sector
(14 eligible gcds at q=233, 3 at q=113) has no contact, so such
a 233² square-case prime must also be above the degree. The
marked odd-order sector is separate and is not ruled out.

## Upper content by exact carry

To obtain the actual upper quadratic coordinates, work integrally,
not just modulo the lower norm as in #721. The q-kernel norm
is the product of two Galois segments of lengths (q−1)/2 and
(q+1)/2. In the last product only terms with complementary rows
modulo q survive in the relatively invariant coefficient row.
Row 0 multiplies directly; every other pair contributes with
one carry in Y=X^q. This is the #671 shortcut combined with
shorter blocks in the two internal convolution stages and the
small subsequent quadratic projection. Verify the final norm
against five independent full finite-field resultants; the small
cases also use a direct exact upper resultant.

Replay `python3 Yamamura/Research/check_exact_upper_primitive.py`
and the optional arguments `83`, `--lower-even --block 64 41 113`,
`--lower-even --period --block 128 41 113 233`,
`--lower-odd --block 64 83 113 233`. Python 3.12/FLINT 0.9/SymPy
1.14. The final mathematical step remains to bound the actual
same-place paired support uniformly, especially in the completely
split sector which the CM projection cannot exclude.
