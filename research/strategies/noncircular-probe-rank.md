# Two independent probes force two genuinely split sites at 113²

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7647568732);
refs #693, #725, #730, #731, #733. Mathematical exploration on target.
No target, route, status, graph or verifier changes.

## Result

For the actual n=113² harmonic polynomial there are at least **two**
new rational primes p>n, distinct from 8878411 and fully split at
conductor 113, at which a real branch of at least one of the two
harmonic factors has odd valuation and pairs nontrivially with one
of two explicit probes. This is not a count of merely eligible primes.
The argument does not search for the unknown primes. At least one
new contributor has a nonzero lower valuation word and hence lies
above 10^9 by the exact #730 lower-support sieve. At least one
contributor has a nonzero upper valuation word and splits fully at
113². These last two properties need not belong to the same prime.

If no such new prime is a full odd-discriminant witness, then all
the contributors split at 113². If there are exactly two new
contributors, their relative depth vectors, and separately their
two-probe angular vectors, are independent at both primitive
degree-three factors modulo 2 (indeed with the full filtration to
order eight). In particular, if both have odd lower depth and just
one odd upper real branch, those two upper labels, measured relative
to the singleton lower root at each prime, cannot be congruent
modulo seven. This does not rule out two different sparse shared
contacts with locally square discriminant, or settle the pair of
global Hasse signs for arbitrary degrees.

The earlier #730 rank concerns rational packet parity and need not
give two primes fully split at 113 with geometric marks. The #731
single common circular probe gives only one projected row: the
second independent source here is a genuine noncircular S-unit.
The #733 sample remains a valid exact exclusion of the silent
upper sector, but the actual system now provably has at least two
new projected sites when both probes are used.

## Two global equations, not two variants of a circular unit

Let q=113, K=Q(zeta_q), and E=K^+, with real generator sigma
induced by exponent 3 and cyclic order 56. Let A=L F_(q²);
write a for the norm to E of A(zeta_q), and b for the norm to E
of A(zeta_(q²)). Both are totally positive. Use
the circular probe e=zeta_q^(-(q+1)/2)(1+zeta_q), and the new probe

    t = 3 - zeta_q - zeta_q^(-1).

The latter is totally positive. Its **entire norm** to Q is the
single prime P=412670427844921037470771. Indeed let lambda+lambda^-1=3
with lambda>1, so C_i=lambda^i+lambda^-i satisfies C_0=2,
C_1=3, C_(i+2)=3 C_(i+1)-C_i. The product of 3-x-x^-1
over all q-th roots x is C_q-2, by factoring the quadratic
x²-3x+1; the x=1 term is one. Pairing x and x^-1 gives
Norm(t)^2=C_q-2=P², and the norm is positive. The exact check
uses the factorization of P−1 and the order certificate with
base 2 (integer trial divisors of the small factors), not just
a probable-prime test.

For each (a or b, e or t) take the full word of local Hilbert bits
against all sigma-translates of the probe, summed over the places
above each rational prime p. Each word sums to zero globally
by quadratic Hilbert reciprocity. Work modulo T^56−1 with
the filter D=1+T^8. As in #731, both real harmonic norms
have zero dyadic first jet, and both probes are dyadic units:
3-z-z^-1 could vanish modulo 2 only at an order-three root.
Thus the dyadic terms are zero. The infinite and q terms vanish
by positivity and units (at q both harmonic norms are units and
3−2=1). Away from P the probes are units. At even residue order
in K, real valuations are even by the unramified degree-two norm.
At odd residue order other than 1, the unique nontrivial subgroup
has order 7 and its period is killed by D. All remaining
nonauxiliary terms split fully at q. We explicitly evaluate P,
which also splits at q but is not a contact.

At a fully split rational prime p outside P write v_a, v_b for
the parity words of the valuations and u_e,u_t for the unit
characters. The two-by-two matrix of local words is

    D [v_a(T^-1), v_b(T^-1)]^transpose [u_e(T), u_t(T)],

an outer product. Multiplying or translating the same collection
of circular units would only multiply a column by a fixed
polynomial; this is why the new probe needs an odd auxiliary
prime. The primary quotient is S=F2[T]/Phi_7^8. The filter is a
unit in S and kills the complementary (T+1)^8 part. All word
orientation signs are fixed by taking (a,sigma^k(t)) and labeling
the place where t vanishes as 0.

## Exact known contributions

At the only fully split lower prime below degree, 227, the joint
critical gcd is a single order-113 root 136; the normalized
pF lift digit is 105 (the L-cleared digit in #730 is a different
normalization). The other known prime 8878411 has the single
order-113 root 7201161 and F lift digit 3178407. The complete
below-degree split screen, both depths, both unit probes and the
full critical gcd at 8878411 are checked separately. The upper
norm is a unit at both. Their filtered total first row is
(0xca8581987ca18b, 0x274d3ccddf7236) and their second row is zero.

At P, the only real prime at which t has positive depth has depth
one. At its label 0, y=285148252564859926380549 is a primitive
qth root and satisfies y+y^-1=3 mod P. All 112 lower harmonic
values and all 112 upper relative norms are nonzero: for the
upper norm evaluate Res(X^q-r,F(X) mod (X^q-r)) at each lower
root r. Three independent full polynomial reductions verify the
short row reduction. Group opposite labels to get real
angular characters. Because the probe has valuation one only at
label 0, its k-shifted Hilbert bit is the angular character at
label -k; the circular-probe column is zero at P. The filtered
auxiliary second column is (0x95534b8d8ce569,0x2b05b3d33d0f7c).

Thus the sum of all other matrices is, in S,

    [ 0xca8581987ca18b   0xb21e774053975f ]
    [ 0x00000000000000   0x2b05b3d33d0f7c ].

Both diagonal entries are units, checked by exact gcd with
Phi_7^8. Over either primitive field, one outer product has
determinant zero, forcing at least two new contributing primes.
The nonzero first and second rows also force the separate
lower and upper assertions. If a new split-at-q place does not
lift to split-at-q², there is no upper contact for p>n by the
binomial-row bound of #725; then any nonzero contribution must
have odd lower depth at the unique lower root (#730), hence
gives odd full discriminant valuation. This proves the conditional
full-splitting assertion if there is no new witness.

For exactly two sites, the determinant of their matrix sum is the
product of the determinant of their two column depth vectors and
the determinant of their two row probe vectors. Since the product
is a unit in S, both determinants are units. If both lower
depths are odd, normalize by their lower monomials; if each
upper has just one real odd label the depth determinant becomes
the difference of their relative upper monomials. Its reduction
modulo Phi_7 is zero when the two relative labels agree modulo 7,
which is prohibited. More generally the normalized difference
must be a unit modulo both cubic factors, irrespective of the
number of upper odd branches.

## Verification and next step

    python3 Yamamura/Research/check_noncircular_probe_rank.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Python 3.12, FLINT 0.9, SymPy 1.14. The Lean module checks the rank
one and rank two determinant algebra, not the arithmetic at P or
the number-field reciprocity argument. The next obligation is not
to append translated circular units. Use the actual upper harmonic
roots to constrain the allowed different relative parity vectors
or find another invariant nonlinear in the two packets. Two
actual split primes can in principle still have different sparse
relative labels and independently cancelling rational valuations.
