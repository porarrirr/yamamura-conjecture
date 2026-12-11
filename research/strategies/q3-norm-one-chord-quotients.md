# Norm-one chord quotients at the above-degree edge

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7629937943)),
#64, #481, #609, #616, #653, #667. Mathematical research / exploration.
The fixed target, result, proof graph, tooling and workflow are unchanged.

Let n>1 be odd and p=kn−1 be an odd prime above n. Let
F_n(X)=1+sum(X^j/j, j=1..n). All nonidentity critical roots
x with x^n=1 occur in inverse Frobenius pairs over F_p. Thus
their local rational valuations are even, and the target here is
the **actual normalized angular unit**, not an odd valuation.
This is the complementary edge to the p=kn+1 filter of #64/#667,
and differs from the root-edge p=2q±1 at degree q² in #609.

## Real chord identity (every even k)

Work in the unramified quadratic algebra over Z_p. Write y for a
Teichmüller k-th root of x, so y^(p+1)=1 and sigma(y)=1/y. Put
z=1−y, a=z sigma(z)=2−y−y^(-1) and q_p(a)=(a^(p−1)−1)/p
mod p. Because x is nonidentity, y ≠ 1 and a is a unit. The
identity z/sigma(z)=−y implies that W=z^p/sigma(z) is exactly
fixed by sigma, W^2=a^(p−1), and W≡1 mod p. Thus W is the
signed half-power of the rational chord a which is 1 mod p, and
(W−1)/p≡q_p(a)/2 mod p. The elementary binomial expansion gives

    ell(y) := sum(y^i/i, i=1..p−1)
           = (sigma(z)−z^p)/p mod p
           = −(1−y^(-1)) q_p(a)/2 mod p.

Take the sum over the k different y; orthogonality of the
k-th roots of unity retains i=kj. The last input i=kn=p+1
is missing from the finite log; adding x^n/n=1/n is essential.
The exact first digit for every nonidentity critical root is

    F_n(x) = 1+k − (1/2) sum[(1−y^(-1)) q_p(2−y−y^(-1))] mod p.

The chord arguments here are actual Teichmüller traces, not arbitrary
integer representatives mod p.

## k=2: scalar norm and a trace-only sublinear candidate cut

Put u=y+y^(-1) mod p and let U be its Teichmüller trace over Z_p.
Take one u from each ± pair, characterized precisely by u²−4 a
quadratic nonresidue. None is zero: p=2n−1≡1 mod 4, so no order-four
root lies on the norm-one torus. The two quotient arguments are
a_−=2−U and a_+=2+U. Writing A=q_p(a_−), B=q_p(a_+),
S=3−(A+B)/2 and D=(A−B)/2 gives

    F_n(y²) = S + D/y;
    N(F_n(y²)) = S²+uSD+D²;
    F_n(y²)=0 mod p iff A=B=3.

The last equivalence uses y not in F_p, so 1,y^(-1) are independent.
There are precisely (n−1)/2 different inverse-pair rows; y and −y
give the same x, while inversion conjugates it. Polynomial trace
C_j(U) defined by C_j(y+y^(-1))=y^j+y^(-j) satisfies
C_p(X)≡X^p mod p, and C_p(U)=U. For any integer u lifting the residue,
the congruence C_p(U)≡C_p(u) mod p² follows from C_p'≡0 mod p
and U≡u mod p. More generally, applying C_p h−1 times to u
gives the exact lift mod p^h by the same one-digit contraction
(C_ab=C_a∘C_b). The binary recurrence computes C_j in O(log j)
scalar modular multiplications.

The **field trace** can be obtained without computing a lift:

    2 Tr(F_n(y²)) = 12 − G(u) mod p,
    G(u) = ((2−u)^p + (2+u)^p − 4)/p mod p.

Indeed weighted linear combination (2−U)A+(2+U)B is the displayed
sum of differences of powers, and replacing U by u in those powers
costs p²; the linear terms cancel. With t=(2−u)/4 mod p,

    G(u)=4(q_p(4)−ell(t)) mod p.

This follows by the same binomial expansion and by invariance of the
divided differences under changing the integral lift of t.
Every stationary row therefore lies in a single specified fibre
ell(t)=q_p(4)−3. More generally any prescribed field trace lies
in one such fibre. Lemma 4 of D. R. Heath-Brown,
[An estimate for Heilbronn's exponential sum](https://ora.ox.ac.uk/objects/uuid%3A455db511-6d3c-433c-b391-7b7dc22b723c)
bounds every fibre of this truncated logarithm over F_p by O(p^(2/3)).
It follows that **at most O(p^(2/3)) inverse-pair rows can be
stationary, uniformly in n**, and only these candidates can need
a lifted evaluation. A trace hit is not sufficient: both
scalar equations above must still hold.

## A second digit even when the leading values vanish

Let C(Y)=sum(H_(i−1)Y^i/i, i=1..p−1) mod p. At full precision p²,
the binomial weights are 1−p H_(i−1). With
E(a)=(W−1)/p mod p² (use the signed half-power mod p³), write

    F_n(y²) = J + p(C(y)+C(−y)) mod p²,
    J = 1+1/n − (1−1/y)E(a_−) − (1+1/y)E(a_+).

The exact shuffle identity
ell(Y)^2/2=C(Y)+Y^(2p)C(1/Y) modulo p follows by convolution:
below exponent p use 1/(i(j−i))=(1/i+1/(j−i))/j,
the coefficient at p is zero since sum(i^(−2))=0 for p≥5,
and the rest is the degree-2p reflection. As y^p=1/y mod p,
applying the identity at y and −y determines the weighted field
trace of the correction:

    Tr[y (C(y)+C(−y))] = y (ell(y)^2+ell(−y)^2)/2.

When A=B=3 this equals 9u/4. Hence the second weighted trace
of the actual stationary critical value is exactly

    Tr(y F_n(y²)/p)
     = [ U(1+1/n) − (U−2)E(a_−) − (U+2)E(a_+) ] / p
       + 9u/4  mod p.

A nonzero trace is sufficient for depth one; zero is inconclusive.
This projected correction is different from omitting the finite
dilogarithm at a split prime. It does not give both coordinates.
For the exact all-depth local class, use the trace lift of
x+x^(-1)=u²−2, Horner in the basis (1,x) of X²−Tr(x)X+1, and
divide both coordinates by their minimum depth before taking norms.
That basis is an unramified integral basis because x is nonrational
mod p. For a square n the factor n in the discriminant is a square,
and the sign is positive. At n=21,p=41 (not an odd-square degree),
the actual lone stationary pair u=14 gives exactly depth one,
weighted trace 5, pair unit 30, and full normalized discriminant
unit 11 after all pairs and the factor n are multiplied.
The nonzero weighted trace is independently checked from both
scalar chords and full unfiltered quadratic Horner.

## Actual edge counterexamples and five infinite witness families

The exact sweep covers all 11 strict Q3 odd squares with root ≤271
for which p=2n−1 is prime. All rows are units in this finite scope;
seven full nonsquare and four full square. At n=59² and p=6961
the full discriminant residue 2349 is square. Independently the
actual leading-band resultant at p=19 is 3 mod19, nonsquare,
so this is a counterexample to an edge selector, not to Yamamura.

The same arithmetic gives a **different** result on the ramified
tower with square degree N=n p^(2b), b≥1. This is the nonsingular
case of the shallow transfer in #481, with five different seeds.
The leading reduction
of p^(2b)F_N(X) is the constant-free H_n(X^(p^(2b))), where
H_n=F_n−1. This follows because n<p and the only terms surviving
normalization have indices j p^(2b) with 1≤j≤n. All critical
roots reduce to the nonidentity n-th roots with multiplicity p^(2b),
plus the identity with multiplicity p^(2b)−1. Frobenius permutes
the n-th roots. If H_n(1) and the nonidentity packet are nonzero,
the unit character of the full rational discriminant at N
is the character of that constant-free packet. Indeed the
identity multiplicity is even, every other fibre multiplicity
is odd, and the rational scaling from the original polynomial
is a square. This implication is for the original constant-one
F_N, not a conjecture about an artificially shifted discriminant.

The following exact nonidentity constant-free packets, independently
computed again by a direct resultant, are all nonsquares:

| sqrt(n) | p | H_n(1) mod p | nonidentity packet mod p | One b with strict Q3 |
|---:|---:|---:|---:|---:|
| 59 | 6961 | 4253 | 3414 | 11 |
| 81 | 13121 | 1697 | 3942 | 3 |
| 157 | 49297 | 23861 | 30637 | 1 |
| 231 | 106721 | 24165 | 88876 | 5 |
| 237 | 112337 | 34844 | 4604 | 7 |

This proves nonsquareness at **every** N on each of the five
towers, including infinitely many strict Q3 members: the phase
log₂(n)+2b log₂(p) is dense mod 1 since p is odd prime.
For 157 and b=1 a strict Q3 member is 59901857057641.
In particular the prime 6961 fails at the original 59² but
works at every later tower degree. The calculation separately
checks H_n(1)=2−2q_p(2) via the ordinary half-harmonic identity.

## Verification and remaining obligation

Exact Python 3.12.16 / python-flint 0.9.0 / SymPy 1.14.0:
99,800 complete inverse-pair checks, independent full gcd and
complementary resultants, 866 edge gcds for all p≡1 mod4 up to
15000 (the p=41 positive control), 1,545 direct finite-log and
stride checks; about 14 s / 83 MiB. Lean checks reciprocal norm,
trace elimination, binary recurrence and shuffle algebra, and
the prime-square/base-versus-tower residue anchors. The local
field, analytic root count and ramified/recurrence links are
written proofs, not a kernel-checked verdict on Yamamura.

Replay:

    python3 Yamamura/Research/check_norm_one_chord_quotients.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Still open: for every fixed strict Q3 odd square, guarantee a full
nonsquare unit or odd valuation at some prime. In particular
2n−1 can be composite, and primality does not guarantee this probe
gives a nonsquare. A sublinear count of singular pairs is not a
character selection theorem.
