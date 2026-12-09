# Unbounded independent harmonic norm squareclasses in the hard dyadic band

Refs #1 (target/exploration), #4, #14, #63, #98, #109. Role: mathematical research. Candidate prose proof, not Lean-verified.

## New claims

For each K there exist K odd square integers m_i in the hard dyadic quarter
[3*2^j/2,7*2^j/4) (j may differ between seeds) such that the positive
integers B_m = Res(G_m,L_m H_m) have independent rational squareclasses.
Here G_m=1+X+...+X^(m-1), H_m=sum_(k=1)^m X^k/k = F_m-1,
and L_m=lcm(1,...,m). The selected B_m are nonzero. In fact one can
construct an increasing sequence with every finite subset independent.

Consequently, for such a fixed K-tuple, outside finitely many primes q,
the signs of B_(m_i) at q realize each of the 2^K sign vectors with
relative prime density 2^(-K). Whenever the i-th sign is negative,
disc(F_(m_i q^a)) is nonsquare for EVERY a>=1 (even a by unit character,
odd a by odd valuation). Thus for each J, a density-one set of primes q
has at least J distinct fixed-seed towers from this sequence certified
simultaneously for all positive exponents. More precisely the set of
primes admitting at least J seeds m_i<q with these certificates has
relative density one. This does not mean infinitely many seeds for a
fixed q or pointwise coverage of all square degrees.

Concrete independent hard-band seeds: 25,49,441,841. The prime 857
certifies every m*857^a for all four seeds and all a>=1. These include
four entire infinite square-degree towers at even exponents.
The single-seed density theorem is already #14; the new delta is
unbounded rank of the actual harmonic norms, simultaneous certificates,
and the explicit rank-four hard-band example, not a reproof of #14.

## Proof: build an independent sequence without factoring the norms

For distinct odd primes d define C_d=(2^(d^2)+1)/3. These are positive
integers congruent to 3 mod 8, hence nonsquare. For different d,d',
gcd(2^(d^2)+1,2^(d'^2)+1)=2^gcd(d^2,d'^2)+1=3, by the standard
odd-exponent Euclidean identity; hence gcd(C_d,C_d')=1.
Their squareclasses are independent because each has a prime of odd
valuation not in any other. This is the independent shift family of
#63, used here to build rank of a different family.

Suppose B_(m_1),...,B_(m_r) have been chosen and are independent.
The finite-dimensional span of these classes cannot contain all C_d.
Choose d with [C_d] outside that span. By quadratic reciprocity
(or multiquadratic Chebotarev), there is a reduced residue class
modulo a fixed positive integer M such that every prime p in it has
(B_(m_i)/p)=+1 for all i and (C_d/p)=-1. Explanation: the independent
positive rational squareclasses induce independent quadratic Dirichlet
characters on (Z/MZ)^*, for M divisible by their discriminants.
A non-surjective joint map into {+1,-1}^(r+1) would give a nontrivial
product character equal to 1, contradicting independence. Choose
a class mapping to (+1,...,+1,-1). All primes dividing the integers
in these symbols can be excluded. PNT in this fixed AP guarantees
primes arbitrarily large, even in any fixed relative interval at
sufficiently large scale.

Choose such a prime p>max(3,2d,m_1,...,m_r), sufficiently large, and set

    s=(3*p^2+2*d-3)/2,  m=s^2.

Since p is odd, p^2=1 mod 8, so s is an odd integer.
As p grows, m/p^4 tends to 9/4. Thus 2*p^4<=m<3*p^4 and
p^4<=m<p^5, p does not divide m (p>2d), and
s=d mod (p-1), since (p^2-1)/2 is a multiple of p-1.
Hence m=d^2 mod (p-1).

We can also force the hard dyadic quarter: take a fixed small epsilon>0
such that for all t in [1-epsilon,1+epsilon],
(13/8)*t^4 lies strictly between 3/2 and 7/4. For arbitrarily large j
use PNT in AP to choose p in that relative interval about
((13/8)*2^j/(9/4))^(1/4). The error m/p^4-9/4 tends to zero.
Thus m is in [3*2^j/2,7*2^j/4), and exceeds all previous seeds.

Over F_p, p^4 H_m reduces to X^(p^4)+X^(2*p^4)/2.
The p^4-power map permutes the nonidentity m-th roots of unity,
since p does not divide m. Their product is 1 (m odd). Therefore

    Res(G_m,p^4 H_m) = (2^m+1)/(3*2^(m-1)) mod p.

For the product formula, factor X from H_2 and multiply
(2+z)/2 over z^m=1, z!=1. The denominator 2^(m-1) is a square.
L_m/p^4 is a p-unit, and its power m-1 is a square as well.
Thus (B_m/p) = (C_d/p) = -1. In particular B_m is nonzero.
Any product of earlier B_(m_i), up to a rational square, has
character +1 at p. (All these integers and B_m are p-units, so
a rational square quotient would also be a unit.) This contradiction
proves the new class is outside the span. The induction is complete.

No assumption about the nonsquareness of disc(F_m) for all m was
used; only the explicit second-band construction. The use of H_m
instead of F_m is essential for the following ramified step.

## Simultaneous all-exponent transfer

Fix an odd square m and an odd prime q>m, with q not dividing
B_m L_m H_m(1). Write n=m q^a. The normalized q^a F_n is integral
at q and reduces to H_m(X)^(q^a), because precisely the terms
whose index is divisible by q^a survive modulo q, and a>=1.
In characteristic q,

    G_n=(X-1)^(q^a-1) G_m^(q^a).

By the monic resultant root product, including multiplicities,

    Res(G_n,q^a F_n)
      = Res(G_m,H_m)^(q^a) H_m(1)^(q^a-1) mod q.

One can equivalently use H_m(X^(q^a)) and Frobenius. All quantities
on the right are units by hypothesis. The discriminant identity
D_n=(-1)^(n(n-1)/2) n Res(G_n,F_n) gives
v_q(D_n)=a-a(n-1), odd iff a odd. If a even, n is an odd square,
the sign is positive, n/q^a=m is square, and q^a and q^a-1
are odd and even respectively. Since L_m^(m-1) is square,
the normalized unit character equals (B_m/q). Thus a negative
character works simultaneously for every a, not just a subsequence.

For fixed K, remove finitely many primes (including q<=max m_i and
divisors of the relevant B_m,L_m H_m(1)). Independence gives uniform
sign vectors by PNT in reduced residue classes of one common modulus.
The fraction of primes with fewer than J negative signs is
2^(-K) sum_(j=0)^(J-1) binomial(K,j), tending to zero for fixed J.
Taking K arbitrarily large proves the density-one statement, without
any growing-modulus estimate or interchanging infinite limits.
It remains a density statement, not an assertion about every q.

## Exact finite certificates

For m=25,49,441,841, all are odd squares in the third dyadic quarter.
For q>841 the rational harmonic H_m is q-integral. Computing
R=Res(G_m,H_m) mod q by Euclidean resultants and Y=H_m(1) mod q
gives the sign rows below. Every R,Y is nonzero in all four rows.

| q | 25 | 49 | 441 | 841 |
|---:|---:|---:|---:|---:|
|853|-|-|+|+|
|857|-|-|-|-|
|863|-|+|+|-|
|877|+|+|-|+|

Replacing minus by 1 gives a rank-four matrix over F_2; a square
relation would be orthogonal to all four rows. At q=857 the
(R,Y) pairs are (665,184),(448,617),(767,759),(682,274).
Euler's criterion certifies each negative sign, with trial division
certifying the primes. This proves the four full towers by the
preceding reduction, not by checking a finite range of exponents.

## Replay and next obligations

Python standard library, exact arithmetic: run
`python3 Yamamura/Research/check_harmonic_rank.py`.
Local replay passed: rank four, common prime 857, 95 shifted-square
congruence controls, nine full-degree normalized resultant checks
(including ramified and singular controls). The full large tower
polynomials are not computed; the proof uses the mod-q identity.
The script computes coefficient reductions by stripping the exact
p-power of each denominator, then performs Euclidean modular
resultants. It does not use floating-point logarithms.

Lean/lake/elan unavailable; cache, Lean, repository unit tests
and verifier NOT RUN. First formal goal: normalized harmonic
coefficient reduction and monic resultant root product with
multiplicities, linking #54 and #92 after verification; then formalize
the finite rank certificate and the squareclass induction. The
analytic PNT-in-AP input is a separate obligation. Next commands:
`lake exe cache get; python3 Yamamura/Research/check_harmonic_rank.py;
python3 -m unittest discover -s tests; python3 scripts/verify.py`.
No Target, graph, or route changes; graph is still in exploration.

Remaining pointwise obstruction: no mechanism forces an arbitrary
square n to contain one of these fixed seed divisors with a suitable
prime-power cofactor. Independence does not bound the least seed for
a given q or rule out all-positive characters at any finite set of
seeds for a particular q. The construction supplies arbitrarily many
independent conditional local tests but does not prove or refute
Yamamura's conjecture.
