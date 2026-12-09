# All degrees 21q, and a depth-independent odd-orbit filter

Refs #1 (target/exploration), #54, #90, #95, #98, #100, #109.
Primary role: mathematical research; Frobenius resultant compression is Lean verified, while normalized harmonic reduction is not. Prose proof candidate; not Lean verified.
No target, graph or active route changes.

## Theorem candidate

For every prime q, disc(F_(21q)) is nonsquare. Together with the
published irreducibility and alternating-group containment (see
research/literature.md), this proves the degree-21q instances of the
fixed Galois-group statement. There is no exceptional residual cofactor.

Write H_m=sum_(k=1)^m X^k/k, G_m=(X^m-1)/(X-1), L=lcm(1,...,m),
P_d=Res(Phi_d,L H_m) for d|m, d>1, and Y=L H_m(1).
For q>m, q F_(mq) modulo q is H_m(X)^q (the constant term disappears).
Also G_(mq) = G_m^q (X-1)^(q-1) modulo q. Hence if q is prime to
Y*product(P_d), the resultant Res(G_(mq),q F_(mq)) is a q-adic unit.
Since F_n'=G_n and lc(F_n)=1/n, the discriminant is
(-1)^(n(n-1)/2) n Res(G_n,F_n), and for odd n=mq with q>m the
valuation is 1-(n-1), odd. For n not 1 mod 4 use the published
Proposition 1. Thus for m=21 it suffices to check primes q<=21,
q=1 mod 4, and the prime factors of the explicitly computed norms
in that same congruence class.

## Complete factorizations

Exact integer resultants for m=21 give:
- Y = 3^2 * 5 * 18858053.
- P_3 = 3^4 * 199 * 313 * 78163 * 73783.
- P_7 = 113 * 1009 * 1303 * 1018907 * 2911359469846237082261 * 119788309997399.
- P_21 = 547 * 2017 * 2662245344180353 * N,
  where N=6460185754139826589425385991562497946311842995880863868165028580447794190018073 (79 digits).

The residuals initially obtained from bounded factorization were
36- and 95-digit composites. SymPy ECM (B1=10000,B2=100000,seed=42,
max_curve=100 and 40 respectively) split both. Primality of N and
every other factor is proved by the static certificates in the
checker, not a probable-prime test. A Lucas certificate verifies
the full factorization of n-1 and exact multiplicative order n-1.
For an elliptic certificate of an integer M, verify an affine point Q
on a nonsingular curve modulo every prime divisor of M, a recursively
certified prime ell>(M^(1/4)+1)^2 and [ell]Q=O. All divisions in the
scalar multiplication are invertible modulo M, so this computation
reduces correctly at every prime divisor. If M were composite, it
would have a prime divisor r<=sqrt(M); the reduced point has order
ell (it is affine, not O), contradicting Hasse's bound
#E(F_r)<=(sqrt(r)+1)^2. CM search is not a hypothesis of the certificate.

## Exact local witnesses for all 11 exceptions

For odd n=1 mod 4 and an odd prime p not dividing n, take
e=floor(log_p n), b=floor(n/p^e). Then p^e F_n modulo p is
H_b(X)^(p^e), so the normalized resultant reduces to
Res(G_n,H_b)^(p^e). The discriminant's squareclass is unchanged
by scaling with p^(e(n-1)). Since n-1 is even, making H_b monic
and exchanging resultant arguments contribute only square factors
(the latter sign is +1). In the quotient by monic H_b, compute
T=G_n mod H_b by binary doubling, keeping the pair
(X^k, 1+X+...+X^(k-1)). If n*Res(H_b,T) mod p is a nonzero
quadratic nonresidue then the discriminant is nonsquare. This
calculation requires O(log n) polynomial multiplications of degree
less than b, including for the 81-digit degree 21N.

The complete list (q,p,b,residue) is:

    5                       23 4 7
    13                       5 2 3
    17                       5 2 2
    18858053                 5 1 3
    313                      5 2 3
    113                      5 3 3
    1009                    17 4 14
    2911359469846237082261   17 4 6
    2017                     5 2 2
    2662245344180353        13 1 7
    N                        5 2 3

The checker derives the exception set from the factorizations and
compares it against the witness table; it verifies primality and
Euler's criterion in each case. This closes the finite-exception
argument for the entire degree family 21q, not all degrees.

## Depth-independent filter (generalization, no tame valuation cap)

Let m odd, p>m an odd prime, a positive odd integer, n=m p^a.
Assume p does not divide Y. For every d>1 dividing m, assume either
p does not divide P_d or ord_d(p) is even. Then v_p(disc F_n)
is odd, irrespective of the depth of the singular nonidentity
tame values. This applies also when a>1.

Proof: let A=p^a F_n and take the unramified extension K of Q_p
containing mu_m; it contains the tame roots omega and its residue
Frobenius acts on them by omega->omega^p. All n-th roots are uniquely
omega*xi, xi in mu_(p^a). For omega!=1, the product B_omega of
A(omega*xi) over all xi belongs to K (the product is invariant
under Gal(K(mu_(p^a))/K)), so its valuation is an integer if
nonzero. The published separability ensures the evaluated
critical values are nonzero. The Galois conjugates in a tame
Frobenius orbit have identical valuation, giving a multiple
of the orbit length ord_d(p). If p does not divide P_d, every
A(omega*xi) is a unit: reduction of A is H_m(X)^(p^a), reduction
of xi is 1, and p^a permutes the primitive d-th roots. If the
order is even, the contribution is even even at arbitrarily
deep singularities. In the identity fiber (excluding xi=1)
all factors are units by the separate hypothesis p not dividing Y.
Consequently the normalized resultant has even valuation.
The discriminant valuation a-a(n-1)+v_p(Res(G_n,A)) is odd.

In particular for the residual C17 of #109, an unresolved
q>17 in the hard class q=1 mod 4 must satisfy q=1 mod 17
(and divide C17), since every other nonzero residue mod 17
has even multiplicative order. Thus q=1 mod 68. For C19,
an unresolved q>19 in the hard class q=3 mod 4 must be a
quadratic residue mod 19 (ord_19(q) odd), in addition to
dividing C19. The known factors of Y must be separately excluded,
as in #109. This is a filter, not a proof that such residual
prime divisors do not exist. It does not discard singular
identity fibers; dropping the Y hypothesis would be unjustified.

## Verification and handoff

Local Python 3.13.5 / SymPy 1.14.0: exact integer cyclotomic
resultants, two ECM splits, 11 binary quotient witnesses, and the
79-digit recursive elliptic/Lucas certificate independently
replayed successfully. The compact committed checker encodes
the same static certificates and calculations; the complete
committed file has not been executed as one file in a checkout.
Lean/lake/elan unavailable; cache, tests, verifier NOT RUN.
First formal goal: normalized harmonic resultant reduction
for p>m, then the finite certificate theorem or orbit-product
integer valuation. Replay:

    python3 Yamamura/Research/check_fixed_m21.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The general pointwise existence of a nonsquare local witness
for arbitrary n, in particular arbitrary odd squares, remains
open. The depth-independent filter suggests discarding
even-length Frobenius orbits before spending resources on
large residual cofactors in subsequent fixed-multiplier cases.
