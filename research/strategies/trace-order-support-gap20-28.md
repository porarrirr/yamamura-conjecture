# Reciprocal critical-root support in gaps 20–28 without integer factorization

Primary role: mathematical research. Refs #1 (target, exploration), #91, #171, #180, #183, #187. Scope comment #1 (7541337785). No change to Target, proof graph or active route.

## Claims (mathematical candidates, exact computational certificates)

Let n>1 be odd, g in {20,22,24,26,28}, and p=n+g be prime. Suppose z in an algebraic closure of F_p satisfies z^n=1, z!=1 and F_n(z)=F_n(z^(-1))=0. Then its multiplicative order d satisfies d|g-1 or d|g+1. In particular gcd(n,g^2-1)>1 is necessary for a collision. Moreover, no such reciprocal collision exists at any odd prime-power degree n=q^a (a>=1) for these five gaps.

This does not extend the unrestricted no-collision assertion of #187: its known positive n=21, p=41 remains a control. It does extend reciprocal exclusion to an unbounded class of prime-power degrees in five new gaps without factoring the huge residual integers. In particular it includes odd prime-power squares.

## Proof and support certificate

Use the reflection identity in #187: for z^n=1,
    F_n(z)+z^g F_n(z^-1)=1+z^g+sum_{j=1}^{g-1}(z^j+z^(g-j))/j.
Clear denominators by L=lcm(1,...,g-1), then remove integer content to get the reciprocal P_g of degree g. All removed factors and its leading coefficient have prime factors <=g. Since p>g, a collision implies P_g(z)=0.

Put r=g/2 and y=z+z^-1. The trace polynomial T_g is defined by
    P_g(z)=z^r T_g(y)
before removal of trace content (the content also divides the leading coefficient). Construct T using D_j(y)=z^j+z^-j, D_0=2, D_1=y, D_(j+1)=yD_j-D_(j-1). Since z^p=z^g, y^p=D_g(y). Thus a collision implies T(y)=T(D_g(y))=0. Clear denominators in the rational remainder U=T(D_g) rem T. Only primes <=g can divide the denominators, so p divides the nonzero integer R=abs(Res(T,U)). Nonzeroness is computed exactly. Strip small-prime factors <=g.

For each composite modulus m with a potentially relevant prime divisor, use monic Euclidean gcd descent
    D <- gcd(D,D(D_g) rem D)
starting at T normalized modulo m. A collision trace survives because all coefficients reduce to F_p and its Frobenius conjugate y^p is a root of D. When pivots are units each step commutes with reduction to every p|m. A nonunit gives a proper gcd splitting the prime support as in #187. Successful nonstable steps strictly decrease degree. Remove every factor Y-2, since z+z^-1=2 implies z=1 in a field. Split on nonunit evaluations at 2 as needed.

NEW odd-order filter: if D has degree h, a root trace y of D mod p has Frobenius orbit length k<=h. Then
    z^(g^k)+z^(-g^k)=z+z^-1,
so z^(g^k) equals z or z^-1 (both are roots of W^2-yW+1). Consequently d divides g^(2k)-1. Since d is odd, d divides E=lcm_{1<=k<=h}(oddpart(g^(2k)-1)). Thus gcd(D,D_E-2) retains every collision trace. Compute D_E by binary Dickson identities D_(2j)=D_j^2-2 and D_(2j+1)=D_j D_(j+1)-Y. All operations again commute with reduction at unit pivots.

Exact calculations produce only monic linear retained factors, except for modulus 41 at g=22 with degree 2. The latter gives n=19 and direct polynomial gcd 1, eliminating the exception. A surviving trace therefore belongs to F_p, forcing z^p=z or z^-1. As z^p=z^g, the claimed order restriction follows.

For a prime-power degree n=q^a, q must divide g^2-1. Let M be the product of retained moduli; p divides M. Enumerate q^a+g<=M for each of the small primes q|g^2-1, checking exact divisibility by M. This is complete even if M is not factored. The only candidate pairs (n,p) are (27,53), (81,107), (81,109), each prime certified by trial division; direct gcd(G_n,F_n,reciprocal(F_n)) over F_p is 1 for all three. This proves the second claim subject to validation of the exact certificate and formalization.

## Reproducible evidence

    python3 Yamamura/Research/check_trace_order_support.py

Local prototype executed in Python 3.13.5 / SymPy 1.14.0. The trace descent and enumeration produced these exact summaries (R after small-prime stripping):

| gap | R bits | descent nodes | M bits | prime-power candidates tested | divisible pairs |
|---:|---:|---:|---:|---:|---|
|20|5687|5|511|624|none|
|22|6832|8|566|681|none|
|24|9463|5|728|473|none|
|26|11893|5|829|878|(27,53),(81,107)|
|28|14478|5|969|810|(81,109)|

Total 3466 prime-power divisibility tests, 4 direct negative gcd controls (including n=19,p=41), 1 positive control n=21,p=41 yielding X^2+11X+1. Prototype portions ran separately and passed; the combined committed script has not yet been replayed from a fresh checkout. A higher-gap run timed out, so no claim beyond g=28. An initial degree-g support computation left a large composite modulus and took too long at higher gaps; the trace degree-g/2 approach avoids its full factorization. In particular the 77-digit residual of #187 need not be factored for these claims.

## Relevance and limits

For n=q^a, if ord_q(g) is even and p=n+g prime, inversion is a power of Frobenius on every nonidentity n-th root (odd prime-power unit group is cyclic; reduction of order has odd kernel). Hence the reciprocal exclusion above implies every critical value is nonzero mod p; p does not divide the numerator of the discriminant, and its denominators are prime to p. This is only a unit/nonsingularity statement, NOT a proof that the unit is nonsquare. For general n, orders dividing g-1 or g+1 remain possible; #187's positive example confirms this. Pointwise global discriminant nonsquareness remains unsolved. Do not promote target, formal, or linked status.

Lean/lake/elan absent in local environment; git ls-remote failed DNS resolution. Lean/cache, repository unit tests, verifier NOT RUN. First unresolved formal goal: the field identity for equality of two traces implies equality or inversion of their underlying nonzero elements; then establish the Frobenius order bound, Dickson composition, modular gcd descent and integer certificate. Next commands:

    python3 Yamamura/Research/check_trace_order_support.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The next mathematical question is whether the same trace-degree reduction can eliminate enough small-order collisions in arbitrary square degrees or certify nonsquare units rather than merely nonsingularity. The current work supplies no guarantee of a suitable p=n+g.
