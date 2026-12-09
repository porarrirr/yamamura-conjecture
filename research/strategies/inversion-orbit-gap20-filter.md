# Inversion-stable reciprocal collision filter and gap 20

Refs #1 (target, exploration), #187, #180, #171, #91. Primary role: mathematical research. No fixed target, graph, route or Result edits.

## Exact candidate theorem

For every odd n>1 with p=n+20 prime, a nonidentity nth root z over the algebraic closure of F_p such that F_n(z)=F_n(z^-1)=0 and z^-1 belongs to the p-Frobenius orbit of z exists if and only if (n,p)=(21,41). In that case the complete such root factor is X²+11X+1. No bound on p. This is not an exclusion of arbitrary reciprocal collisions at gap 20.

## Proof

Use #187's reflection identity: for even g=p-n and z^n=1, L(F_n(z)+z^g F_n(z^-1))=P_g(z), where L=lcm(1,...,g-1), P_g is proportional to L(1+X^g+sum_{j=1}^{g-1}(X^j+X^(g-j))/j), and proportionality has p-unit denominator. A collision is a root of P_g and P_g(X^g), since z^p=z^g. Start with the exact nonzero integer resultant of primitive P_g with the denominator-cleared remainder of P_g(X^g) modulo P_g over Q. All removed denominators and content divide powers of L, so p>g cannot be lost. Strip factors <=g. Use #187's unit-pivot gcd descent and support splitting, restarting with P_g after each nonunit. Every resulting polynomial D, when reduced modulo a possible p dividing the current modulus, retains z and every Frobenius conjugate (all operations have coefficients in F_p).

New filter: suppose the Frobenius orbit of z contains z^-1. Write f for its length. Inversion commutes with Frobenius. Since z has odd order >1, inversion is a nontrivial involution on that cyclic orbit, so f is even and z^(p^(f/2))=z^-1. Therefore z^(g^(f/2)+1)=1 since p=g modulo ord(z). Also f<=deg D, since distinct orbit elements are roots of D. Put K=lcm(g^j+1 : 1<=j<=floor(deg D/2)). Intersect D with X^K-1 by modular exponentiation and unit-pivot gcd. For deg D<2 discard outright. This preserves every desired root and its entire orbit, and removes any invertible-linear-factor X-1 when possible. In particular no factorization of K is needed. Iterate composition gcd and inversion filter to stabilization; each nonstable pass strictly drops degree. Nonunit pivots split the composite modulus exactly as in #187: if d=gcd(c,m) lies strictly between 1 and m, remove all prime support of d from m to obtain a coprime component a; split into a,m/a if a>1, otherwise replace by d. This terminates and preserves prime support; no assumption that composite moduli are fields.

## Exact gap 20 certificate

The 12-node descent retains only moduli 41 and
1694766179162790152007620408875944388510431940021664597547824392414551543263,
both with degree-two polynomials. The latter has exact factorization
271 * 1933 * 36293 * 47177509 * 16450368619 * 114861672249116530511641788029805218377979143447.
All seven primes including 41 have recursive full-factorization Pocklington certificates: the product of proposed factors of p-1 is checked, primality of each factor recursively certified down to 2, and a modular order witness checked for each distinct factor. Thus no probable-prime assumption is needed. Only p=41,36293,16450368619 retain a nonidentity root after gcd with X^(p-20)-1. Evaluate F_n modulo the surviving factor by #187's exact finite-log quotient formula in a monic lift modulo p²: T_p=(1-X^p-(1-X)^p)/p, reducing to sum X^j/j, 1<=j<p; add 1+sum_{k=1}^{g-1} X^k/(g-k). The two latter primes give gcd 1, while p=41 gives X²+11X+1. The latter divides X^7-1 and its roots have order 7 (not order 1); p=41=-1 mod 7 proves inversion stability. By reflection, the computed zero is reciprocal. This recovers the known positive control. The large 77-digit unresolved factor in #187 need not be factored for this restricted theorem.

Corollary: for any n=q^a>1 with q odd prime, p=n+20 prime, and ord_q(20) even (q does not divide 20), the critical resultant is nonsingular mod p. Indeed the even order of p modulo q persists modulo every q^j; the unique order-two element of the cyclic unit group is -1. Every nonidentity critical root therefore has inversion in its Frobenius orbit. A singular root would be a reciprocal collision, and n=21 is not a prime power. The denominators and n are p-units. In particular this applies to q² under these hypotheses; it does not imply that the nonsingular discriminant unit is a nonsquare.

## Evidence and limitations

Equivalent local Python/SymPy 1.14.0 audit passed: 12 descent nodes, seven certified primes, 45 recursive primality nodes (including 2), three nonidentity-root candidate primes, exactly one collision (positive control). 15.97 seconds / 141652 KiB RSS. The independently executed arithmetic implementation is equivalent to the committed script, whose fresh-checkout replay is NOT RUN. An attempted full unrestricted filter retained the original 77-digit obstruction and a subsequent larger-gap attempt timed out; no unrestricted gap-20 or larger-gap claim. The new filter is specifically for inversion-stable orbits. Isolated odd orbits and reciprocal pairs split across different orbits remain outside the result.

Lean/lake/elan not found; git ls-remote failed DNS. Lean 4.36, cache, project tests and verifier NOT RUN. First formal goal: if a nontrivial odd-order finite-field root has inverse in its Frobenius orbit of size f, then f is even and p^(f/2) acts as inversion. Then link to #187's monic gcd support-preservation lemma and prove the filter using f<=deg D. Replay:

    python3 Yamamura/Research/check_inversion_orbit_gap20.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No formal/linked promotion. The principal target obstruction remains pointwise nonsquareness of the full discriminant for residual degrees, especially odd squares in the hard dyadic quarter. This improves singularity filtering, not existence of a nonsquare local witness.
