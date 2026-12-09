# Shifted prime-power square degrees: an exact quadratic norm

Refs #1, #2, #14, #16; graph node target (exploration). Primary role: mathematical research. Candidate; the exact quadratic remainder and norm arithmetic are Lean verified, but the resultant/local theorem is not. No route change.

## Claim

Let p >= 5 be prime, p not in {11,13,61}, e >= 1, q=p^e and n=(2q-1)^2. Write G_n=1+X+...+X^(n-1), F_n=1+sum X^k/k, A=p^(2e) F_n, and R=Res(G_n,A) in Z_(p). Then R is a p-adic unit and

    R mod p = 3^(-(n-1)) * C,
    C = 61/256 if e is odd and (-39/p)=-1;
    C = 1 otherwise.

Consequently disc(F_n) is a nonsquare in Q_p if and only if e is odd and both (-39/p)=(61/p)=-1. In particular, using the published alternating-group containment, Yamamura's conjecture holds for this infinite family. The criterion is exact at p, not a claim about other primes.

## Proof

Since q>=5, 3q^2 <= n < 4q^2 < p q^2. Thus all coefficients of A are p-integral and its reduction is H(X^(q^2)), with H=X+X^2/2+X^3/3. The constant coefficient reduces to zero. Also p does not divide n (n=1 mod p), so the n-th roots of unity in an algebraic closure of F_p are distinct. Raising to q^2 permutes the nontrivial n-th roots, hence R reduces to Res(G_n,H).

Write H=(1/3) X (X-alpha)(X-beta), with alpha,beta the roots of Q=2X^2+3X+6. Their sum is -3/2 and product 3. They are distinct and nonzero since p does not divide 2*3*13; neither is 1 because Q(1)=11. Since n is odd, resultant symmetry gives

    R = 3^(-(n-1)) G_n(alpha) G_n(beta) mod p,

using G_n(0)=1. Here G_n(t)=(t^n-1)/(t-1).

If Q splits over F_p, q=1 mod (p-1), so n=1 mod (p-1) and the product of the two G_n values is 1. If Q is irreducible, its roots lie in F_(p^2), and alpha^p=beta. When e is even, q=1 mod (p^2-1), so n=1 mod (p^2-1) and the same conclusion holds.

For Q irreducible and e odd, q=p mod (p^2-1) and n=4q^2-4q+1=5-4p mod (p^2-1). Therefore alpha^n=alpha^5 beta^(-4)=alpha^9/81 and similarly for beta. The exact rational identity in Q[X]/(Q) is

    X^9/81 - 1 = -23/128 - (179/256) X.

For u,v rational, the norm of u+v alpha is u^2-(3/2)uv+3v^2. Thus

    Norm(alpha^9/81 - 1) / Norm(alpha-1) = 61/256,

The quotient remainder, multiplicative norm form, and this exact rational ratio
are kernel-checked in `Yamamura.Research.ShiftedQuadraticNorm`; their reduction
to residues modulo p and the preceding resultant permutation argument remain
unformalized.

where Norm(alpha-1)=11/2. These identities reduce modulo p under the stated exclusions. The irreducible case is exactly the Legendre condition (-39/p)=-1, from the discriminant of Q.

Both residues are nonzero. The discriminant identity disc(F_n)=n * p^(-2e(n-1)) R has positive sign since n is an odd square. The prefactor is a rational square, and 3^(-(n-1)) and 256 are squares mod p. For odd p a p-integral unit is a square in Q_p iff its residue is a square. This proves the criterion. The published reduction from nonsquareness to the conjecture is in Cullinan–Gajek-Leonard, INTEGERS 25 (2025), #A39, introduction and (2); this reduction is not yet checked in this repository.

## Infinite families and dyadic obstruction

The characters (-39/p) and (61/p) are independent quadratic Dirichlet characters of coprime conductors 39 and 61. By CRT and PNT in AP, both are -1 for a relative density 1/4 of primes. For example p=7,17,23,29 qualify. In particular for any one such fixed p all odd e work, giving infinitely many degrees. This is not the multiplicative tower m*p^(2e) from #14: the square roots are 2*p^e-1.

Even the difficult third dyadic quarter from #4–#9 contains infinitely many such degrees for each fixed qualifying p. Put e=2k+1. Then log_2 n = 2+2e log_2 p+2 log_2(1-1/(2p^e)); the last term tends to zero. The sequence 4k log_2 p modulo 1 is equidistributed because log_2 p is irrational (unique prime factorization). Thus the asymptotic fraction of odd e with 3/2 <= n/2^floor(log_2 n) < 7/4 is log_2(7/6)>0. The perturbation does not affect the limit, by approximating the interval from inside and outside. Explicit examples (p,n) for e=1: (29,3249), (223,198025), (233,216225), (331,436921). The dyadic classification itself is a candidate from the other PRs, not needed for the p-witness proof.

## Verification and limitations

Replay: python3 Yamamura/Research/shifted_square.py

The independent full-degree modular polynomial Euclidean resultant uses all normalized coefficients (no Frobenius compression) for all nonexcluded primes <=31, e=1. Seven matches. The quadratic-algebra test exponentiates X to n modulo Q, without using the claimed simplified exponent, for all 1224 nonexcluded primes <=10000, e=1,2,3: 3672 matches, 596 nonsquare residues. Exact rational coefficient and norm identities were also checked. Python 3.13.5, local replay 0.299 s, peak RSS 96152 KiB.

Lean v4.36.0 / Mathlib and repository harness NOT RUN: lean, lake, elan absent; git ls-remote failed DNS. The quadratic norm identity is now formalized. First remaining formal goal: establish the normalized polynomial reduction and resultant invariance under the power permutation of roots, then the finite-field character criterion; start with lake exe cache get, followed by python3 -m unittest discover -s tests and python3 scripts/verify.py.

This proves a scoped family mathematically, subject to review, not the full conjecture. Other square degrees, excluded primes, even exponents, and cases with square local residue are not covered. In particular the fixed-prime obstruction is not circumvented for all n. A possible next route is n=(2p^e-b)^2 for fixed odd b, which yields a different constant norm in the inert case once 3p^(2e)<=n<4p^(2e); investigate whether these constants and variable shifts can give a uniform witness. No coverage claim is made. No graph or target changes.
