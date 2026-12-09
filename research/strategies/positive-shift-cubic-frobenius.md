# Positive-shift prime-power square degrees: cubic Frobenius square classes

Refs #1, #2, #14, #16, #18; target (exploration). Primary role: mathematical research. Candidate only; the transposition-pair norm algebra is Lean verified, while the resultant/root-permutation argument is not.

## Exact claim and proof

Let p>=5 be prime with p not in {5,7,73}, e>=1, q=p^e, n=(2q+1)^2. Define G_n=1+X+...+X^(n-1), F_n=1+sum X^k/k, A=q^2 F_n and R=Res(G_n,A). Since 4q^2<=n<5q^2<=pq^2 and p does not divide n, A has p-integral coefficients and reduces to H_4(X^(q^2)), where H_4=X+X^2/2+X^3/3+X^4/4. Raising to q^2 permutes the nontrivial nth roots of unity in an algebraic closure of F_p. Therefore R mod p equals Res(G_n,H_4).

Put P=3X^3+4X^2+6X+12, so H_4=XP/12=(1/4)X product(X-alpha). Its discriminant is -24528=-16*3*7*73 and P(1)=25, P(0)=12, so under the exclusions all three roots are distinct, nonzero and different from 1. Because n is odd, resultant symmetry and G_n(0)=1 give

    R mod p = 4^(-(n-1)) C_e,
    C_e = product_alpha [(alpha^n-1)/(alpha-1)].

Let sigma be the p-Frobenius permutation on the roots of P. Then alpha^n = alpha*(sigma^e alpha)^4*(sigma^(2e) alpha)^4. Since product alpha=-4 and sum alpha=-4/3, there are exactly three cases:

* If sigma^e is the identity, alpha^n=alpha^9. Thus C_e=A0=203832571/3^8, by Res(P,1+X+...+X^8)=203832571=73*103*27109.
* If sigma^e is a 3-cycle, alpha^n=256/alpha^3. Thus C_e=B0=1451327/45. Indeed Res(P,256-X^3)=464424640, product alpha^3=-64, product(alpha-1)=-25/3, and B0=(464424640/27)/(1600/3). Its rational square class is 7256635=5*31*46817.
* If sigma^e is a transposition, its fixed root a lies in F_p. Write t=-4/a and s=-4/3-a, the product and sum of the other two roots b,c. Their two numerators multiply to (b^5 c^4-1)(c^5 b^4-1)=t^9-t^4*s+1. This exact algebra is kernel-checked in `Yamamura.Research.CubicFrobeniusNorm`; the root permutation and resultant reduction remain unformalized. Consequently C_e=(a^9-1)*(t^9-t^4*s+1)/(-25/3).

All expressions above are in F_p with denominators invertible. In particular the sequence C_e is periodic with period dividing 6. From F_n'=G_n and leading coefficient 1/n we have disc(F_n)=n*q^(-2(n-1))*R, since n is an odd square. The prefactor and 4^(-(n-1)) are squares. If C_e is nonzero, the discriminant is a p-adic unit up to a square, and is nonsquare in Q_p iff C_e has Legendre symbol -1. If C_e=0 the computation does not determine the local square class. In particular do not infer nonsquareness in the singular case.

## Infinitely many primes witnessing all exponents

For p=47 the roots of P are 5,33,39 modulo p and (203832571/p)=-1. Thus all e>=1 work. For p=53 P is irreducible and both (203832571/p)=(7256635/p)=-1; hence all e>=1 work also. These are two unconditional infinite degree families using the published alternating containment (Cullinan–Gajek-Leonard, INTEGERS 25 (2025), #A39); that literature reduction is not formalized here.

There is also a positive-density set of primes certifying every exponent. P is irreducible over Q since it is irreducible mod 13 (direct root check); its discriminant is not a rational square, so its splitting field L has group S3 and unique quadratic subfield Q(sqrt(-1533)). The square classes of 203832571,7256635, and their product are distinct nontrivial classes, none equal to -1533 (all are positive). Thus the biquadratic field K=Q(sqrt(203832571),sqrt(7256635)) has trivial intersection with L: any nontrivial subfield of K contains a quadratic subfield, which would have to be the unique quadratic subfield of L. Therefore Gal(LK/Q)=S3 x C2 x C2.

By Chebotarev, outside a finite set, primes with identity Frobenius in S3 and negative character on A0 have relative density 1/12; primes with 3-cycle Frobenius and negative characters on both A0 and B0 have relative density 1/12. Both sets certify every e. Their disjoint union has density 1/6; the transposition case may increase it, so this is a lower bound, not the exact density of all qualifying primes.

For each such fixed p the difficult dyadic third quarter also contains infinitely many degrees: log_2 n=2+2e log_2 p+2 log_2(1+1/(2p^e)), the last term tends to zero, and irrational rotation by 2 log_2 p is equidistributed modulo 1. The limiting fraction in the third quarter is log_2(7/6)>0. This assertion uses the usual irrational rotation theorem and does not assume independent logarithms.

## Independent computational checks and handoff

Replay: node Yamamura/Research/positive_shift_cubic.js 2000

Executed the exact-integer modular checker in V8. For all 298 nonexcluded primes 5<=p<=2000 and e=1,...,6, independently exponentiated X^n in F_p[X]/(P), calculated its numerator norm as the determinant of multiplication, and compared with the three formulas. All 1788 matched, including 6 zero-residue controls; 975 nonsquare residues. Seven full-degree Euclidean resultant checks for e=1 and nonexcluded p<=31 also matched (construct A directly from the surviving original coefficients, not using Frobenius compression). Exact integer resultants and factorization above were computed independently with SymPy. The JS arithmetic is exact within the tested bound; larger inputs are not certified by this implementation. The period is proven, not inferred from six samples.

Lean v4.36.0 / Mathlib and full repository harness NOT RUN (lean/lake/elan unavailable). First unresolved formal goal: for p not dividing n, permutation of nth roots under q^2 and the resultant formula for the reduction of A. Then use the now-formalized transposition norm identity, establish the remaining identity/3-cycle norm identities, and verify exact constants via rational polynomial remainders; formalize finite-field character criterion. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. No change to Target.lean, proof graph or active route.

## Remaining obstruction

This only addresses n=(2p^e+1)^2; no uniform witness for arbitrary odd squares is established. Singular C_e=0 remains unresolved. The exact transposition criterion depends on a mod p and is not reducible to the two rational characters without additional work. A next step is the analogous shift n=(2p^e+b)^2 for fixed odd b and q sufficiently large: the numerator is alpha^(b^2)*(sigma^e alpha)^(4b)*(sigma^(2e) alpha)^4-1, making a finite Frobenius-type norm computation possible. The uniform coverage of square roots with arbitrary shifts remains an open obligation, not a consequence of the family results.
