# Fixed multipliers 25 and 27: cyclotomic-layer exceptions and square towers

Refs #1 (target, exploration), #54, #99, #109, #40. Primary role: mathematical research; Frobenius/resultant compression algebra is Lean verified, while full normalized harmonic reduction is not. Candidate only; no Lean verification or route selection.

## Exact claims

For each m in {25,27}, every prime q <= 10^8 gives a nonsquare discriminant of F_(mq). More generally, this holds for every prime q outside the prime divisors of the explicitly specified residuals below. By the published alternating-group containment and irreducibility (see literature.md), these are cases of Yamamura's conjecture.

For odd prime q>m coprime to P_m Y_m, every odd exponent a>=1 gives a nonsquare discriminant of F_(m q^a). For m=25 there is also a prime set of relative natural density 1/2 on which every exponent a>=1 is certified, including every even exponent (square degrees). The density is in primes, not degrees, and does not imply pointwise coverage.

## Proof of the reduction

Let H_m=F_m-1, L=lcm(1,...,m), G_m=(X^m-1)/(X-1), P_m=Res(G_m,L H_m), and Y_m=L H_m(1). For n=m q^a, q>m prime, q^a F_n is integral at q. Only indices divisible by q^a survive reduction, so q^a F_n reduces to H_m(X)^(q^a). The derivative G_n reduces to G_m^(q^a)(X-1)^(q^a-1).

Multiplicativity of monic resultants gives the residue
```
Res(G_n,q^a F_n) = Res(G_m,H_m)^(q^(2a)) H_m(1)^(q^a(q^a-1)) (mod q).
```
If q does not divide P_m Y_m it is a unit. The discriminant formula is
```
disc(F_n) = (-1)^(n(n-1)/2) n q^(-a(n-1)) Res(G_n,q^a F_n).
```
Since n is odd, its valuation is a-a(n-1), odd for odd a. For even a the normalized unit has square class m P_m in F_q, since q^(2a) is odd, q^a(q^a-1) is even, and L^(m-1) is a square; include the sign for n=3 mod 4, where the real sign itself already suffices. In particular for m=25 and even a, n=1 mod4 and the class is exactly P_25. The exact integer norm has v_11(P_25)=1. Thus P_25 is positive and nonsquare, and quadratic reciprocity and Dirichlet's theorem (or Chebotarev) give relative natural density 1/2 of primes q with (P_25/q)=-1. Removing finitely many small primes and divisors of P_25 Y_25 preserves density. Such primes certify all exponents (odd a by valuation, even a by unit).

## Exact cyclotomic-layer data

The factorization G_m=product of Phi_d over d|m,d>1 separates small layers completely. The following entries are exact integer norm factorizations, with remaining composite C's specified by exact division, printed in full by the replay.

|m|d|Res(Phi_d,L H_m)|
|---|---|---|
|25|5|11*5741*169991*19925611*6642521*149847742368010331|
|25|25|401*296251*C25|
|27|3|61*57661421127739315849|
|27|9|37*C9|
|27|27|C27|

Y_25=3*109*312408463; Y_27=521*2789*215087. All listed prime factors are verified by exhaustive trial division or recursive Lucas certificates with exact factorization of p-1, not just a probable-prime test.

C25=91279243653616812504438346938231153240212044021767762080618206088556907601462253423479150163937368646038327550824516806445422367353181755473313958211642247030739180045198363855780119247991835890298851

C9=4005377780796712564814536941155476499235065268733380497708909977

C27=7867535374221339737760448356084843873065642221373219750009541930179372412897029492010239253586888340920715524244016043447737129901324161138774907265311688197687410689551294165871206781853769619689

All three fail the base-2 Fermat congruence and are composite. None has a prime divisor <=10^8, by exact Eratosthenes sieve.

For n=mq, q=2 and n not 1 mod4 use the published real-sign cases. Remaining small or explicitly factored eligible q are covered by the following 13 compressed local certificates (m,q,p,b,r):

```
25,5,3,1,2
25,13,23,14,17
25,17,3,1,2
25,109,13,1,8
25,401,3,1,2
25,5741,13,5,5
25,6642521,3,1,2
27,3,13,6,7
27,7,11,1,2
27,11,5,2,2
27,19,11,4,8
27,23,7,1,5
27,215087,11,3,6
```

Here p does not divide n, t is the largest power of p <=n, b=floor(n/t), and r=n Res(H_b/LC(H_b),G_n mod (H_b/LC(H_b))) modulo p. The leading coefficient factor LC(H_b)^(n-1) is a square, and raising a base-field value to t does not change it modulo p. Each r is nonzero and Euler's criterion gives -1. The script uses binary geometric-sum doubling in the quotient and independently checks eight small degrees with direct denominator-normalized polynomials. An initial exact-residue control omitted LC(H_b)^(n-1); fixed by restoring the factor, not by weakening the check.

## Verification and outstanding obligations

Python 3.13.5, SymPy 1.14.0: `python3 Yamamura/Research/check_fixed_m25_m27.py 100000000` on the identical standalone script passed 5,761,455 primes, 13 local certificates, 8 direct controls, exact resultant products and recursive prime certificates in 8.94 s (329940 KiB peak RSS). An ECM attempt on C9 (SymPy ecm, B1=2000/10000 with B2=10*B1, 30 curves seed 1234; B1=50000, B2=500000, 50 curves seed 5678) did not find a factor; this is a bounded resource failure, not evidence of primality. No full factorization or complete family claim.

First mathematical obstacle: factor C9, C25, C27 or give uniform local witnesses for all eligible prime divisors (q=1 mod4 for m=25, q=3 mod4 for m=27). First formal obligation: normalized harmonic reduction and resultant multiplicativity over the residue field, then exact integer and modular certificates. Lean/lake/elan not installed in this environment; cache, repository tests, verify.py NOT RUN. Next commands: `lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py`. Target, proof graph and active route unchanged.
