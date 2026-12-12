# Actual marked cyclotomic collisions in the fifth leading band

Refs #1 (target/exploration; scope comment 7542195250), #96/#172 (factorwise dyadic classes and necessary cancellation graph), #106/#151/#202 (leading-band reduction), #231/#235 (actual norm support), #232/#236/#237 (local cluster routes), #234/#238 (auxiliary-to-actual transfer barriers). Primary role: mathematical research. No change to target, result, graph, active route, toolchain or verifier.

## 1. Minimal leading band for a shared prime between indices 3 and 9

Write F_n=1+sum_{j=1}^n X^j/j, L=lcm(1,...,n), R_d=Res(Phi_d,L F_n), and Q_n=(X^n-1)/(X-1). Assume n is odd, 9|n, p is prime, p<=n, p does not divide n, e=floor(log_p n), and m=floor(n/p^e). Then 1<=m<p. Put H_m=sum_{j=1}^m X^j/j over F_p. Reduction of p^e F_n is H_m^(p^e); replacing it by L F_n introduces a nonzero scalar. Thus p divides R_d iff H_m and Phi_d have a common root modulo p. Here p!=3; roots of Phi_3 and Phi_9 have exact orders 3 and 9.

For 1<=m<=5 put J_m=lcm(1,...,m) H_m/X as an integral polynomial. The two positive integral resultants and their gcd are:
   
| m | Res(Phi_3,J_m) | Res(Phi_9,J_m) | gcd |
|---:|---:|---:|---:|
|1|1|1|1|
|2|3|57|3|
|3|13|69697|1|
|4|103|1978957|1|
|5|2299|34453406629|19|

These are exact determinants of multiplication by J_m in the monic quotients with bases 1,X,...,X^(phi(d)-1); the companion script checks them by fraction-free Bareiss elimination, without prime factorization. Since p>m and p!=3, a simultaneous divisor p of R_3 and R_9 is impossible in bands 1 through 4, and in band 5 is possible only at p=19. This is an unbounded-degree statement, not a finite degree search. It does not forbid a collision between one of these indices and another index, or collisions at primes above n or dividing n.

## 2. Exact all-depth local reduction in the fifth band at 19

Suppose now n=s^2 is odd, 9|n, 19 does not divide n, and 5*19^e<=n<6*19^e, e>=1. In F_19,
   
H_5=4 X (X-7)(X-17)(X^2-8X+1).
   
The two linear nonzero roots a=7,b=17 have orders 3 and 9, respectively. The quadratic is irreducible (discriminant 60 has negative Legendre symbol); a root t satisfies t^10=-1, t^4!=1 and t^20=1, so its order is 20. Since n is odd, it never meets Q_n. The root zero does not meet Q_n either. Thus among all distinct roots of Q_n modulo 19, precisely a and b are singular for p^e F_n. Since 19 does not divide n, each lifts uniquely to a root of unity alpha,beta in Z_19 of the same order (Hensel). All other roots lift in unramified extensions and give units. Write U=19^e F_n, u=U(alpha), v=U(beta). Known nonvanishing of F_n on roots of unity (#151) ensures u,v are nonzero. Exact valuations: v_19(R_3)=v_19(u), v_19(R_9)=v_19(v), all other R_d have valuation zero at 19. This uses that each cyclotomic factor has exactly the stated singular root and every other root contributes a unit.

Let T=Q_n/((X-a)(X-b)) in F_19[X]. The product of reductions of U over the nonsingular lifts equals Res(T,H_5) (Frobenius fixes the rational residue). Since deg T=n-3 is even, exchanging resultant arguments gives no sign. By the displayed factorization,
   
Res(T,H_5)=4^(n-3) T(0) T(a) T(b) N(T(t)).
   
Here N is the norm from F_(19^2) to F_19. We have T(0)=1/(ab), T(a)=n*a^(-1)/((a-1)(a-b)) and T(b)=n*b^(-1)/((b-1)(b-a)); these are the derivative formula for Q_n at nonidentity nth roots. Further,
   
N(T(t))=N(t^n-1)/(N(t-1) N(t-a) N(t-b)).
   
Therefore, modulo square factors, the nonsingular product is
     
C(n)=-N(t^n-1)/((a-1)(b-1) N(t-1) N(t-a) N(t-b)).
   
For an odd square n, n mod 20 is 1,5,9. The corresponding C(n) is 8,10,12 modulo 19, each a nonresidue. These arithmetic identities are computed in the field with t^2=8t-1, and checked independently in the script. The omitted square factor is exactly 4^(n-3)*n^2/(ab(a-b))^2.

The exact discriminant identity of #151 is disc(F_n)=n*19^(e(1-n))*Res(Q_n,U) for n=1 mod4. The prefactor is a rational square. Thus disc(F_n) is a square in Q_19 iff
   
- v_19(u)+v_19(v) is even, and
- the product of the two 19-free units u/19^v_19(u), v/19^v_19(v) has negative Legendre symbol modulo 19.

No nonsingularity assumption at alpha or beta is made, and the criterion holds at arbitrary depth. It is not a proof that some other prime witnesses every locally square case.

## 3. Exact two-leading-digit classification (e>=2)

The residues of alpha,beta modulo 19^2 are 292 and 245. Put A=floor(n/19^(e-1)), so 95<=A<=113. In U modulo 19^2 only indices divisible by 19^(e-1) survive. The constant coefficient vanishes, and for z=alpha or beta, z^(19^(e-1))=z by the root orders. Hence

U(z) = sum_{1<=j<=A, 19|j} z^j/(j/19) + 19 sum_{1<=j<=A, 19∤j} z^j/j (mod 19^2).

The residues are divisible by 19. The script computes the two quotient residues and classifies all 19 possibilities. On 17 of them, both valuations equal one. On these cells the discriminant is locally square exactly when the product of quotient residues is a nonresidue, by section 2.

| A | u/19 mod19 | v/19 mod19 | local class |
|---:|---:|---:|---|
|95|18|15|nonsquare|
|96|0|3|deeper|
|97|13|15|nonsquare|
|98|4|18|square|
|99|9|4|nonsquare|
|100|18|15|nonsquare|
|101|4|3|square|
|102|15|10|nonsquare|
|103|4|12|square|
|104|1|0|deeper|
|105|3|14|nonsquare|
|106|14|11|square|
|107|7|7|nonsquare|
|108|10|10|nonsquare|
|109|1|18|square|
|110|3|17|square|
|111|9|7|nonsquare|
|112|15|18|nonsquare|
|113|4|12|square|

The rows with a zero are not classified by this precision; section 2 remains valid. Every square row is a genuine double odd-valuation cancellation, not simply an inconclusive mod-p test. Every nonsquare row gives a witness despite that same valuation cancellation.

## 4. Hard-quarter cancellation is real and recurs infinitely often

Take s=3579, n=12809241, e=5. Direct integer comparisons give 6*2^21<=n<7*2^21 and A=98; 9|n and 19∤n. Then v_19(R_3)=v_19(R_9)=1 and no other R_d has positive valuation. The normalized critical values have residues 76 and 342 modulo 361. The nonsingular product is 18 modulo 19, and the normalized product after dividing by 19^2 has residue 18*4*18=4 modulo 19. Thus disc(F_n) is a nonzero square in Q_19. Both factors R_3,R_9 are 5 mod8 by #96, so the collision joins two marked vertices with a prime p=19 mod24 of negative (2/p), precisely the edge relevant to the necessary cancellation graph.

The seed is not a counterexample to Yamamura: p=2069 is prime by trial division, 2p^2<=n<3p^2, p∤n, and 3(2^n+1)=1592 mod p is a nonresidue by Euler's criterion. #151 certifies the actual discriminant.

The bad local phenomenon is infinite, not an isolated finite control. Let n0 be the seed and j tend to infinity along positive integers such that the fractional part of j log_2(19) tends to zero (or to one). Such a sequence exists by irrational rotation/Dirichlet approximation, since 19 is not a power of 2. The real centers n0*19^j then remain a positive relative distance inside the third dyadic quarter for all sufficiently large such j. They also remain a fixed positive relative distance inside the A=98 prefix interval [98*19^(4+j),99*19^(4+j)). Choose s_j congruent to 3579 modulo 114 nearest sqrt(n0*19^j); the bounded rounding error gives s_j^2/(n0*19^j)->1. These odd squares satisfy 9|s_j^2, 19∤s_j^2, the hard dyadic quarter, e=5+j and A=98 for all sufficiently large selected j. Sections 2-3 therefore prove actual marked-factor cancellation and local squareness at 19 for infinitely many unbounded hard degrees. This refutes universal isolation of marked factors even after restricting to the hard quarter; it does NOT assert that any degree has square rational discriminant.

## 5. Remaining mathematical obligation

The graph from #96 cannot be made impossible simply by forbidding edges between indices 3 and 9 or by requiring that a prime carrying two marked incidences must witness through its unit. Both restrictions fail already at the first leading band where the collision is possible. A successful global argument must control all edges and their unit signs simultaneously, or produce a separate witness. The present result gives no pointwise existence of such a witness, no reduction of the general case 3∤s, and no formal proof of Yamamura. #228's exceptional-set bound cannot imply emptiness by this route. The all-depth local reduction above may be used to discharge 19-adic branches, but is not a replacement for the pointwise witness theorem.

## Verification / handoff

Standalone exact Python 3.13.5 checker passed: five pairs of integer norm determinants, coefficient factorization, three finite-field norm classes, 19 prefix cells, the hard-quarter seed and independent alternate witness. Runtime 0.67 s, peak RSS 96008 KiB. No full resultant of degree 12809241 computed; the arithmetic tests are for the compressed identities, and the proof of the bridge is given above. Lean 4.36.0 now contains `Yamamura.Research.MarkedCyclotomicCollision`: kernel-reduced exact hard-quarter seed scale, fifth-band comparisons at `p=19`, divisibility data, square-unit Euler certificate, two-digit cell counts, and replay dimensions. Monic resultant multiplicativity, band reduction, Hensel lifts, nonsingular unit character, two-digit congruence formula, recurrence construction, and alternate witness bridge remain unformalized. Local verification: PASS exact Python checker (five resultant pairs, factorization, three norm classes, 19 prefix cells, hard-quarter seed and alternate witness); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No formal status promotion. First remaining formal obligation: use monic resultant multiplicativity and the #106 band reduction to connect the five exact gcds; then Hensel lifts, norm/valuation formula and the two-digit congruence. Replay:

    python3 Yamamura/Research/check_marked_cyclotomic_collision.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The remaining pointwise mathematical obligation is unchanged.