# A 23-adic odd-orbit certificate in bands 7, 13, 17 and 19

Refs #1 (target/exploration), #2, #21, #38, #86. Primary role: mathematical research; the band-19 finite digit table is Lean verified, while p-adic orbit reduction is not. No change to Target, graph or active route. All claims are mathematical candidates, not Lean-certified.

## Statement

Let n be odd, 11 | n, 23 not dividing n, e=floor(log_23 n)>=2,
m=floor(n/23^e), r=floor(n/23^(e-1)) mod 23. Put A=23^e F_n,
G=1+X+...+X^(n-1), H_m=sum_{j=1}^m X^j/j in F_23[X].

The following cases have exactly one singular root orbit, of size one:
- m=7, provided 6083 does not divide n;
- m=13, provided 476404878956963 does not divide n;
- m=17, provided neither 6083 nor 3218171 divides n;
- m=19, with no extra restriction.

In these cases, v_23(disc(F_n))=1-e(n-1) except for the pairs (m,r)=(7,15),(13,0),(13,13). Thus the discriminant is nonsquare. For these three pairs, if e>=3, v_23(disc(F_n))=2-e(n-1) exactly; the unit criterion below supplies further witnesses. (No assertion about third digits for e=2, where the constant term contributes.)

In particular every odd square n=s² with 11|s, 23 not dividing s, and leading base-23 digit 19, e>=2, satisfies Yamamura by the published alternating-group containment theorem. For every sufficiently large e the s interval [sqrt(19*23^e),sqrt(20*23^e)) has length tending to infinity, so contains s≡11 (mod 506) and hence gives infinitely many square degrees. Indeed 506=2*11*23, so s≡11 is odd, divisible by 11 and not by 23. This result is pointwise within the stated band, not density-based.

## Proof candidate

The derivative is G and G(X)(X-1)=X^n-1. Since 23∤n, the n-th roots of unity are unramified and their reductions remain distinct. Reduction of A is H_m(X^(23^e))=H_m(X)^(23^e). Thus a nonidentity root is singular iff its reduction is a root of H_m. Unramified Frobenius orbits contribute their degree times the common integral valuation to Res(G,A). The discriminant formula is
disc(F_n)=(-1)^(n(n-1)/2) n 23^(-e(n-1)) Res(G,A).
The discriminant valuation therefore equals the sum of the singular orbit valuations minus e(n-1), and e(n-1) is even.

The following table gives (irreducible degree, exact multiplicative order) of all factors of H_m/X; the factors have multiplicity one in H_m. The factorization itself is H_m/X=(1/m)*product of the monic factors. All arithmetic and irreducibility/order tests are in the replay.

|m|linear root a|degree/order pairs|
|---|---|---|
|7|13|(1,11), (2,176), (3,6083)|
|13|2|(1,11), (11,476404878956963)|
|17|8|(1,11), (2,88), (3,6083), (5,6436342), (5,3218171)|
|19|4|(1,11), (6,18504486), (11,952809757913926)|

A factor contributes iff its order divides n. As n is odd, the even orders are automatically excluded. The stated hypotheses exclude the remaining odd orders other than 11. In particular in band 19 both nonlinear factors have even order; no degree or residue assumption on the odd n beyond those stated is needed. The unique singular root is the 23-adic Teichmuller lift t of a; t^11=1.

For k<=e define L=floor(n/23^(e-k+1)), so L=23m+r for k=2, and L=23²m+23r+s for k=3, where s is the third base-23 digit. Then in Z/23^kZ
A(t) = sum_{i=0}^{k-1} 23^i sum_{1<=j<=floor(L/23^(k-1-i)), 23∤j} t^j/j.
To see this, group the original denominators as 23^(e-i)j, retain only i<k, and use t^23=t; the constant 23^e vanishes. We can take t=a^(23^(k-1)) mod 23^k, because a^(23^k)≡a^(23^(k-1)) mod 23^k by Fermat and induction; reduction is a and this is the unique Teichmuller lift. Each inner j is a unit. All calculations are on integers modulo 23^k, not floating-point.

For k=2 the residue A(t)/23 mod 23 by r=0..22 is:
- m7: 20,22,12,2,8,6,15,20,5,8,4,9,13,15,3,0,8,22,15,22,13,10,1.
- m13: 0,8,16,19,12,10,22,13,3,21,12,4,20,0,22,14,22,10,18,15,7,6,2.
- m17: 21,10,12,15,10,1,10,6,1,14,11,8,9,4,3,17,7,21,22,9,16,8,18.
- m19: 9,22,2,10,11,5,8,15,5,18,5,10,13,17,22,10,11,8,12,9,16,12,3.

For k=3 on the three exceptional pairs, A(t)/23² mod 23 by s=0..22 is:
- (7,15): 8,21,2,6,22,9,10,8,14,22,19,17,20,10,1,16,22,21,10,21,20,12,11.
- (13,0): 22,7,15,18,11,9,21,12,2,20,11,3,19,22,21,13,21,9,17,14,6,5,1.
- (13,13): 2,11,20,9,4,19,21,8,14,17,4,18,13,2,21,12,21,19,5,16,7,3,10.

None of these 69 entries is zero. This proves the exact valuation two, not just a lower bound.

## Unit witnesses in the exceptional cells

Assume n is an odd square, and the unique singular root hypothesis above. Set C_n=Res(G/(X-a),H_m) in F_23 (division in F_23[X]). Then the normalized unit of the discriminant has quadratic character equal to that of C_n*(A(t)/23² mod 23). Indeed n is a nonzero square, the sign is positive, and the nonsingular product reduced modulo 23 is C_n^(23^e)=C_n.

There is an inexpensive exact computation of C_n without constructing G of degree n. Write H_m=(1/m)X(X-a)h(X) with monic h. At all n-th roots other than 1,a, multiply the factors to obtain
C_n = -m^(-(n-2)) * n/(a²(a-1)) * Res(G,h)/h(a).
Here the product of the remaining roots is a^(-1), and their product of (z-a) is -G'(a)=-n/(a(a-1)), since n is odd. Also Res(G,h)=product over roots beta of h of (beta^n-1)/(beta-1), with no beta=1 for m=7,13 (verified by the factor/order table). In the unique-root cases the denominators are nonzero. Consequently C_n depends only on n modulo lcm(22,23,all factor orders). In particular for m=7,13, choose n congruent to 121 modulo that modulus. This automatically satisfies the order exclusions, and direct modular determinants give C_121=3 for m7 and 15 for m13. The following third-digit s yield negative Legendre symbol:
- (7,15): 1,4,6,8,9,10,11,12,13,16,17,18,19,20,22.
- (13,0): 3,5,7,8,11,15,17,20,22.
- (13,13): 0,3,4,7,10,11,12,13,15,19,21.

Each cell gives infinitely many square degrees: take odd square roots congruent to 11 modulo the fixed period (lcm including 22,23); the square-root interval of the fixed three-digit cell grows unboundedly with e. No assertion for excluded n, or for even-valuation units outside the listed residue class, is made.

## Reproduction / handoff

Run node Yamamura/Research/check_twenty_three_adic.js (standalone, no dependencies). The exact same replay function ran in the hosted JavaScript environment before upload: 13 irreducibility and exact-order certificates, 92 second-digit cells, 69 third-digit cells, 107 direct independently summed normalized evaluations at e=2,3, four independent finite-field multiplication determinants for n=121. Orders use BigInt; all other intermediate products are safely below 2^53. In addition independently obtained all factorizations/orders and the four C_121 values using SymPy in the container. These checks validate finite certificates, not a universal Lean theorem.

Lean/cache/unit tests/verifier NOT RUN: lean/lake/elan absent in local container. The first unresolved formal goal is the unramified root reduction and unique singular orbit resultant valuation; use the existing #2/#21/#38 framework then formalize the finite order certificates and digit identity. Run lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Do not merge before required verification/review. The pointwise existence of some nonsquare witness for arbitrary odd square degrees remains open; this fixed prime cannot by itself resolve the conjecture.
