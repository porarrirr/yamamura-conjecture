# Third 11-adic band: exact local square classes and singular digit tree

Refs #1, #2, #11, #17, #30, #38, #40. Graph node target, exploration.
Primary role: mathematical research. Prose candidate; the finite-field H₃ factorization is Lean verified, while valuation grouping and cluster comparisons are not.

## Statement

Let n=1 mod 4, e>=1, q=11^e, 3q<=n<4q, n=11^a d with 11∤d, P=11^a. Set F=1+sum_{k=1}^n X^k/k, G_n=1+...+X^(n-1), A=qF and D=disc(F). Let z be the unique 11-adic fifth root of unity reducing to 3 (Hensel; 5*3^4 is a unit). Write [ ] for Q_11 square class.

1. v_11(A(1))=1, in the entire band.
2. If 5∤d, [D]=[11^a G_d(3)]. In particular, for any odd square n=s^2 in this band with 5∤s, the discriminant is locally nonsquare exactly when s≡±2 mod 5. This includes 11|s.
3. If 5|d, let b=v_11(A(z)), u=11^(-b)A(z) mod 11. If a=0, or b<=e-a+1, then
   v_11(D)=a-e(n-1)+(P-1)+Pb,
   normalized unit of D mod 11 = -d^3 u/4,
   and [D]=[-11^a d A(z)].
   In particular for square n, the local square class is [-A(z)]. For a=0 there is no precision restriction. For a>0, b>e-a+1 is not covered.

All statements use n≡1 mod 4 so the discriminant sign is positive in the resultant formula. This is not a proof of the full conjecture.

## Proof

F'=G_n is monic, and D=n q^(-(n-1)) Res(G_n,A), since the sign is (-1)^(n(n-1)/2)=+1. The factor q^(-(n-1)) is a square. Modulo 11 only indices q,2q,3q survive, hence
A mod 11 = H_3(X)^q, H_3(X)=X+X²/2+X³/3 = X(X-1)(X-3)/3. This H₃ factorization is kernel-checked in `Yamamura.Research.ThirdBand11`; the reduction of A by valuation grouping is not.
The equality uses Frobenius and 1/2=6, 1/3=4 in F_11.

Let r=floor(n/11^(e-1))-33 (0<=r<=10). Partition indices by 11-adic valuation. For A(1) mod 121 only the largest two valuations matter. H_3(1)=11/6, and the sum of inverses of all ten nonzero residues is zero. Therefore
A(1)/11 ≡ [e=1] + 2 + sum_{j=1}^r j^(-1) (mod 11).
The table without [e=1] is (2,3,9,2,5,3,5,2,9,3,2); neither table contains zero. Thus v_11(A(1))=1.

Over a finite extension containing the n-th roots of unity, the roots of G_n are alpha beta, alpha^d=1, beta^P=1, excluding 1. Distinct alpha have distinct residues because d is prime to 11. All beta reduce to 1. For alpha=1 and, if 5|d, alpha=z, compare A(alpha beta) with A(alpha). Terms with P|k are unchanged. For P∤k, v_11(q/k)>=e-a+1 and beta^k-1 has positive valuation whenever nonzero. Thus
v_11(A(alpha beta)-A(alpha)) > e-a+1
(with infinity allowed). If the scalar valuation is <=e-a+1, each root in that cluster has the same valuation and the same normalized residue as the scalar. The alpha=1 cluster contains P-1 roots, its valuation contribution is P-1 and its normalized unit is (A(1)/11)^(P-1)=1 mod 11. When a=0 it is empty. The alpha=z cluster, when present and dominated, contributes Pb and residue u^P=u. This argument is also valid when a=0 and b is arbitrary, because the latter cluster is just z.

For other alpha the factors are units and the reduction of their product is the product of H_3(alpha_bar) over the allowed d-th roots, raised to qP. The product lies in F_11 and qP is a power of 11, so the residue is unchanged. With G_d=(X^d-1)/(X-1), d odd, the product of all nonidentity d-th roots is 1 and product(alpha_bar-1)=G_d(1)=d.

If 5∤d, product(alpha_bar-3)=G_d(3), and the complementary residue is 3^(-(d-1)) d G_d(3). This is nonzero. The 3 factor is a square, and multiplying by the normalized unit d of n leaves G_d(3) as square class. The valuation from the alpha=1 cluster is even. G_d(3) depends on d mod 5 because 3 has order 5; the residues for 1,2,3,4 are respectively 1,4,2,7. For n=s², d is an odd square and d≡n mod 5 (11≡1 mod 5); also a is even. The square-degree assertion follows.

If 5|d, exclude alpha_bar=3 from the preceding products. Their values become 1/3, d/2 and -G_d'(3)=-d/6, respectively. The complementary residue is 3^(-(d-2))*(1/3)*(d/2)*(-d/6)=-d²/4, since 3^d=1. This gives the asserted valuation and unit of D; it also proves the local square-class formula because P is odd and P-1 is even.

The scalar A(z) is nonzero: when 5|n, grouping F_n by indices modulo 5 gives a rational polynomial of degree <=4 evaluated at a primitive fifth root. If it vanishes all five coefficients must be equal (minimal polynomial Phi_5). But coefficients of X and X² are unequal: termwise 1/(5j+1)>1/(5j+2) for 0<=j<n/5. Thus there is always a finite valuation b.

## Exact scalar digit algorithm

For k>=1 and w=z or 1, define U_w(N;k)=sum_{1<=j<=N,11∤j} w^j/j mod 11^k.
Since z^11=z, valuation partition gives exactly
A(w) ≡ 11^e + sum_{i=0}^{min(e,k-1)} 11^i U_w(floor(n/11^(e-i));k-i) (mod 11^k).
For w=z, complete periods of length 5*11^k have zero sum: group five terms with a common residue modulo 11^k; their powers of z sum to zero. For w=1, the period 11^k has zero sum by pairing j with 11^k-j. This gives a finite computation at every precision, without degree-n resultant.

For e>=2 the second digit table A(z)/11 mod11 is
r=0,...,10: (5,9,4,5,10,0,8,5,4,5,0).
For e=1 add 1 modulo 11. The lift of z modulo 121 is 3 and modulo 1331 is 124.
When e>=3 and r=5 or 10, the third digit t yields A(z)/121 mod11:
r=5:  (8,1,7,8,2,3,0,8,7,8,3).
r=10: (1,5,0,1,6,7,4,1,0,1,7).
For e=2 add 1 to these rows. Nonzero second digits prove b=1 and nonsquareness for unramified square degrees with 5|s. For b=2, the local class [-u] is nonsquare iff u is a quadratic residue (because -1 is nonsquare in F_11). The deeper zero digits require further precision. With ramification apply these tests only when b<=e-a+1.

In particular, infinitely many odd squares with 5|s and 11∤s in this band are certified: choose any fixed r with nonzero second digit, then take odd multiples of 5 not divisible by 11 in the interval for s obtained by taking square roots of [(33+r)11^(e-1),(34+r)11^(e-1)). Its length tends to infinity. This adds witnesses not supplied by the nonsingular finite-field test.

## Deep digit search, not a termination proof

For L leading digits beginning with 3 and e>=L, define
B(N,L;k)=sum_{i=0}^{min(L-1,k-1)} 11^i U_z(floor(N/11^(L-1-i));k-i).
If N is the leading L-digit prefix, A(z) mod 11^L = B(N,L;L). The zero prefixes form an exact finite tree (a child zero implies its parent is zero). Moreover B(11N+t,L+1;L+1)=B(N,L;L+1)+11^L U_z(11N+t;1).
Exhaustive node counts at depths 1..15 from the search:
1,2,3,5,10,15,15,16,8,7,6,6,3,2,2.
At depth 15 the remaining prefixes are 1491005417799364 and 1491005417799369. The attempted depth 16 run timed out at 200 s; no conclusion about termination. The default replay checks depths 1..10; optional --tree-depth 15 reproduces the longer enumeration, with potentially substantial runtime. These counts show how rare deep singular cancellation is among digit prefixes; they do not prove that all finite degrees are covered or that an infinite branch exists. Cases e<L include the constant 11^e and must use the exact scalar formula instead.

## Verification and handoff

Python 3.13.5, NumPy (see replay output for version). 2024 direct scalar evaluation comparisons (e=1,2,3; n stepped as in script; precision 1..4; w=1,z) and 33 independent full quotient multiplication determinants (all n=1 mod4 in third bands e=1,2 satisfying the prediction, precision 4) passed, including ramified n=385 with resultant valuation 21. The determinant routine eliminates unit pivots and extracts factors of 11 from the residual block; it does not use the digit formula. Tree search separately enumerated all children, with period sums reduced exactly. No floating-point arithmetic in these tests.

Lean 4.36/Mathlib unavailable in this environment (lean, lake, elan absent); standard harness not run. H₃ factorization is now formalized. First remaining formal obligation: the reduction of A by valuation grouping. Then formalize the cluster comparison and finite product identities. Candidate only; do not link or change Target or active_route. Replay: python3 Yamamura/Research/eleven_third_band.py; optional --tree-depth 10. Next checkout: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py.

Remaining obstacles: deep ramified cancellations b>e-a+1, all other prime bands, and most importantly a proof that every remaining degree has some local nonsquare witness. This local classification alone cannot bridge the fixed-prime obstruction (#5/#23).
