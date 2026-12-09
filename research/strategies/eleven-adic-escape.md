# An infinite square-degree family escaping 2, 3, 5, 7 but detected by 11

Refs #1 (target, exploration), #2 (general compressed resultant), #4–#9 (dyadic bands). Primary role: mathematical research. Candidate proof; the algebraic resultant factorization for X+X²/2 is Lean verified, but the local family theorem is not.

## Claim

There are infinitely many odd square degrees n for which disc(F_n) is a nonzero square in Q_2, Q_3, Q_5 and Q_7 but is not a square in Q_11. Thus these degrees satisfy Yamamura's conjecture using the published alternating-group containment. This is not a proof for all degrees, and is a degree-family result rather than a novel general local-resultant algorithm. It differs from the simultaneous recurrence that makes all fixed local tests fail: here one additional local test is forced to succeed.

## Normalization

Write G_n=1+X+...+X^(n-1)=F'_n and q=p^a, the largest power of p at most n. A=qF_n has coefficients in Z_(p). For n=1 mod 4 the discriminant identity is
D_n=n q^(-(n-1)) Res(G_n,A).
For odd square n, the prefactor is a nonzero rational square, even when p divides n. Thus a unit square class of R=Res(G_n,A) suffices. This identity follows from the derivative-resultant definition of discriminant, the leading coefficient 1/n, symmetry of resultant (n(n-1) even) and scaling in the second argument.

For a>=1 and q<=n<2q, A mod p is X^q, hence R=1 mod p: the product of roots of G_n is 1 since n is odd. For odd p this guarantees a local square. For 2q<=n<3q and odd p>3, A mod p is X^q+(X^(2q))/2. Frobenius and the root multiset of G_n give
R mod p = Res(G_n, X+X^2/2) = (2^n+1)/(3*2^(n-1)) mod p.
Indeed X^q+X^(2q)/2=(X+X²/2)^q in characteristic p and R is in F_p; the q-power fixes F_p. The product of X over roots is 1, and the product of 2+X over roots of G_n is G_n(-2)=(2^n+1)/3 for odd n. The exact algebraic factorization of Res(G_n,X+X²/2) as 2^(-(n-1))G_n(-2) is kernel-checked in `Yamamura.Research.ElevenAdicQuadraticResultant`; the Frobenius power step and numerical evaluation are not yet formalized. This works for repeated roots too, including p|n.

At p=11, odd square n=s² gives n mod 10 in {1,5,9}. The three normalized residues are respectively 1,0,2. Since 2 is a nonsquare modulo 11, the second 11-adic band and s=3 or 7 mod 10 give a witness. Zero in the middle residue class is inconclusive, not a local square assertion.

## Independent dyadic third-band proof

For Q=2^b, b>=3, suppose 3Q/2<=n<7Q/4, n odd. In (Z/8)[X]/(X^n-1), let y=X^(Q/4); this generates the cyclic group because n is odd. Direct denominator valuation gives
QF_n = y^4 +2y²+6y^6+4(y+y³+y^5) mod 8.
The constant term vanishes; only multiples of Q/4 survive. Multiplication by y^4 is an even permutation, so its determinant is 1. If T denotes multiplication by y, the remaining matrix is I+2B+4C with B=T^(-2)+3T² and C=T^(-3)+T^(-1)+T. All traces of these shifts vanish for n>6. Principal-minor expansion modulo 8 gives det(I+2B+4C)=1+4e_2(B); modulo 2, e_2(B) counts the n unordered pairs of cyclic positions separated by 2 (no duplicates since n>4 and n odd). Thus the determinant is 5 mod 8. The Chinese remainder decomposition (X^n-1)=(X-1)G_n over Z/8 is valid because G_n(1)=n is odd. The X-1 factor contributes A(1)=5 mod 8, so R=1 mod 8. For odd square n the discriminant is therefore a local square at 2. This proves the particular third-band statement needed here without assuming any pending PR.

## Infinitude, no independence conjecture

At the base point take the entire closed real interval [3200,3300]. It lies strictly inside each of these open bands:
- third dyadic: (3072,3584), Q=2048;
- first 3-adic: (2187,4374);
- first 5-adic: (3125,6250);
- first 7-adic: (2401,4802);
- second 11-adic: (2662,3993).

By simultaneous Dirichlet approximation (or the pigeonhole principle on the four-dimensional torus), there are unbounded positive integers t with integers k_p, p=2,3,5,7, such that |t log(11)/log(p)-k_p| tends to zero. For completeness, partition the torus into M^4 boxes of side 1/M and compare M^4+1 multiples; their difference gives an integer t with all distances <=1/M. If these t were bounded along arbitrarily large M, some positive t would give exact integer coordinates, which is impossible already for log(11)/log(2) by unique factorization. Hence p^(k_p)/11^t tends to 1 simultaneously. No rational independence of four logarithms is assumed.

Scale the base interval by 11^t. For sufficiently accurate recurrence it stays strictly inside the corresponding bands with powers 2^(11+k_2), 3^(7+k_3), 5^(5+k_5), 7^(4+k_7), and 11^(3+t), by the positive margins above. (The exponents of 2 and 3 are 11 and 7 at the base, respectively.) The square-root interval [sqrt(3200)*11^(t/2), sqrt(3300)*11^(t/2)] has length tending to infinity, so it contains an integer s=3 mod 10, with n=s² an odd square. The preceding local formulas apply, proving the claim. In particular these witnesses include degrees surviving all four smaller primes, and not merely the dyadic test.

## Checks and handoff

Python direct finite-field Euclidean resultants use the original normalized coefficient list, not the compressed formula. Independent modular Gaussian elimination on the full cyclic matrix checks the dyadic third band. Replay:
`python3 Yamamura/Research/eleven_adic_escape.py 10001`
9 second-band odd squares <=10001 checked, 4 witnesses (289,2809,3249,3969); 15 third-band odd degrees <=129 matched. Base n=3249: R=1 mod 3,5,7 and R=2 mod 11. The first attempt at the closed formula omitted the square factor 2^(n-1); the direct test at n=289 caught it (2 vs 6), and the corrected formula passed. Checks are scoped and do not prove the infinite family.

Lean 4.36 and standard repository checks not run (lean, lake, elan unavailable in execution environment). The resultant of G_n with X+X²/2 is now formalized algebraically. First remaining formal obligation: instantiate it over ZMod 11 and prove the normalization identity. Then formalize cyclic mod-8 determinant and simultaneous approximation, followed by the unbounded square-root interval argument. Start with `lake exe cache get`, then `python3 -m unittest discover -s tests` and `python3 scripts/verify.py`. No formal declaration or linked graph edge claimed. Remaining obstacle: choosing degree-dependent witnesses for every surviving square degree, rather than particular infinite families.
