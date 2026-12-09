# Fourth-band three-cycle rank certificates (mathematical candidate)

Refs #1 (target, exploration), #2/#151 (normalized resultant method), #26 (shift b=1), #103 (identity and transposition; three-cycles left open). Primary role: mathematical research. This is an extension for entire exponent towers, not a pointwise coverage theorem.

## Exact criterion

Let b be a fixed positive odd integer, p a prime sufficiently large in terms of b, j>=1, and n=(2p^j+b)^2. Then 4p^(2j)<n<5p^(2j), p does not divide n, and n is odd square. Let P(X)=3X^3+4X^2+6X+12, roots alpha_0,alpha_1,alpha_2, and L its splitting field. The polynomial is irreducible (mod 13 it has no root); its discriminant is -24528=16*(-1533), so Gal(L/Q)=S_3. Exclude 2,3,7,73 and finitely many primes specified below. For sigma in S_3 define
```
C_sigma(b)=3 product_i (1-alpha_i^(b^2) alpha_{sigma(i)}^(4b) alpha_{sigma^2(i)}^4).
```
These elements are integral over Z[1/3]; conjugation permutes them equivariantly, and sigma fixes C_sigma. If sigma is a transposition, sigma^2=1 so this is the constant in #103. If sigma is a three-cycle then C_sigma is in the quadratic subfield L^{A_3}; the two oriented constants are conjugate. In particular both are fixed by either three-cycle. C_1 is rational.

Write F_n=1+sum X^k/k and G_n=(X^n-1)/(X-1). The known discriminant identity for n=1 mod 4 is D_n=n Res(G_n,F_n). Reduction of p^(2j)F_n is (X P(X)/12)^(p^(2j)), because 4 is the leading digit and p>4. Frobenius on the roots of G_n preserves multiplicities, so the normalized resultant reduces to Res(G_n,P)/12^(n-1), since Res(G_n,X)=1. As P(1)=25,
```
Res(G_n,P)=3^(n-1) product_i G_n(alpha_i)
           =3^(n-1) * (3/25) product_i(1-alpha_i^n).
```
The omitted factor (1/4)^(n-1)/25 is a square p-unit, and n and p^((2j)(n-1)) are rational squares. At an unramified prime over p with arithmetic Frobenius sigma, alpha_i^n reduces to alpha_i^(b^2) alpha_{sigma^j(i)}^(4b) alpha_{sigma^(2j)(i)}^4. Thus if C_{sigma^j} is a nonzero nonsquare mod p, D_n is nonsquare in Q_p. Conversely a nonzero square residue gives a square in Q_p by Hensel. For all sufficiently large p the band inequalities hold simultaneously for every j>=1 (e.g. p>10b+10). For a fixed b and the ranks below all relevant constants are nonzero, so discard their finitely many bad reduction primes. The signs required to witness every exponent j at the base prime p are exactly:
- identity: C_1;
- transposition tau: C_1 and C_tau;
- three-cycle sigma: C_1, C_sigma, C_sigma^{-1}.

## Exact finite certificates in the splitting field

Let r be a rational prime not dividing 3 or the discriminant and at which P has three distinct roots in F_r. Each labeling is a reduction of the corresponding labeled algebraic roots at a prime of L; this follows from complete splitting and the S_3 action. Evaluate the listed constants there. If every entry in a row is nonzero, replace it by 0 for square and 1 for nonsquare. If a product with exponents in {0,1} were square in L, its reductions at all such primes would be squares, since the entries are units and the valuation of the square root is zero. Its exponent vector would be orthogonal to every row. Hence full binary row rank certifies independence in L. Reversing the root labeling exchanges the oriented three-cycle constants. For a fixed transposition, all three choices of its fixed root give the permissible conjugate reductions.

A pure integer search (trial-division primes, direct enumeration of roots, Euler criterion and XOR elimination) gives:
- b=1: rank 2 for (C_1,C_sigma); here C_sigma=C_sigma^{-1} exactly, since 4b=4 and the formula is symmetric in the two other roots. Rows for (C_1,C_sigma,C_sigma^{-1}) at 47 and 157 have masks 7 and 6 (bits in this order); rank 2 for (C_1,C_tau) as well.
- Every odd b with 3<=b<=1001: rank 3 for the oriented triple and rank 2 for the transposition pair. 26 available split primes <=1000, 2504 retained independent rows, largest prime actually used 509, zero failures.
- The same rank certificates hold on infinite explicit progressions of b: for a seed b>=3, take the lcm of r-1 over the retained rows for that seed. Every positive odd b' congruent to b modulo this lcm gives the identical nonzero entries, hence the same independence. For b=1 the rank-two rows force the all-negative sign vector to be consistent even on its progression, whether or not the two oriented constants remain equal.

Example b=3: for r=47 with roots (5,33,39) the triple is (40,39,9), and reversing the labels gives (40,9,39); for r=131 with roots (44,66,107) it is (28,88,107). Binary masks 3,5,2 have rank 3. The transposition pair has independent rows (40,4) at 47 and (112,10) at 113. No integer factorization of huge constants is needed.

## Chebotarev consequence

Fix b and form M by adjoining to L square roots of all six constants C_tau(b) for tau in S_3. For the certified b all constants are nonzero, and M/Q is finite Galois by equivariance. At a fixed sigma in Gal(L/Q), the relevant constants are fixed by sigma. Every lift to Gal(M/Q) therefore acts on each of these square roots by a sign. On Gal(M/L), independence of k relevant squareclasses gives the full sign cube of size 2^k by Kummer theory. Consequently among lifts of sigma the all-negative condition has proportion 2^(-k), independently of the choice of initial lift. This is conjugation invariant and, away from finite bad primes, is exactly the Legendre-symbol condition above. For b=1 the equal oriented constants give k=2 for three-cycles. For b>=3 in the certificate scope k=3 for three-cycles. In the b=1 progression, the rank-two rows span the all-negative mask 7 (and if rank becomes 3 the entire cube is available). A three-cycle has an order-three lift: any lift g has g^3 in the elementary 2-group, and g^4 is such a lift. Its signs on the fixed radicands are positive, so the all-negative mask is attained whenever it is in the kernel's sign image.

Chebotarev gives exact relative natural prime density of base primes whose local discriminant is nonsquare for every j>=1:
```
b=1:                    (1/6)/2 + (3/6)/4 + (2/6)/4 = 7/24.
odd b=3,5,...,1001:     (1/6)/2 + (3/6)/4 + (2/6)/8 = 1/4.
```
The latter extends to the infinite congruence progressions above; the b=1 progression has a lower bound 1/4. The contribution of three-cycles is respectively 1/12 and 1/24, missing from #103's identity/transposition estimate 5/24. This is density of BASE PRIMES for a fixed shift, NOT a density of degrees and NOT a guarantee of a witness for an arbitrary prescribed n.

## Replay, limitations, and handoff

Run `python3 Yamamura/Research/check_fourth_band_three_cycle_rank.py 1001 1000`. Local exact Python arithmetic: 501 shifts, 2504 retained rank rows, zero failures, max certificate prime 509. Independently ran 384 finite-field norm comparisons with SymPy 1.14.0, for irreducible cubic primes in the listed scope, b=1,3,...,15 and j=1,...,6, comparing the direct exponent n to the three-cycle residue. The two local test portions passed separately; the newly committed combined script has not been run from a fresh repository checkout. No Lean/lake/elan binaries in the authoring environment. Cache, project unit tests, Lean, and verifier NOT RUN. First formal goal: the Frobenius exponent identity for the cubic roots (including reduction of sigma^(2j) modulo the cycle order); then resultant squareclass bridge and finite-field rank certificates. Chebotarev/Kummer is a separate analytic dependency. Next `lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py`.

The new theorem narrows the missing fourth-band Frobenius type for these structured degrees, but does not eliminate the key pointwise obstruction: a general odd square is not necessarily of the form (2p^j+b)^2 for a base prime in a certified family with fixed b. Also no proof is supplied that every odd b has rank 3 (b=1 disproves that unrestricted statement). The fixed Target, proof graph and active route remain unchanged.
