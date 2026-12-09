# Frobenius-period transfer for shifted square degrees

Refs #1, #2, #14, #18; graph node target, exploration. Primary role: mathematical research. Candidate proof; the generic geometric Frobenius factorization/resultant compression is Lean verified, while multiset transfer and exact certificates are not. This extends the negative-shift m=3 case of #18 to a general transfer with independent fourth-band square classes.

## General transfer

Let a >= 2 and b be nonzero integers, a+b odd. Set m=a^2 if b>0 and m=a^2-1 if b<0. Put d=(a+b)^2, L=lcm(1,...,m), H_m=sum_{j=1}^m X^j/j, B_m=L H_m and G_j=1+X+...+X^(j-1). Write C=Res(G_d,B_m) (an integer), and lambda=L/m. Let p>m be an odd prime with B_m(1) and C nonzero modulo p. Let e>0 be a multiple of lcm(1,...,m-1), and q=p^e. Assume a q+b>0 and m q^2 <= n=(a q+b)^2 < (m+1)q^2. These size conditions hold for all sufficiently large e with a,b,p fixed.

Then disc(F_n) is a nonzero p-adic number and has the same square class in Q_p as C. In particular if the Legendre symbol (C/p)=-1, it is not a square over Q.

Proof. A=q^2 F_n is p-integral since n<p^(2e+1). Its reduction modulo p is H_m(X^(q^2)): only the terms with indices j q^2, 1<=j<=m, survive. The normalized resultant R=Res(G_n,A) therefore reduces to Res(G_n,H_m). Indeed Frobenius to the power 2e permutes the multiset of roots of G_n. The underlying geometric factorization and Frobenius-resultant compression are kernel-checked in `Yamamura.Research.FrobeniusResultantCompression`; the multiset permutation statement itself remains unformalized. For completeness, when n=p^s u with p not dividing u, the nonidentity u-th roots occur with multiplicity p^s and 1 occurs with multiplicity p^s-1, so this assertion includes ramified n.

By resultant symmetry (n-1 is even) and B_m=L H_m, over an algebraic closure of F_p we have
```
R = L^(-(n-1)) lambda^(n-1) prod_{B_m(t)=0} G_n(t)   (mod p).
```
Roots are counted with multiplicity. At t=0, G_n(t)=G_d(t)=1. Every nonzero root t of B_m has degree at most m-1 over F_p, since B_m has the factor X and B_m/X has degree m-1. Thus t is fixed by Frobenius^e, because its degree divides e. As t is nonzero, t^(q-1)=1, so n=(a q+b)^2 is congruent to d=(a+b)^2 modulo the multiplicative order of t. By the assumption on B_m(1), none of these roots is 1, hence G_n(t)=(t^n-1)/(t-1)=G_d(t). This argument does not require squarefreeness of B_m mod p. Applying the product formula to C proves the exact congruence
```
R = L^(-(n-1)) lambda^(n-d) C   (mod p).
```
The displayed multipliers are squares since n,d are odd. By C nonzero mod p, R is a unit. Since F_n'=G_n, its leading coefficient is 1/n, and n is an odd square, the discriminant identity is disc(F_n)=n q^(-2(n-1)) R, with positive sign. Its prefactor is a rational square. Hensel's lemma for odd p identifies the unit square class of R with that of its reduction. This proves the claim.

## Seven independent fourth-band classes

Take a=2 and c in {3,5,7,11,13,17,23}, b=c-2. Then m=4, L=12, B=12X+6X^2+4X^3+3X^4, lambda=3, e a positive multiple of 6 and d=c^2. For every prime p>=7, the band conditions hold for all such e since b<=21 and q>=7^6. In detail, n=4q^2+4bq+b^2 and 4bq+b^2<q^2 when q>=7^6. Also B(1)=25, so the root 1 is excluded.

Define C_c=Res(G_(c^2),B). Exclude the finitely many primes dividing the product of these seven nonzero integers. The exact local criterion for each degree n=(2 p^(6k)+c-2)^2, k>=1, is that disc(F_n) is a nonsquare in Q_p iff (C_c/p)=-1. The first two constants are 203832571 and 38157987019164452131637275.

The following diagonal valuation parity certificate establishes independence of the seven classes in Q^*/Q^{*2}. Columns are c, rows are the indicated primes; entries are v_r(C_c) mod 2.
```
         3 5 7 11 13 17 23
73       1 0 0  0  0  0  0
11       0 1 0  0  0  0  0
211      0 0 1  0  0  0  0
67       0 0 0  1  0  0  0
131      0 0 0  0  1  0  0
137      0 0 0  0  0  1  0
47933    0 0 0  0  0  0  1
```
All entries computed exactly by integer resultants in the accompanying script, rather than requiring full factorization. In particular no nonempty product of the constants is a rational square.

By quadratic reciprocity, each character p -> (C_c/p) on primes outside the exceptional finite set is a quadratic Dirichlet character (with a common modulus, obtained from the squarefree kernels). Their products for nonempty subsets are nonprincipal by the squareclass independence. On the units modulo the common modulus the simultaneous character homomorphism to {+1,-1}^7 is surjective: otherwise a nontrivial product would vanish as a character (be identically +1). Every sign vector thus occurs in equally many reduced residue classes. The prime number theorem in arithmetic progressions implies each sign vector has relative prime density 1/128. Consequently **127/128 of primes, in relative asymptotic density, certify at least one of these seven infinite shifted-square families**, uniformly for every k>=1 for that family. This is a prime density, not a density of square degrees or a coverage assertion for arbitrary n.

For each qualifying fixed p and any c it certifies, infinitely many of the resulting degrees also lie in the hard dyadic third quarter of #4–#9. Indeed
```
log_2 n = 2 + 12k log_2 p + 2 log_2(1+(c-2)/(2p^(6k))).
```
The perturbation tends to zero and 12 log_2 p is irrational by unique factorization. Equidistribution of irrational rotations gives asymptotic fraction log_2(7/6)>0 of k satisfying 3/2 <= n/2^floor(log_2 n) < 7/4. This dyadic interval assertion does not depend on the validity of the candidate mod-8 classification. The p-witness then implies the desired S_n statement for these degrees using the published alternating-group containment (Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39), not yet formalized here.

## Verification and handoff

Replay: python3 Yamamura/Research/shifted_square_transfer.py

Python 3.13.5 / SymPy 1.14.0: seven exact integer resultant certificates; all 49 valuation parities verified; 17,164 finite-field multiplication-determinant comparisons (all primes 7..10000, seven shifts, e=6,12, including zero residues); 17 independent full-degree modular Euclidean resultants for p<=31, e=1, whenever the fourth band applies. The latter compare the normalized coefficients before Frobenius compression with the cubic quotient determinant, without assuming the periodic transfer. Among 1,214 eligible primes <=10000, 1,199 have at least one negative character. Local replay 25.676 s, peak RSS 132368 KiB. These finite checks do not establish the asymptotic density theorem; that follows from the independence certificate and PNT in AP as above.

Lean 4.36.0 / Mathlib and repository harness NOT RUN: lean, lake, elan absent; git ls-remote failed with 'Could not resolve host: github.com'. The geometric Frobenius-resultant compression is now formalized. First remaining formal goal: the root multiset Frobenius permutation including p|n, then the finite extension degree bound for roots of B_m/X and the resultant congruence. Next command in a Lean-equipped fresh checkout: lake exe cache get; then python3 -m unittest discover -s tests; python3 scripts/verify.py. The seven exact resultant parity certificates should be ported to a small integer recurrence / determinant certificate before any formal claim. PNT in AP is only needed for the prime-density corollary, not for each explicit family.

## Remaining obstruction

Arbitrary square roots need not be near 2 p^(6k) for any p, and even high relative prime density does not prove a witness for each square n. Thus this is an unconditional arithmetic family candidate and a general transfer principle, not a proof or refutation of the full conjecture. Next: investigate whether a growing number of independent C_c classes and more flexible congruence conditions on sqrt(n) can force a witness for a prescribed n, rather than for a selected tower. Do not infer universal coverage from the seven-class density. No changes to Target, Result, proof graph, or active route.
