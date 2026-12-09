# Factorwise dyadic squareclasses for all odd composite degrees

Role: mathematical research; mod-8 principal-minor expansion is Lean verified, while Möbius/norm parity are not; target / exploration, issue #1. Extends the prime-power factorwise analysis in #69; the total four-band formula is already in #4/#5/#9 and is not a new result. Related collision obstruction #73. No change to target or selected route.

## Claim and proof candidate

Let n>=9 be odd, M=2^floor(log2 n), b=floor(4(n-M)/M) in {0,1,2,3}, L=lcm(1,...,n). For every d>1 dividing n put P_d=Res(Phi_d,L F_n) (a positive odd integer). Set r_b=3,7,1,5 respectively. Then
\[
P_d\equiv r_b^{[\mu(d)\ne0]}\,5^{[b<3][3\mid d][\mu(d/3)\ne0]}\pmod8.
\]
All brackets denote indicators; the d/3 test is used only when 3 divides d. In particular, in the third quarter b=2 the factors congruent to 5 are exactly d=3s with s squarefree and 3s|n.

Proof: work over Z_(2), let U=M F_n. Since L/M is odd and phi(d) even, Res(Phi_d,U) and P_d have identical residue mod 8. U is congruent to x^M mod 2. For each e|n define N_e=Res(x^e-1,U). Use the multiplication matrix on Z_(2)[x]/(x^e-1) with cyclic shift S. Multiplying by S^(-M) has determinant 1 (e odd). Mod 8 the resulting matrix is I+2A+4B, where A has odd-coefficient shifts -M/2, and +M/2 if b>=2; B has odd-coefficient shifts -3M/4,-M/4, and +M/4 if b>=1, +3M/4 if b>=3. The constant coefficient M vanishes mod 8. Terms with v2(k)<v2(M)-2 vanish as well. For e>1, tr A=0 since e is odd and cannot divide M/2. The principal-minor expansion gives
\[
\det(I+2A+4B)\equiv 1+2\mathrm{tr}A+4\mathrm{tr}B+4e_2(A)\pmod8.
\]
Here 2 e_2(A)=(tr A)^2-tr(A^2); the two same-direction shifts in A^2 have trace zero since e does not divide M. When both opposite shifts are present, e_2(A)=-e times their odd coefficient product, hence odd, and otherwise zero. For B, tr B is odd exactly when e=3 and b<3 (only the -3 shift contributes; both +/-3 shifts occur in the fourth band). Consequently for e>1,
\[
N_e\equiv c_b5^{[e=3][b<3]}\pmod8,\quad c_b=1,1,5,5.
\]
For e=1 directly summing the coefficients of U gives N_1=3,7,5,1 mod8 (the second coefficient in A, when present, is 2/3 mod8). Hence N_1/c_b=r_b.

The exact identity N_e=prod_{d|e} Res(Phi_d,U) and multiplicative Möbius inversion give the claim: the constant c_b cancels since sum_{e|d}mu(d/e)=0 for d>1, and all odd mod-8 units are self-inverse. This also recovers the previously known total formula. Positivity follows from complex conjugate pairing for odd d>1, and oddness from reduction to a monomial mod2.

## New necessary cancellation condition in hard square degrees

Assume n is an odd square >=9 in the third dyadic quarter and 3|n. Then exactly 2^omega(n) nontrivial divisors d have P_d=5 mod8: d/3 is any squarefree divisor of n/3, whose prime support equals that of n. Every other factor is 1 mod8. The known discriminant identity is D_n=n L^(1-n) prod_{d|n,d>1} P_d; both the scalar n and L^(1-n) are rational squares here. Thus a hypothetical square D_n requires the total exponent of every odd prime across the factors to be even.

By the supplementary law (2/p), each marked factor P_d=5 mod8 has an odd number of primes p=3 or 5 mod8 appearing to odd valuation, while each unmarked factor has an even number. If the full discriminant is square, pair these incidences separately for each such prime. This produces a multigraph on divisors d>1: an edge labelled p connects two distinct factors with odd p-valuation. Its odd-degree vertices are precisely the 2^omega(n) marked factors, so there must be at least 2^(omega(n)-1) edges, counted with multiplicity. In particular every marked factor must participate in a collision. A collision can be with an unmarked factor and labels need not be distinct.

There is a further residue restriction. In Q(zeta_d), the residue degree at p is ord_{d0}(p), where d0 is the prime-to-p part of d (take order 1 when d0=1). Since P_d is the norm of L F_n(zeta_d), odd valuation implies this residue degree is odd. Thus for any odd prime q|d with q!=p, p is a quadratic residue modulo q. For marked d, this forces p=1 mod3 unless p=3. If also 3^a<=n<2*3^a for some a>=1, L F_n reduces to a nonzero monomial mod3, so all P_d are 3-adic units. Under this additional hypothesis, every marked vertex in a hypothetical cancellation graph has an incident edge labelled by a prime p=13 or 19 mod24. Each such edge additionally has odd multiplicative order on the prime-to-p part of lcm of its two vertex orders. This is a necessary condition, NOT proof that such collisions never occur; #73 shows general cross-layer isolation is false.

## Independent exact checks

python3 Yamamura/Research/check_composite_factorwise_dyadic.py 257 (Python 3, SymPy 1.14.0). 326 exact integer resultants reduced mod8, independently of the matrix derivation, for every d>1|n, odd 9<=n<=257; all agreed. Also checked the total product for every n in that interval. Marked divisors for n=441: 3,9,21,63; n=3249: 3,9,57,171. The code checks the n=441,p=43 example by evaluating all eight integer resultants modulo 43^2: only d=21 has valuation one (residue 1290=30*43); the other seven factors are units. This directly proves v_43(D_441)=1-(441-1)=-439, so n=441 is certified independently; not claimed to be a new degree beyond existing finite scans.

## Remaining obligations / handoff

Verification: Lean, cache, project unit tests, verify.py NOT RUN (lean/lake/elan absent locally). Prose mathematical proof candidate only, not a formal graph node. First formal goal: determinant principal-minor expansion mod8, followed by cyclic shift traces, multiplicative Möbius inversion, and norm valuation parity. Next run python3 Yamamura/Research/check_composite_factorwise_dyadic.py 257, then lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Pointwise nonsquareness remains open; next mathematical goal is to rule out the necessary collision graph for every hard square n or identify an unavoidable odd-valuation prime outside a cancellation component. No graph/route/target changes.
