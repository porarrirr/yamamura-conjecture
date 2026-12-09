# Reciprocal finite-logarithm obstruction above the degree

Role: mathematical research, #1 / target / exploration. Related #71/#82/#139 (below-degree reciprocal tails) and #84/#91 (above-degree relative multiplicities). No graph, route or Target change.

## Claims (mathematical candidates)

Let n>1 be odd, p=n+r prime with r>=2 even, and F_n=1+sum_{k=1}^n X^k/k. Put
B_r(X)=1+X^r+sum_{j=1}^{r-1}(X^j+X^{r-j})/j,
L=lcm(1,...,r-1), P_r=L B_r in Z[X].
For every nontrivial n-th root z in an algebraic closure of F_p,
F_n(z)+z^r F_n(z^{-1})=B_r(z).
Indeed the complete finite log T=sum_{k=1}^{p-1}X^k/k satisfies T(z)+z^p T(z^{-1})=0 by replacing k with p-k. The omitted terms of F_n are -sum_{j=1}^{r-1}z^{p-j}/j. Since z^p=z^r, substitution proves the formula. This includes the constant terms absent from below-degree harmonic tails.

**Odd torsion nonvanishing.** B_r has no complex root of unity of odd order. For order 1 this follows by positivity at 1. For r=2, B_2=(1+X)^2. For r=4, 3B_4=3+4X+3X²+4X³+3X⁴; mod 2 forces order 3 for any odd-order zero, and at a primitive cube root w its value is -4w², nonzero.

For r>=6 let J be the largest power of 2 strictly below r; J>=4 and J<r<=2J. Work in the localization at a prime over 2 of the ring of integers containing an odd-order root z. Reduction preserves its order (roots of X^d-1 are distinct mod 2 for odd d). In J B_r(z) the only nonzero mod-2 terms are z^J+z^{r-J}. If zero, the order divides r-2J; hence z^r=z^{2J} exactly, not just mod 2. Now J B_r(z)/2 is integral at 2. Its mod-2 expression is z^J plus z^{J/2}+z^{3J/2} if r<=3J/2, and just z^J otherwise: the j=J term gives z^J, the j=J/2 and (if present) 3J/2 terms give identical pairs, all other terms and endpoints vanish. The second possibility is nonzero. The first can vanish only for order 3, since z^{J/2} then solves U²+U+1=0. Moreover r=2J mod 3, so r is not divisible by 3.

For a primitive cube root w, if r=3t+1 then
B_r(w)=(1+w)[1+sum_{i=0}^{t-1}(1/(3i+1)-2/(3i+2)+1/(3i+3))].
Each bracketed summand is positive by strict convexity of 1/x. If r=3t+2 then
B_r(w)=(1+w²)[1+sum_{i=0}^{t-1}(-2/(3i+1)+1/(3i+2)+1/(3i+3))-2/(3t+1)].
For t=0 the scalar is -1; for t>=1 its first summand is -7/6 and all subsequent summands and the last term are negative. Thus neither case can vanish. This proves the claim.

**Uniform fixed-gap exclusion.** Define the nonzero integer
N_r=product_{f=1}^r Res(P_r,X^(r^f-1)-1).
If F_n(z)=F_n(z^{-1})=0, then P_r(z)=0 and its residue degree f over F_p is at most r (p>r so L is a unit). Since z^p=z^r, z^(r^f-1)=1. Consequently p divides N_r. Nonvanishing of N_r follows from odd-torsion nonvanishing, since r is even. Thus for each fixed r only finitely many p can have simultaneous reciprocal zeros. This also excludes singular factors on every inversion-stable Frobenius orbit at such p. For an arbitrary inverse-stable orbit of size f, the simpler degree obstruction f>r suffices without a resultant. For a rough explicit bound, all complex roots of P_r have modulus <=3 (each nonleading coefficient divided by L is <=2). Hence |Res(P_r,X^D-1)| <= L^D (3^D+1)^r for D=r^f-1; this gives an explicit, albeit enormous, threshold.

**Sharper computable certificate.** A simultaneous zero forces P_r(z)=P_r(z^r)=0 because z^r=z^p and coefficients are in F_p. Let U_r=P_r(X^r) mod P_r over Q. Its denominators have prime factors only dividing L, since polynomial division uses only the leading coefficient L. If Res(P_r,U_r) is nonzero, its numerator is an alternative exceptional-prime certificate. Exact rational computations find nonzero resultants for even r=2..24 (the larger independent control run timed out after producing these resultants; no claim about its remaining checks). For r=2,4,6 we additionally close every candidate prime, without a cutoff:
- r=2: numerator 16, so no odd candidate.
- r=4: numerator 2^15*17^2*53^2. At p=17 the gcd(P_r,X^(p-r)-1) is X-1; at 53 it is 1.
- r=6: numerator is the square of the product of 13,97,197,349,467,7109,59263,115757,2436241987 (all trial-division prime). Only p=97,349 have a nontrivial odd-order candidate: gcd polynomials X²-25X+1 and X²+112X+1 respectively. F_91 mod the former is -32X-8; F_343 mod the latter is 63X+139, both coprime to the gcd. At 197 only X-1 occurs; all remaining candidates give gcd 1.
Thus for every odd n>1 and prime p=n+2,n+4,or n+6, no nontrivial n-th root can be a simultaneous zero of F_n and its reciprocal. These are exact reciprocal exclusion statements, not global discriminant nonsquareness.

## Verification and remaining mathematical obstruction

Local Python/SymPy 1.14.0: exact rational remainder resultant for r=2..24, with subsequent larger controls timed out. Independent completed replay r=2..12, primes <=101: 132 finite-field identity/gcd comparisons (zero actual collisions), 48 integer cyclotomic gcd comparisons, all pass. Exact extra candidate calculations for r=4,6 as above. Replay: python3 Yamamura/Research/check_above_degree_reciprocal_gap.py 12 101. Lean/lake/elan unavailable; git clone DNS failed. Lean/cache/project tests/verify.py NOT RUN. First formal goal: finite-log reciprocal identity at an nth root (pair k with p-k); then 2-adic odd-torsion lemma and resultant divisibility. Next lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. A nonzero resultant may still have square character, and excluding inverse pairs does not exclude odd-degree isolated singularities or cross-order cancellations. No complete proof of Yamamura or pointwise witness selection is claimed.
