# Seventeen-adic unit witnesses for odd square degrees (candidate)

Related: #1 (target), #2 (normalized local resultants), #4/#9 (dyadic quarter), #13/#33 (other primes). This is exploration; the generic geometric Frobenius-resultant compression is Lean verified, while the normalized reduction/table is not.

## Exact claim

Let n=s², s odd, 17^e <= n < 17^(e+1), e>=1, m=floor(n/17^e). For 2<=m<=7 put G_n=1+X+...+X^(n-1), H_m=sum_{k=1}^m X^k/k over F_17, and f_m=m H_m/X (monic). In the finite ring A_m=F_17[X]/(f_m) define R_m(t)=det(multiplication by G_t). The following table classifies the nonzero square classes of disc(F_n) over Q_17; entries are n mod 288 (not s mod 288).

|m|n residues with nonsquare unit|zero norm (not decided)|number of odd s mod 288 witnessed|number of unit s mod 288 witnessed|
|---|---|---|---|---|
|2|none|none|0|0|
|3|9,73,81,121,153,169,217,225,241|none|88|40|
|4|81,145,169,193,225,241,265|none|64|40|
|5|9,25,73,121,153,169,217,265|none|72|48|
|6|9,49,73,81,97,121,153,217,225,241|none|96|48|
|7|49,73,121,169,193,217,241|9,81,153,225|56|56|

All other odd-square residues in these bands have square discriminant in Q_17. The singular cases in m=7 require higher precision. No claim in m>=8.

## Proof of the reduction (also for 17 dividing n)

For any odd prime p, q=p^e, e>=1, q<=n<pq, the polynomial A=qF_n is p-integral; its reduction is H_m(X)^q, m=floor(n/q), because precisely the terms with k=jq survive, and q/k=1/j. For odd n=1 mod 4 the discriminant formula is D_n=n Res(G_n,A)/q^(n-1). For n=s² the prefactor is a rational square. Reduction of the resultant commutes with reduction of coefficients since G_n is monic. Multiplicativity gives Res(G_n,H_m)^q; its quadratic character is unchanged by the odd exponent q. The generic geometric factorization/Frobenius-resultant compression input is kernel-checked in `Yamamura.Research.FrobeniusResultantCompression`; coefficient reduction to `H_m^q` remains unformalized. (Indeed the value itself is unchanged in F_p.) Since deg G_n=n-1 is even, swap the resultant arguments without a sign. Writing H_m=X f_m/m gives Res(G_n,H_m)=m^(-(n-1)) Res(X,G_n) Res(f_m,G_n)=m^(-(n-1)) R_m(n). The factor m^(-(n-1)) is a nonzero square. This argument does not assume p does not divide n: reduction and multiplicativity hold with repeated roots of G_n. If the residue is nonzero, Hensel's lemma for odd p gives the asserted local square class. In particular a nonsquare residue proves D_n is not a rational square. By the published alternating-group containment this proves the classical conjecture in the listed cases; the containment has not yet been linked in Lean.

For p=17 and 2<=m<=7, the following monic factorizations can be checked by multiplication mod 17:
- m=2: X+2.
- m=3: X²-7X+3.
- m=4: (X+3)(X²+4X+7).
- m=5: (X+5)(X+7)(X-8)(X-7).
- m=6: (X-6)(X²+2X-5)(X²-5X+7).
- m=7: (X²+4X+1)(X²+8X+6)(X²-8X+4).

All factors are distinct, irreducible (quadratic discriminants are nonsquares), with no root 0 or 1. Thus in A_m, X^288=1 (17²-1=288), and G_288=0 since X-1 is a unit. Consequently G_(t+288)=G_t. Alternatively the replay checks both identities directly without factorization. The determinant in the power basis of A_m yields the table by modular Gaussian elimination. All possible odd-square residues are 1,9,25,49,73,81,97,121,145,153,169,193,217,225,241,265. Counts are over 144 odd classes or 96 invertible classes respectively. The finite certificate is independently reproducible.

## Densities of these explicit witnesses

Use logarithmic density on odd square roots s, i.e. weight 1/s and normalize by sum over odd s. With t=log n=2 log s, the leading-band condition is t mod log 17 in [log m,log(m+1)). Each odd residue class of s modulo 288 has equal logarithmic weight, even restricted to a union of such geometric intervals: partial summation of the arithmetic progression count gives error O(1/A) on [A,B] for each interval, summable as A grows geometrically. The same argument works for intersections with any fixed finite number of geometric bands; there are O(log X) endpoints up to X and boundedly many endpoints per unit log interval.

The table's witness set in m=3,...,7 has exact logarithmic density
d=sum_(m=3)^7 (c_m/144) log((m+1)/m)/log(17) = 0.1838327483957303, c=(88,64,72,96,56).
For its intersection with the dyadic third quarter [3*2^k/2,7*2^k/4), pairwise equidistribution is sufficient: log 2/log 17 is irrational by unique factorization, so the continuous two-dimensional torus flow is equidistributed (integrate each nonconstant character). Thus the intersection has density d log(7/6)/log 2 = 0.04088301003666049 among all odd square roots, or d among roots in that quarter. This is a geometric band intersection independently of formal verification of the dyadic formula in #4.

For prime square roots use weights log(s)/s and PNT in arithmetic progressions mod 288. On [A,B] with B/A bounded, partial summation of the PNT gives main term log(B/A)/96 for a unit residue and error o(1) uniformly as A tends to infinity. Summing over geometric endpoints up to X incurs o(log X) error. Replace c/144 by (40,40,48,48,56)/96. Density d_prime=0.161997486543075; intersection density =0.036027013282733104. These are densities of this explicit witness subset, not all 17-adic witnesses, and not a proof of independence for three or more primes.

## Concrete difficult example

n=157²=24649, Q=16384, satisfies 3Q/2<n<7Q/4. Leading digits at p=3,5,7,11,13,17 are 1,1,1,1,11,5 respectively. The normalized resultants mod these primes are respectively 1,1,1,1,4,12, so the discriminant is locally square at the first five odd primes, nonsquare at 17. The dyadic square claim additionally uses the candidate formula from #4/#9. The 17 witness is independent of that claim.

There are infinitely many odd square degrees with the same band and residue pattern: at each odd prime p the sequence (X^j,G_j) in the finite quotient by f_m is periodic because X is a unit and the update (a,b)->(Xa,b+a) is invertible. Take a common period L and require s congruent to 157 modulo 2L. The finitely many logarithmic band constraints contain an open neighborhood of log(24649); simultaneous recurrence of the torus flow (pigeonhole principle) gives arbitrarily large translates of a smaller common interval in log n. Their square-root intervals have lengths tending to infinity and contain the required arithmetic progression. This proves existence without assuming joint independence. It does NOT prove infinitely many prime roots with this exact pattern, since the fixed progression may not be coprime to L.

## Reproduction and handoff

Python 3.13.5. The dependency-free finite table and example check: python3 Yamamura/Research/seventeen_adic_square_bands.py. Optional --sympy checks the full normalized polynomial resultants for all odd squares 3<=s<=49 in the six bands, 15 comparisons. Both methods passed locally. The square multiplier m^(-(n-1)) must be included when comparing actual resultant values, not merely characters. Lean/lake/elan unavailable; standard harness and Lean verification not run. First unresolved formal goal: prove the normalized polynomial reduction and combine it with multiplicativity of resultants with G_n monic (including repeated roots); then formalize the finite quotient norm and table via kernel-checked arithmetic. Next command: lake exe cache get && python3 -m unittest discover -s tests && python3 scripts/verify.py. No changes to Target, proof graph or route. The global obstruction remains the degrees not detected by any of these bands, particularly square degrees.
