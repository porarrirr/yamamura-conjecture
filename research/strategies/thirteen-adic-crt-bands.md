# Complete nonzero thirteen-adic character counts by CRT

Refs #1 (target, exploration), #2, #33; compare concurrent #36 and #37. Primary role: mathematical research. Candidate prose proof and exact computation; the generalized CRT lift is Lean verified, while finite-field character certificates are not. No changes to the fixed target, graph or active route.

## Claim and proof

For odd s, n=s², q=13^e<=n<13q with e>=1, m=floor(n/q), let H_m=sum_{j=1}^m X^j/j over F_13 and G_n=sum_{j=0}^{n-1} X^j. The derivative F'_n=G_n and the leading coefficient 1/n give disc(F_n)=n q^(-(n-1)) Res(G_n,qF_n), with positive sign. The prefactor is a rational square. Reduction of the integral normalized resultant is Res(G_n,H_m)^q=Res(G_n,H_m), since qF_n mod 13=H_m^q. This is valid also if 13 divides n.

The two bands omitted in #33 factor as H_m = X f g / m, with the following monic factors in ascending coefficient order:

* m=9: f=(-2,0,4,1), g=(2,1,-4,-3,2,1).
* m=11: f=(-6,-6,3,-2,1), g=(-4,2,-1,-2,5,-6,1).

The script checks the polynomial identities coefficientwise. Each quotient F_13[X]/f or /g is a field: the script certifies an element whose successive powers visit all 13^d-1 nonzero coefficient vectors exactly once. Every nonzero element is therefore invertible. In the three primitive-root cases the generator is X; in the degree-six case it is X+1. For each factor let alpha=X mod factor and o=ord(alpha), T=lcm(2,o). The character of its resultant contribution equals the field quadratic character of G_n(alpha)=(alpha^(s²)-1)/(alpha-1), including zero. Indeed the norm of a nonzero field element to F_13 raised to the sixth power equals that element raised to (13^d-1)/2. The factor X contributes G_n(0)=1, and the scalar 1/m contributes a square because n-1 is even. Hence the product of the two characters decides the nonzero unit test. This is exact even for ramified n. All exponent computations in the code have safe integer bounds (largest enumerated local modulus 1206702; squared values below 2^53).

## CRT aggregation (general reusable lemma)

For two periodic functions A,B valued in {-1,0,1} with even periods T,U, let g=gcd(T,U), M=lcm(T,U). For each odd residue r mod g, let A_r(i) count odd residues a mod T with a=r mod g and A(a)=i, and similarly B_r(j). Then the number of odd residues s mod M with A(s)B(s)=k is exactly sum_{r,i,j:ij=k} A_r(i)B_r(j). The generalized Chinese remainder theorem gives one residue mod M for each compatible pair, and no residue for incompatible pairs. The existence and uniqueness modulo `lcm(T,U)` of such a lift is kernel-checked in `Yamamura.Research.ZModCRT`; the finite counting bijection is not yet formalized. This avoids enumeration of M, using O(T+U+g) work after field tables are generated. A zero is not declared a local square, and remains unresolved by this test.

Exact table:

| m | root orders | g | M | negative | zero | positive |
|---|---|---:|---:|---:|---:|---:|
|9|2196, 371292|12|67946436|16975308|0|16997910|
|11|28560, 603351|42|820557360|204934848|2040|205341792|

Every count row sums to M/2. The odd-period root order 603351 is lifted to even period 1206702 before counting. In particular the two bands require checking only 2196+371292 and 28560+1206702 individual residue classes (half of these are odd), rather than 33,973,218 and 410,278,680 odd residues of the product periods.

## Density consequence and relation to concurrent work

Using the pairwise logarithmic-phase equidistribution and fixed congruence class weighting argument in #33, the density contributions of the two missing bands among odd s (harmonic weights 1/s) are respectively (2*16975308/67946436)*log(10/9)/log(13) and (2*204934848/820557360)*log(12/11)/log(13). These are approximately 0.020524853674977 and 0.016944708856307. Combining with the ten-band table of #33 gives beta approximately 0.249253025791493. The dyadic criterion plus all twelve nonzero 13-adic bands thus gives a certified logarithmic density of approximately 0.833039562594758, using the dyadic unresolved fraction log(7/6)/log(2). This numerical consequence depends on the prior table and pairwise density proof in #33; it is not a claim of natural density. The exact two new band counts are independent of those prior counts.

Concurrent #36 proposes a stronger, zero logarithmic density of possible square-degree exceptions with unbounded prime sets. Its argument is not assumed here. The contribution here is an exact, degree-specific finite criterion, including a computationally efficient general CRT counting lemma and the two previously omitted bands, rather than an improvement on the strongest proposed asymptotic result. A singular result in band 11 requires a separate valuation analysis. No uniform bound on witness primes is established.

## Reproduction and handoff

Replay: node Yamamura/Research/thirteen_adic_crt_bands.js

Node v22.16.0: both exact tables reproduced, 4 independent full-degree finite-field Euclidean resultant checks for odd 3<=s<=75 in bands 9 and 11 matched; 3.00 s, peak RSS 58908 KB on this run. The direct checks use the full normalized coefficient arrays and Euclidean resultant, rather than field character lookup. The first coefficient-factor check had a scalar-normalization error, caught by the assertion and corrected before the successful run. No Lean/lake/elan installed; cache, standard tests and verifier NOT RUN. The generalized CRT lift is now formalized. First remaining formal obligation: the finite odd-residue counting bijection, followed by the norm-character/resultant bridge and independently checkable finite-field certificates. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py.

Remaining mathematical obligation: exclude every degree surviving the local tests, including isolated exceptions of logarithmic density zero. The general aggregation lemma can reduce the cost of other small-prime local character tables but by itself cannot establish universal prime coverage.
