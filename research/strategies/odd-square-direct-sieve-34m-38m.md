# Direct resultant sieve, odd roots 34,000,003 through 38,000,001

Refs #1 (target/exploration), #151, #166, #195. Primary role: refutation research / exact finite search. No graph, route, Target or Result changes.

## Claim and mathematical certificate

Every odd integer s in the inclusive interval [34000003,38000001] has n=s² and an odd prime p<=173 such that the normalized resultant is a nonzero quadratic nonresidue modulo p. This is an exact computational candidate, not a kernel-checked Lean theorem. No dyadic skips and no supplied polynomial factorizations.

Let G_n=1+X+...+X^(n-1), q=p^e be the largest power of p at most n, m=floor(n/q), and n=p^a d with p not dividing d. As F'_n=G_n, disc(F_n)=n q^(-(n-1)) Res(G_n,qF_n) for odd square n, since n=1 mod 8. The prefactor is a rational square. For e>=1, qF_n is p-integral and reduces to (sum_{j=1}^m X^j/j)^q; for e=0 use F_n itself. All j in the sum are invertible modulo p. Also G_n=(X-1)^(p^a-1)G_d^(p^a) in F_p[X]. If a>0 and the reduced harmonic polynomial vanishes at 1, return zero. Otherwise the contribution at 1 is 1, because its exponent is divisible by p-1, and all p-powerings fix F_p. For e>=1 remove the factor X from the harmonic polynomial, since Res(G_d,X)=1 for odd d. Denote the resulting polynomial by h. The target character is therefore chi(Res(G_d,h)); for e=0 take h=F_n mod p instead.

This implementation works on h directly, unlike the factorwise sieve of #195. It computes (X^d,G_d) modulo h by binary doubling, using G_(2t)=(1+X^t)G_t and G_(2t+1)=G_(2t)+X^(2t). If B=G_d mod h is zero the resultant vanishes (unless h is constant, handled separately). Otherwise reciprocity, evaluation at roots of h and the even degree d-1 give

    chi(Res(G_d,h)) = chi(Res(h,B)) * chi(lc(h))^deg(B).

The Euclidean resultant recurrence is Res(A,B)=(-1)^(deg(A)deg(B)) lc(B)^(deg(A)-deg(A rem B)) Res(B,A rem B). For small p a geometric period L is cached only after checking both X^L=1 and G_L=0 in the quotient. Thus no assumption of irreducibility, separability or a guessed period is needed. Zero outcomes stay undecided, not witnesses. A p-integral rational square cannot reduce to a nonzero nonresidue. This yields the discriminant obstruction, with the published alternating containment and #117 bridge as separate dependencies for the full Galois claim.

## Replay

GCC 14.2.0 (Debian), Python 3.13.5, SymPy 1.14.0. Build without NDEBUG:

    g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/odd_square_direct_sieve.cpp -o /tmp/direct-sieve
    /tmp/direct-sieve 34000003 34200001
    /tmp/direct-sieve 34200003 35000001
    /tmp/direct-sieve 35000003 36000001
    /tmp/direct-sieve 36000003 37000001
    /tmp/direct-sieve 37000003 38000001

All five runs exited 0. Results:

| Odd roots inclusive | Count | Remaining | Largest first witness p | Wall seconds | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|
|34000003..34200001|100000|0|149|4.76|2768|
|34200003..35000001|400000|0|173|17.50|5844|
|35000003..36000001|500000|0|149|10.40|5836|
|36000003..37000001|500000|0|163|9.10|5844|
|37000003..38000001|500000|0|113|18.12|5844|

Total 2,000,000 new odd roots; 59.88 seconds total sieve wall time; upper degree 1444000076000001. Lower degree 1156000204000009. Each run cross-checks 663 exact full quotient determinant character comparisons, 39 odd n from 3 through 79 for every odd prime through 61 (3315 comparisons including repeated controls). No claim that the largest first witness is the least actual p-adic nonsquare prime: singular outputs are not lifted. Local compiled source SHA-256 3534f74ab0d362fe492d6b19441badcb1bd7da28edc1a754ef2989758bd4a457; source transcribed to branch; fresh checkout replay not run.

Independent SymPy exponentiation modulo (X-1)H and exact resultant check of seven selected witnesses (s,n,p,m,residue):

    34047551 1159235729097601 149 105 128
    34532091 1192465308832281 173 44 68
    35939051 1291615386780601 149 118 70
    34225815 1171406412414225 157 78 50
    35055309 1228874689085481 127 2 6
    36700119 1346898734614161 163 71 101
    37693335 1420787503422225 113 6 47

Each residue raised to (p-1)/2 equals -1. The checker does not use the C++ recurrence or its cache; see accompanying Python source.

## Handoff

Lean/lake/elan not installed; git ls-remote failed DNS. Lean 4.36.0, cache, repository unit tests, verifier NOT RUN. First unresolved formal goal: prove the full normalized resultant character reduction including the p^a multiplicities and zero-at-one branch, then the Euclidean leading-coefficient correction and geometric-sum period lemma. Next commands:

    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

This extension is not a pointwise theorem, does not prove the conjecture and does not independently replay earlier intervals. The remaining mathematical target is to prove existence of a degree-adaptive witness (or find a global discriminant argument), rather than assuming that any fixed finite collection of primes covers all odd squares. #158/#163 record obstructions to such fixed-prime arguments.
