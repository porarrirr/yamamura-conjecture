# Variable prime-square second-band certificates through s=100,000,001

Refs #1 (target/exploration), #151/#92 (second-band formula), #206/#213 (previous independent coverage), scope https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7541767332. Primary role: refutation research. No graph, active route or fixed Target edits.

## Exact claim and mathematical reduction

For every odd integer s in [291,100000001], there exists a prime p>=5 satisfying 2p²<=s²<3p² and Legendre(3(2^(s²)+1),p)=-1. This is an exhaustive integer calculation, not an asymptotic theorem. It differs from #213 (exponent one) and #206 (fixed small primes, varying exponents). For e=2, p<s<2p, so p cannot divide s. With n=s², G_n=1+X+...+X^(n-1) and q=p², the identity q^(n-1) disc(F_n)/n=Res(G_n,qF_n) holds since n=1 mod4. The scalar on the left is a rational square. Modulo p, qF_n=(X+X²/2)^q; by multiplicativity, reciprocity and G_n(0)=1, the normalized resultant reduces to (1/2)^(n-1)(2^n+1)/3. This is nonsquare when the tested symbol is -1. The leading scalar and the factor 9 are squares. A zero is never counted as a witness. This transfer uses #151, not an additional formal declaration here.

## Reproducible finite test

g++ (Debian 14.2.0-19) 14.2.0, exact uint64_t calculations. All products before modular reduction fit: n<=10000000200000001 and p<=70710678; p² and 3p² below 2^64. The checksum intentionally wraps modulo 2^64. Sieve every prime <=floor(hi/sqrt(2)) using an exact integer binary search. For each odd s visit all admissible primes in descending order until a negative Euler criterion occurs or the interval is exhausted. No dyadic skips, no probabilistic primality test.

    g++ -O3 -std=c++17 Yamamura/Research/check_band_two_square_exponent2.cpp -o /tmp/band2-e2
    /usr/bin/time -f 'elapsed=%e peak_kib=%M' /tmp/band2-e2 3 100000001

Observed: lo=3 hi=100000001 checked=50000000 survivors=35 queries=99991200 zeros=226 maxtries=26 worst=63031757 maxp=70710649 hash=13591453808971113164. Elapsed 24.72 s, peak 26632 KiB. All 35 survivors were s=3,5,7,9,11,13,15,19,23,25,27,31,33,39,41,43,47,49,51,53,55,59,61,69,71,83,101,109,131,195,207,211,263,277,289. Consequently 49,999,965 roots have e=2 certificates; 29,000,000 odd roots exceed #213's upper endpoint 42,000,001 (relative to the inspected PRs, not a claim of exclusive coverage). An independent ascending-prime odd-only sieve using binary Jacobi and unreduced exponent checked 499,856 roots in [291,1000001] with zero survivors and 1,001,402 queries. Its full-range run timed out, so independent full-range verification is NOT claimed.

## Small controls

For the 33 survivors s>=7, an independent SymPy prime enumeration and Euler test in band 2 with e=1 gave these (s,p) pairs:
(7,19),(9,37),(11,43),(13,61),(15,83),(19,127),(23,191),(25,211),(27,251),(31,337),(33,367),(39,523),(41,563),(43,631),(47,739),(49,811),(51,887),(53,941),(55,1039),(59,1163),(61,1259),(69,1601),(71,1697),(83,2339),(101,3407),(109,3967),(131,5737),(195,12721),(207,14293),(211,14851),(263,23071),(277,25583),(289,27919).
For s=3,5, direct exact rational SymPy discriminants (using discriminant of 1+sum X^k/k and integer isqrt on its reduced numerator) returned nonsquare numerators for both n=9 and n=25. These are arithmetic controls, not formalized. s=1 is trivial Galois group. Thus the combined arithmetic evidence covers all odd square n<=10000000200000001. The e=2-only pointwise statement without lower bound is refuted, e.g. s=289 (complete eligible-prime search).

## Remaining obligation and handoff

No implication for s>100000001. In particular no theorem that every sufficiently large s admits the e=2 witness. It would suffice to prove the pointwise existence of p in (s/sqrt(3),s/sqrt(2)] with the negative character, but prime existence in that interval alone does not control the character. The empirical maximum 26 trials is not a uniform upper bound. A proof must control the correlated function of s² modulo p-1, or provide a different witness. The density bounds of #209 still permit exceptional individual roots.

Lean 4.36.0/lake/elan not available in the execution container; cache, repository unit tests and verifier NOT RUN. The exponent-two band inequalities' unramified-input arithmetic (`p∤s`) is kernel-checked in `Yamamura.Research.PrimeSquareBandArithmetic`. First remaining formal goal: instantiate #151's second-band criterion for each finite certificate with exponent two; design a chunked kernel-checkable certificate rather than one huge native computation. Next commands in pinned checkout: lake exe cache get; g++ command above; python3 -m unittest discover -s tests; python3 scripts/verify.py. Draft PR, no formal status or graph changes.
