# Near-half prime witnesses for odd square degrees

Role: mathematical/refutation research, exploration, target node (Refs #1, #49, #52). No target, graph, or active-route changes. Lean and standard harness NOT RUN: no lean/lake/elan installed locally.

## Exact offset criterion

Let n=s², s odd, n>1, and p>=5 prime in (n/3,n/2). Set k=n-2p. Then k>=3, k=3 mod 4, and p>n/3 implies p∤n (a multiple of p in this interval would have n=2p or 3p, excluded). With G_n=(X^n-1)/(X-1), F_n'=G_n, the discriminant identity is D_n=n Res(G_n,F_n), since n=1 mod 4 and the leading coefficient is 1/n. Over Z_(p), pF_n reduces to X^p(1+X^p/2). Reduction of the resultant is valid because G_n is monic. Its roots modulo p are the distinct nontrivial nth roots of unity, permuted by Frobenius. Their product is 1. Thus

Res(G_n,pF_n) = (2^n+1)/(3*2^(n-1)) mod p.

Since n and p^(n-1) are squares, a nonzero residue with Legendre symbol -1 is sufficient to establish D_n nonsquare in Q_p. The denominator has square class 3. Fermat's identity 2^n = 2^(k+2) mod p therefore gives the exact unit criterion

    (3*(2^(k+2)+1) / p) = -1,  p=(s²-k)/2 prime, 3<=k<n/3, k=3 mod 4.

The character value 0 is inconclusive, not a local square. This independently rederives #49's e=1 criterion and replaces the exponent n by a short offset. It is not a proof of existence of a suitable p. For fixed k, the sign is a periodic function of s when the candidate is prime and coprime to the constant A_k=3*(2^(k+2)+1), by quadratic reciprocity: for odd prime p, (A_k/p) is a Dirichlet character modulo 4*A_k, and p=(s²-k)/2 is determined modulo 4*A_k by s modulo 8*A_k.

## Exact finite search

Run from repository root:
    g++ -O3 -std=c++17 Yamamura/Research/near_half_prime_witness.cpp -o /tmp/yamamura-nearhalf
    /tmp/yamamura-nearhalf 1000001 7
    /tmp/yamamura-nearhalf 3000001 1000003
    /tmp/yamamura-nearhalf 5000001 3000003
    /tmp/yamamura-nearhalf 7500001 5000003
    /tmp/yamamura-nearhalf 10000001 7500003
    python3 Yamamura/Research/check_near_half_prime.py

All 4,999,998 odd s in [7,10000001] have a witness with e=1, a prime in (n/3,n/2); no use of small-prime or dyadic witnesses. Largest n=100000020000001. Tests scan downward through every odd p in the interval, stopping at first nonsquare character. Deterministic Miller-Rabin bases 2,3,5,7,11,13,17 are sufficient below 341550071728321 (Jaeschke, Math. Comp. 61 (1993), 915–926); here p<50000010000001. Exact 128-bit modular multiplication avoids overflow. Every selected prime's short exponent was compared to the full exponent. The program rejects any larger root bound.

Results (lo, hi, count, maximum k, root attaining it, p, maximum number of prime trials):
7 1000001 499998 1079 517311 133805334821 19
1000003 3000001 1000000 1479 2882369 4154025525341 22
3000003 5000001 1000000 1623 4526531 10244741446169 21
5000003 7500001 1250000 1679 5813611 16899036428821 20
7500003 10000001 1250000 1771 8249355 34025928957127 23

GCC 14.2.0: first three runs 3.125, 7.505, 7.998 seconds; last two run concurrently 10.42 and 10.89 s wall, peak 1536 KiB each. Independent SymPy 1.14.0: 37 direct polynomial resultants for all eligible p, odd s=5..17; all matched; 5 extremal witness checks including every larger prime in the interval passed. The e=1 nonsingular method does NOT cover s=3 (no eligible prime) or s=5 (p=11 is singular); these are not counterexamples to Yamamura.

## Obstruction to bounded offsets

For any K>=3, let P_K be the product of primes q<=K with q=3 mod 4. Take any sufficiently large odd multiple s of P_K. Every admissible k<=K has k=3 mod 4, so it has a prime divisor q=3 mod 4, q<=K. Then q divides (s²-k)/2, which is >K for sufficiently large s. Hence all candidates are composite. This proves no fixed offset bound can work. For s=P_K and K sufficiently large, the prime number theorem in arithmetic progressions gives log(s)=(1/2+o(1))K, so log(n)=(1+o(1))K. Thus along infinitely many square degrees, the closest eligible prime itself has offset > (1-o(1))*log(n), even before testing the character. This is a different obstruction from the fixed-prime-set obstruction: p is degree-dependent here.

Even restricting s to primes in any fixed reduced progression does not repair a fixed K. For each k=3 mod 4, 3<=k<=K choose a distinct prime q_k=1 mod 4k, coprime to the progression modulus. Such primes exist by Dirichlet. Quadratic reciprocity gives (k/q_k)=1 (factor k into odd primes; q_k=1 mod 4k), so select nonzero r_k with r_k²=k mod q_k. CRT combines s=r_k mod q_k, s odd, and the original progression. The combined class is reduced; Dirichlet gives infinitely many prime roots s. For sufficiently large s each candidate p is divisible by q_k and larger than q_k. No prime, hence no witness, occurs at any of these offsets.

## Remaining obligation

Pointwise existence of a witness with variable offset k (or in another band) for all odd square s>=7. Finite tests and density-one results do not imply this. Fixed offsets fail even among prime roots. The next analytic route is a uniform estimate for primes p=(s²-k)/2 with k=3 mod 4 in a growing interval, weighted by the varying characters of A_k; the required estimate is not established. Standard GRH for a single Dirichlet character with modulus of size exponential in n does not directly settle this range.

Lean candidate: NearHalfPrimeWitness.lean isolates the short-exponent reduction assuming the Fermat identity. First unresolved formal goal is connecting it to the monic resultant reduction in #49; first run lake exe cache get; lake env lean Yamamura/Research/NearHalfPrimeWitness.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py. Candidate only. Published reduction: Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, https://math.colgate.edu/~integers/z39/z39.pdf.
