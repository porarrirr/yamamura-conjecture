# Near-third second-band witnesses and independent endpoint sign pools

Refs #1 (target/exploration), #68/#93/#151/#185/#213. Scope comment https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7541770316. Primary role mathematical research. No Target, Result, graph, route or status changes.

## Exact negative-exponent reduction

Let n=s², s odd, p>=5 prime, n/3<p<=n/2. Set k=3p-n, a positive even integer. Then n≡3-k mod p-1. In the second band pF_n reduces to (X(X+2)/2)^p. By the monic resultant argument of #151 (valid also for repeated roots), Res(G_n,pF_n)≡2^(-(n-1)) C_n mod p, where C_j=(2^j+1)/3 for odd j, G_n=F'_n. The square factors n and p^(-(n-1)) in the discriminant identity, and the even power of 2, show that a negative character of 3(2^n+1) suffices. If k=2 that residue is 9 and never a negative character. For k>=4 put r=k-3 (positive odd), z=2^r mod p. Then 3(2^n+1)≡3(z+1)/z; multiplication by z² does not change the character, including zeros. Thus the exact test is

    chi_p(3 z(z+1)) = chi_p(2) chi_p(C_r).

No factorization of the seed is needed. The lower endpoint is separate from the near-half window of #68/#213 and uses the same formal band bridge. The lower endpoint k=4 is impossible for squares modulo 3; k=6 has r=3 and p=3t²+2 with s=3t odd, hence p=5 mod 8 and p=2 mod 3, so chi_p(6)=+1. No claim of witness at these first offsets.

## Independent negative signs in both square-root strata

All character identities below are for an actual prime candidate in the band. For integer candidates define the right-hand Jacobi expressions even if the candidate is composite; these are sign-pool identities, not primality criteria.

(A) If 3 does not divide s, take any prime r=5 mod 6. Set p=(s²+r+3)/3. This is an odd integer, and for sufficiently large s lies in the band. Let M_r=C_r=Phi_(2r)(2). It is 3 mod 8 and 11 mod 12: the latter follows by reducing 2^r modulo 9 and using the odd exponent modulo 4. Every prime ell|M_r has exact order ord_ell(2)=2r. Indeed ord divides 2r but not r; order 2 would force ell=3, which does not divide M_r by the mod-9 calculation. Thus ell>=2r+1 and the radical supports for distinct r are disjoint. Quadratic reciprocity gives, since M_r=3 mod4 and (3/M_r)=+1,

    chi_p(2) chi_p(M_r)
      = (-2/p) (p/M_r)
      = eps_r ( (s²+r+3) / M_r ),

where eps_r=(-2/p) is fixed by p≡3(r+4) mod8. In particular the denominator does not share factors with 3(r+3).

(B) If s=3t with t odd, take any prime q=1 mod3 and put r=3q. The candidate p=3t²+q+1 is odd, p≡2 mod3 and p≡q+4 mod8; again it is in the band for sufficiently large t. Put M_q=C_(3q)/3=C_q B_q where B_q=(2^(2q)-2^q+1)/3=Phi_(6q)(2). Both C_q and B_q are 3 mod8, hence M_q=1 mod8. Their prime divisors have respective exact orders 2q and 6q: 3 is excluded from B_q by odd-prime LTE, and the only possible other nonprimitive divisor of Phi_(6q)(2) is q, which would have order 6 and divide Phi_6(2)=3. C_q has exact order 2q as above since q!=3. Supports are disjoint across distinct q, also between C_q and B_q. At least one odd valuation exists in each of the two factors (3 mod8). By reciprocity,

    chi_p(2) chi_p(C_(3q))
      = (6/p) (p/M_q)
      = eps_q ( (3t²+q+1) / M_q ),

where eps_q=(6/p) is fixed by p modulo 24. All ell|M_q exceed q+1 and do not divide 3.

(C) Exact sign counts. In either stratum write the Jacobi expression as eps*( (A x²+B)/M ), with A=1 or 3, respectively. Let R=rad(M), M=prod ell^e, and Z_ell=1+(-B/A / ell). As ell does not divide AB, the equation A x²+B=0 has exactly Z_ell roots, and the full quadratic character sum is -(A/ell). For the latter, count solutions y²=x²+c (c!=0) by the invertible change (y-x,y+x), giving ell-1 solutions and hence sum -1; scaling by A gives the claimed sign. For e even, every nonzero character contributes +1. By CRT the number of nonzero classes mod R and the signed sum before eps are

    T=prod (ell-Z_ell),
    S=prod_{e odd} (-(A/ell)) * prod_{e even} (ell-Z_ell).

Thus the counts of +/-1 are (T +/- eps*S)/2. Both are positive: some exponent is odd, each ell-Z_ell>=ell-2>1. All-zero classes are excluded. For every fixed collection of distinct r (or q), the R are pairwise coprime, also coprime to 6, so CRT realizes every assignment of nonzero signs in the prescribed odd-root stratum; each class has positive natural density in that stratum. This proves independence of the *candidate signs* at the lower endpoint, including roots divisible by 3 (where the prime-order pool in A is unavailable). It also obstructs a proof via finitely many fixed offsets of these types alone: all signs can be positive simultaneously whether or not the corresponding integers are prime. It neither asserts prime values of quadratic polynomials nor implies that the full discriminant is square. A pointwise adaptive witness theorem still needs the distribution of primes with offset-dependent character.

## Exact finite search

GCC 14.2.0, Python 3.13.5, SymPy 1.14.0. C++ uses deterministic seven-base Miller-Rabin on uint64 and uint128 modular multiplication (external finite primality theorem, not kernel-verified). It tests successive odd integers immediately above n/3, skips composites, and stops at the first negative character or the upper band endpoint. No dyadic skip, no other prime-band fallback.

    g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/near_third_band_two.cpp -o /tmp/near_third
    /tmp/near_third 42000003 43000001 > /tmp/near_third.out

Local run completed: 500000 consecutive odd roots; 1032999 prime trials; zero singular tested primes; zero misses; maximum k=2528 at s=42230777, p=594479508675419; max trials 19. Degree interval endpoints 1764000252000009..1849000086000001 (square degrees only). First witness (s,p,k)=(42000003,588000084000137,402); last (43000001,616333362000061,182). This extends #213's reported interval using a different endpoint. A representative first 1000-root run completed in 0.01s / 512 KiB (time resolution coarse); full-run timing not recovered. Independently checked 4750 short/direct exponent comparisons at odd s=5..1001 and nearby primes, all 52 emitted samples plus the extremal witness via SymPy primality and direct pow(2,n,p); 9458 local quadratic-character values and 599 actual prime-character reciprocity comparisons across pools r=5,11,17,23 and q=7,13,19. All passed. The checks corroborate, not prove, the identities. Source transcribed; fresh-checkout replay not run.

Replay independent checker:

    python3 Yamamura/Research/check_near_third_band_two.py /tmp/near_third.out

## Handoff

Lean/lake/elan absent; git ls-remote DNS failed. Lean 4.36/cache/repository tests/verifier NOT RUN; no formal or linked promotion. First unresolved formal goal: prove the negative-exponent congruence (3p-n=k>=4 implies 2^n * 2^(k-3)=1 in ZMod p by Fermat), transfer via square factors to the #151 second-band theorem, then formalize the CRT character counts. Next commands:

    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The remaining mathematical obstacle is pointwise existence of a prime in a useful band with negative character, or a global squareclass argument. A promising next step is to combine variable lower- and upper-endpoint searches with a proven distribution theorem in intervals whose modulus grows slowly enough; CRT independence of fixed offsets alone does not supply such a theorem. No proof or refutation of the entire conjecture claimed.
