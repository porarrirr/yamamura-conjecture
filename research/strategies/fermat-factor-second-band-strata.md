# Deterministic Fermat-factor witnesses for exact dyadic strata

Refs #1 (target, exploration), #2/#151 (second band), #4/#52 (hard dyadic quarter), #36/#43/#51/#60 (density and power progressions). Primary role: mathematical research. This gives a deterministic prime depending only on the exact dyadic stratum, without a character search depending on the degree.

## Claim and proof candidate

Write G_n=(X^n-1)/(X-1), D_n=disc(F_n), C_n=(2^n+1)/3 for odd n. For every integer a>=3 choose any prime p_a dividing the Fermat number M_a=2^(2^a)+1 with p_a=2 mod 3. Such a prime exists with odd multiplicity since M_a=2 mod 3 and 3 does not divide M_a. The order of 2 modulo p_a is exactly 2^(a+1), since 2^(2^a)=-1 mod p_a. In particular p_a=1 mod 16 and p_a=5 mod 12. Fermat numbers are pairwise coprime, so these primes are distinct.

For **every** odd square n>1 with v_2(n-1)=a, if for some e>=1
    2 p_a^e <= n < 3 p_a^e,
then D_n is nonsquare in Q_{p_a}. No coprimality between p_a and n is required. In contrast, if v_2(n-1)>a, the same prime in the second band gives a local square for square n.

Proof: p=p_a, P=p^e. The coefficients of PF_n are p-integral and reduce to X^P+X^(2P)/2=(X(1+X/2))^P. This uses p>=5 and n<3P<pP. The discriminant identity from the published paper gives D_n=n P^{-(n-1)} Res(G_n,PF_n) for n=1 mod 4, because n(n-1) is even. The normalized resultant reduces modulo p to
    Res(G_n,PF_n) = 2^(-(n-1)) C_n mod p.
Indeed G_n is monic with even degree and constant term 1; multiplicativity and the linear resultant yield Res(G_n,X(1+X/2))=2^(-(n-1))G_n(-2). Frobenius to the P-th power fixes F_p. This works even with multiple roots. For v_2(n-1)=a, 2^n=-2 mod p, so C_n=-1/3 mod p. This is a unit with character -1 by quadratic reciprocity, since p=5 mod 12 and p=1 mod 4. The factor 2^(-(n-1)) is a square, and n and P^{n-1} are rational squares. Hence D_n is locally nonsquare. For v_2(n-1)>a, 2^n=2, C_n=1 mod p; the same argument and Hensel lifting for odd p prove local squareness.

For general n=1 mod4 (not necessarily square) with v_2(n-1)=a and this band, [D_n]=[-n/3] in Q_p^*/Q_p^{*2}. Thus odd v_p(n) certifies, and with even v_p(n) the witness works exactly when the unit part of n is a quadratic residue. This generalization keeps the n-factor rather than silently discarding it.

Factorization-free character certificate: for all odd n with v_2(n-1)=a, C_n=-1/3 modulo M_a itself, since n-1 is an odd multiple of 2^a. The Jacobi symbol (C_n/M_a)=-1 because M_a=5 mod12. Therefore, if n is square and lies in second bands for every distinct prime divisor of M_a, at least one of those primes certifies nonsquareness, even without factoring M_a. The condition on the bands must still be established.

## Infinite explicit families in the difficult dyadic quarter

An odd integer s satisfies v_2(s^2-1)=a exactly when s = 2^(a-1) +/- 1 mod 2^a. Fix either progression and p=p_a. Since log_2(p) is irrational, infinitely many e have 2.5*p^e strictly inside the third dyadic quarter [1.5*2^k,1.75*2^k), with distance from both endpoints at least a fixed positive multiple of p^e (choose an open rotation interval around an interior point). A whole interval [ (2.5-delta)p^e, (2.5+delta)p^e ] for fixed delta>0 lies simultaneously in both bands for these e. Its square-root length tends to infinity, so it contains an s in each of the two residue classes. This proves infinite hard-quarter families in every exact dyadic stratum, with a prime prescribed before the degree is chosen.

The guaranteed second-band coverage has relative logarithmic density log(3/2)/log(p) within either root progression; intersecting with the third dyadic quarter multiplies it by log(7/6)/log(2). Indeed the two periodic indicator functions of log n have periods log p and log 2 with irrational ratio, so their continuous-time means multiply. Harmonic sums on the root progression have the same means by comparison on the intervals between band boundaries: each boundary contributes O(1/s), with a summable geometric tail. Among all odd s the exact stratum has proportion 2^(2-a). Thus disjoint strata give an explicit convergent sum of guaranteed witness densities, not the already-known density-one theorem.

## Exact replay

Python 3.13.5, SymPy 1.14.0. Run `python3 Yamamura/Research/check_fermat_factor_band.py`. Known complete factorizations of M_3..M_6 were checked with exact integer products and SymPy isprime (all factors <2^64), 32 square-residue controls and 12 direct normalized-resultant controls, including ramified n and e=2. The first run exposed a missing factor 2^(-(n-1)) in the *test* of exact equality (not in the squareclass); corrected rerun passed in 1.22 seconds, peak 128652 KiB. Examples (a,p,e,s,n):
- 3,257,2,445,198025
- 4,65537,2,113513,12885201169
- 5,641,2,911,829921
- 6,67280421310721,3,780455330818021857247,609110523402267937759000311953831246419009

These are modular certificates, not evaluations of huge full discriminants. Direct resultant controls are separate small cases.

## Outstanding obligations and handoff

Lean/lake/elan absent, local git checkout failed DNS (Could not resolve host: github.com). Lean, cache, standard tests and verifier NOT RUN. The branch is a candidate, not a formal result. First formal goal: prove that a Fermat factor has order 2^(a+1) and that some prime factor has residue 2 mod 3 by product multiplicativity; then connect to #151 second-band normalization, including multiple roots. Next run `lake exe cache get`, `python3 -m unittest discover -s tests`, `python3 scripts/verify.py`.

The crucial remaining obstacle is pointwise admissibility: for an arbitrary n with a=v_2(n-1), its Fermat-factor prime need not be in band 2. Indeed for n=9, p_3=257>n. The theorem neither proves all square degrees nor refutes the conjecture. No graph/route/Target changes. The next useful question is whether the same character can be transferred to other leading bands or degree-adaptive divisors, rather than extending finite enumerations alone.
