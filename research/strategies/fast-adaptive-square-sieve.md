# Exact cached square-degree sieve and thick local-square blocks

Refs #1 (target, exploration), #2, #9, #14, #23, #25, #36. Primary role: refutation research; the geometric cache invariant is Lean verified, while resultant and dyadic transfer are not. This extends the finite range and strengthens the fixed-prime obstruction; it does not solve the target.

## Exact local reduction and cache invariant

Let n=s² for odd s>1, G_n=1+X+...+X^(n-1), and q=p^e<=n<pq for an odd prime p. The published discriminant formula gives D_n=n q^(-(n-1)) Res(G_n,q F_n), whose prefactor is a rational square. Put n=p^a d with p∤d. Over F_p, qF_n reduces to H^q where H=sum_(j=1)^m X^j/j, m=floor(n/q), if e>0, and H=F_n mod p if e=0. In characteristic p,
G_n=(X-1)^(p^a-1) G_d^(p^a).
By resultant multiplicativity and Frobenius, Res(G_n,q F_n) mod p equals Res(G_d,H), except that it is zero when a>0 and H(1)=0. In the nonzero case H(1)^(p^a-1)=1 in F_p. If e>0, strip X from H since Res(G_d,X)=1. Denote the remaining polynomial by h (or h=H if e=0).

For nonconstant h let x be the residue of X in F_p[X]/(h). Define g_k=sum_(i=0)^(k-1) x^i. Direct finite-ring iteration tests whether x^L=1 and g_L=0. If so, g_(L+k)=g_L+x^L g_k=g_k, including repeated factors of h. Thus g_d is determined by d mod L. For odd d and nonzero B=G_d mod h, reciprocity gives
Res(G_d,h)=lc(h)^(d-1-deg B) Res(h,B).
The character of the leading factor is chi(lc(h))^(deg B mod 2), independent of d. Consequently one can cache the exact character for d mod L even if L is odd. A zero B is singular, not a certificate. If no exact period is found within the cap, use binary doubling at the full d. Constant h gives a nonzero square except the explicitly tested ramified H(1)=0 case. No factorization or heuristic primality tests used. Prime generation is trial division; integer arithmetic is bounded (s<=100000001, p<=1000). The sieve processes increasing roots and increasing primes, retaining every unresolved root, with no random sampling.

## Independent dyadic criterion

For odd n>=9 and Q=2^k<=n<2Q let j=floor(4(n-Q)/Q). Work in Z/8[X]/(X^n-1), with T the cyclic shift. Multiplication by QF_n equals T^Q(I+2U+4V) mod 8, where
U=T^(-Q/2)+[j>=2]3T^(Q/2),
V=T^(-3Q/4)+T^(-Q/4)+[j>=1]T^(Q/4)+[j>=3]T^(3Q/4).
The constant term Q vanishes mod 8. The displayed terms are precisely the denominators with valuation at least k-2. T^Q has determinant 1. Nonidentity cyclic shifts have trace zero; the order-two principal-minor sum of U is 0 if j<2, and -3n otherwise (opposite shifts give n distinct unordered pairs). By column expansion mod 8 the full determinant is 1 if j<2 and 5 otherwise. The factor from X=1 is respectively 3,7,5,1 in the four quarters. Multiplicativity with X^n-1=(X-1)G_n therefore gives Res(G_n,QF_n)=3,7,1,5 mod 8. Thus for square n the dyadic test certifies nonsquareness in all but the third quarter. This proof is independently checked against 61 direct quotient determinants in the companion Python script.

## Finite results (executed)

GCC 14.2.0, Python 3.13.5, SymPy 1.14.0. Commands:
    g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/fast_adaptive_square_sieve.cpp -o /tmp/fast_square_sieve
    /tmp/fast_square_sieve 300001 257 all
    /tmp/fast_square_sieve 2000001 257
    /tmp/fast_square_sieve 10000001 257
    python3 Yamamura/Research/check_fast_adaptive_square_sieve.py

663 full quotient determinant comparisons (26 singular, 132 cache controls) matched. The all-odd-prime search at 300001 reproduced every count in #25 (150000 roots, no survivors). At 2000001: 1,000,000 roots, 751583 dyadic witnesses, 248417 odd-prime witnesses, no survivors (13.20 s, 2844 KB RSS on the intermediate run). At 10000001: 5,000,000 odd roots, 4,006,333 dyadic witnesses, 993,667 odd-prime witnesses, no survivors. Maximum needed odd prime in the hard quarter was 127. Maximum degree 100000020000001; over 1111 times #25's degree bound. The larger run completed with exact final output; its timing/RSS were not retained. This establishes finite arithmetic coverage conditional on the above formula and the published Galois containment, not a Lean-checked universal theorem.

Five hardest cases independently checked using SymPy's polynomial resultant with X^d mod (X-1)H rather than the cache: roots 941619 and 943341 (first nonzero unit witness 109), 1335437 (127), 5499285 and 7343723 (107). In particular n=1335437²=1783391980969 has nonzero quadratic-residue normalized resultant at every odd prime <127, dyadic square, and residue 27 at 127 (nonresidue). Hence all primes <=113 genuinely fail, not just singular unit tests. This extends the explicit record in #25's dyadic-hard set, although it is not a counterexample. Root 7343723 also has no singular smaller prime. The independent Python run took 9.66 s / 130732 KB RSS; an initial Boolean-to-SymPy conversion error was fixed before the successful run.

## Thick local-square blocks: stronger obstruction to fixed-prime methods

For each finite set S of primes, let E_S be the odd s>1 for which D_(s²) is positive and a nonzero local square at every prime in S. Then
* E_S contains every odd integer in infinitely many complete intervals [sqrt(3*2^k/2), sqrt(7*2^k/4)).
* Its relative upper natural density among odd roots is at least 1-sqrt(6/7)>0.074, uniformly in S.
* Its relative lower natural density is strictly positive (constant depending on S). The same conclusions on densities hold for odd prime roots, using the prime number theorem.
* Its lower logarithmic density among odd roots is explicitly positive.

Proof: include 2 in S. Fix delta=1/10<log(8/7), and for each odd p in S put alpha_p=log(2)/log(p), M_p an integer >log(p)/delta. If the distance of k alpha_p to an integer b_p is <1/M_p for every p, then exp(-delta) Q<p^b_p<exp(delta) Q for Q=2^k. For every n in [3Q/2,7Q/4), this implies p^b_p<=n<2p^b_p. For sufficiently large k all b_p>=1. The leading base-p digit is one, so p^b_p F_n reduces to X^(p^b_p), with resultant 1 against G_n for odd n, even if p divides n. Thus for square n the normalized discriminant is a unit square in Q_p. The dyadic formula above gives a unit square at 2, and nonzero positivity follows by conjugate pairing. This argument applies to EVERY odd root in the full third quarter, with no CRT restriction. Earlier #9 exhibited an odd square in a narrower interval; the simultaneous block and density conclusions strengthen that observation.

For completeness the return exponents k are syndetic (bounded gaps). Partition the product torus into the N=product M_p half-open coordinate boxes of side 1/M_p. For each box visited by the sequence k alpha mod 1, select its earliest visit. Let M be the maximum of these finitely many indices. For any k>=M, subtract the earliest index in its box: the difference r lies in [k-M,k] and all coordinate distances are <1/M_p. Hence there are arbitrarily large good k, with at least one in each such window.

Put c=1-sqrt(6/7). At X=sqrt(7*2^r/4) the block occupies a fraction c+o(1) of the odd roots <=X. For arbitrary large X, choose k=floor(log_2(4 X²/7)) and a good r in [k-M,k]. Its upper endpoint lies in (2^(-(M+1)/2)X,X]; hence the lower density is >= c 2^(-(M+1)/2)>0. For prime roots, PNT on the same proportional intervals gives the identical bounds since M is fixed. No independence of logarithms is assumed.

An explicit lower logarithmic density follows from counting pairs of visits in the same box among k=0,...,K. If the occupancies are n_i, the number of such pairs is sum binom(n_i,2)>=( (K+1)^2/N-(K+1))/2. Each positive difference occurs at most K times, so there are at least K/(2N)-O(1) distinct good k<=K. The odd-root harmonic sum on each corresponding disjoint interval is (1/4)log(7/6)+O(2^(-k/2)). The total odd-root harmonic sum through sqrt(7*2^K/4) is (K/4)log 2+O(1). For arbitrary cutoffs discard at most one last block, yielding lower relative logarithmic density >= log(7/6)/(2N log 2)>0. This is consistent with #36: an infinite growing family can have density-zero exceptions, while no fixed finite family does.

Exact block certificates (integer inequalities 7Q<=8p^b and 2p^b<=3Q suffice for full third-quarter containment) checked for k=309, 2726, 7386 and odd primes up to 7,11,17 respectively, with b vectors in the companion script. The last interval contains an odd-root count of 1111 decimal digits. These are local-square blocks, not global counterexamples.

## Handoff and remaining mathematical obligation

Lean v4.36.0 / Mathlib, cache, standard tests and verify.py NOT RUN: lean/lake/elan absent; git ls-remote failed DNS. The geometric cache invariant `geometricSum_add`, one-period shift, and modulo-period lemma are kernel-compiled in `Yamamura.Research.FastSquareSievePeriod`. First remaining formal goals: prove the quotient resultant/character transfer and exact dyadic determinant identity. The positive mathematical obligation is still a degree-adaptive witness or a global square obstruction; both the exhaustive finite result and thick-block obstruction explain why extrapolating a finite bound is invalid. No graph/route/Target/Result changes.

Next commands: lake exe cache get; lake env lean Yamamura/Research/FastSquareSievePeriod.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py.
