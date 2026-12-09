# Uniform power-saving exception sieve for two-prime odd-power degrees

Refs #1 (target/exploration), #125, #129, #40, #113, #116, #121. Primary role: mathematical research. Standalone prose proof candidate, with exact Python arithmetic. No target/graph/route change.

## Claim

Let X >= 2 and consider degrees n <= X of the form p^a q^b, where p,q are distinct odd primes and a,b are positive odd integers. Restrict to n = 1 mod 4 and at least one of ord_q(p), ord_p(q) even. The number of these degrees for which neither eligible oriented ramified parity certificate below succeeds is O(X^(6/7)), with an absolute constant. Thus the number in this class with square rational discriminant is at most O(X^(6/7)). In particular this bound covers the entire subclass p≡q≡3 mod 4 (with p!=q); reciprocity gives an eligible orientation. The claim requires no finiteness or termination of any harmonic tree, no bound on p,q, and no bound on the odd exponents. It does not claim every degree in the class is covered, nor any asymptotic bound for the omitted both-odd-order class.

Exact bounded result: for all such two-distinct-prime odd-power degrees n <= 10^7, including BOTH odd-order orientations, the discriminant is nonsquare (degrees not 1 mod 4 use the published theorem). Of 803181 hard degrees, 781802 have an eligible orientation, 781801 pass the oriented test, the only remaining eligible degree is 21, and 21379 have neither orientation. All 21380 remaining degrees pass an independent first/second-band test. This is independent coverage of the specified scope, not a claim that all these individual degrees were previously unproved.

## Local certificate (from #125/#129, stated explicitly)

Write H_m = sum_{k=1}^m 1/k, G_n = sum_{j=0}^{n-1} X^j. Let l odd prime, n=m l^c odd, l not dividing m, c odd positive, and every prime r|m have ord_r(l) even. Let h=floor(log_l m), A=l^(h+c) F_n. Coefficients of A are l-integral and

    v_l(disc F_n) = c - (h+c)(n-1) + v_l(Res(G_n,A)).

In a finite l-adic splitting field, the nontrivial n-th roots are eta xi, eta^m=1, xi^(l^c)=1, excluding (1,1). For eta!=1 the entire wild fiber product over xi is integral in the unramified field Q_l(eta), with integer valuation; it is nonzero by the published irreducibility of F_n and separability. A Frobenius orbit of eta has length ord_d(l), d=ord(eta)>1, a multiple of ord_r(l) for a prime r|d. Equal valuations on the orbit therefore give even total. This does not require individual wild-root valuations to be integral.

For c=1, at xi!=1 split complete blocks:

    A(xi)=l^h(H_m+l)+l^(h+1) S(xi),
    S(X)=sum_{j=1}^{l-1} X^j sum_{i=0}^{m-1} 1/(il+j).

S(1)=0 mod l, S'(1)=m(l-1) mod l is a unit, and v_l(xi-1)=1/(l-1). Taylor expansion gives v_l(S(xi))=1/(l-1), since the unique least term is linear. The two displayed summands have distinct valuations (integer vs noninteger). The identity fiber thus gives even valuation if v_l(H_m+l)<=1, odd otherwise. For c>=3, terms with indices divisible by l^c give l^h H_m. The next layer is l^(h+1) times a sum reducing to m sum_{j=1}^{l-1}1/j=0; all other layers and constant have valuation >=h+2. Hence v_l(A(xi)-l^h H_m)>h+1. If v_l(H_m)<=1, the l^c-1 nonidentity wild roots have the same integer valuation h+v_l(H_m), and their contribution is even.

As n-1 is even and c odd, either sufficient condition gives odd discriminant valuation:

* c=1 and v_l(H_m+l)<=1;
* c>=3 odd and v_l(H_m)<=1.

Both failures imply m belongs to J_l={j>=1 : v_l(H_j)>=1}. For the prime-power cofactor m=r^b, the single even-order condition ord_r(l) even suffices for every tame divisor. If both p,q are 3 mod 4, quadratic reciprocity gives exactly one negative Legendre symbol, hence an even-order orientation. If n is not 1 mod 4, use the published unconditional result instead. No formal proof of this local lemma is claimed.

## Uniform counting, the new mathematical delta

Use Wu and Chen, *On certain properties of harmonic numbers*, J. Number Theory 175 (2017), 66–86, Theorem 1.1:

    # (J_l intersect [1,Y]) <= 3 Y^(2/3 + 1/(25 log l))  (Y>=1).

The statement and attribution are also reproduced in Carofiglio–Cherubini–Gambini, *On Eswarathasan–Levine and Boyd's conjectures for harmonic numbers*, Bull. Aust. Math. Soc. 113 (2026), 15–25, section 1.1, DOI 10.1017/S0004972725100154. This is an unconditional counting theorem, not the still-open finiteness conjecture for J_l.

Order the prime-power factors by SIZE: r=p^a < s=q^b, so r<=sqrt(X), s<=X/r. These representations are unique. Every failure of all eligible certificates lies in the union of the following two sets (one for each eligible direction). In bounding each set, safely drop the order and congruence restrictions.

**A. Small-factor orientation fails:** s in J_p.

For r prime (a=1) and r<=X^(1/4), the exponent in Wu–Chen is <=3/4 for every odd prime. Summing over all integers r in this range bounds the count by

    O(X^(3/4) sum_{r<=X^(1/4)} r^(-3/4)) = O(X^(13/16)).

For r prime and r>X^(1/4), the extra factor (X/r)^(1/(25 log r)) is at most exp(4/25); summing over r<=sqrt(X) gives

    O(X^(2/3) sum_{r<=sqrt(X)} r^(-2/3)) = O(X^(5/6)).

For proper odd prime powers r=p^a, a>=3 odd, use the universal exponent 3/4. Since sum_{p>=3} sum_{a>=3 odd} p^(-3a/4) converges (even with p ranging over all integers), the contribution is O(X^(3/4)). Hence A=O(X^(5/6)).

**B. Large-factor orientation fails:** r in J_q.

First remove proper odd prime powers s=q^b, b>=3 odd, by counting all such pairs regardless of harmonic condition. Their number with s<=Y is O(Y^(1/3)): sum_{b>=3 odd} Y^(1/b) <= Y^(1/3)+O(log(Y) Y^(1/5)). On dyadic ranges R<=r<2R, R<=sqrt(X), the pair count is O(R (X/R)^(1/3)). Summing geometrically gives O(X^(2/3)).

It remains that s=q is prime, q>r. Fix a threshold T between 1 and sqrt(X). If r<=T, write H_r=A_r/B_r in lowest terms. The condition r in J_q forces q|A_r. Since A_r <= r! H_r <= r^(r+1), there are at most r+1 distinct prime divisors q>r: their product is >r^k for k such primes. Summing over ALL integers r<=T (an overcount of the prime powers) gives O(T^2).

For r>T use dyadic ranges R<=r<2R. The prime q satisfies R<q<=X/R. For each q the number of eligible r is at most #J_q intersect [1,2R] = O(R^(2/3)), since q>R and the extra exponential factor is absolutely bounded (for R>=2). There are at most X/R choices of q even without prime counting. Thus the contribution from this range is O(X R^(-1/3)). Summing geometrically over R >= T/2 gives O(X T^(-1/3)). Taking T=X^(3/7) balances T^2 and X T^(-1/3), giving B=O(X^(6/7)).

The union of A and B, plus the discarded proper-power pairs already counted in B, is O(X^(6/7)). This is a uniform power saving over degrees, not just a density-zero result for each fixed prime. It reduces the remaining oriented cases to an explicit sparse set of harmonic obstructions. It also applies when both primes are 1 mod 4 and there is an even order in at least one direction; it leaves the both-odd-order case open. In particular no statement of a global density over ALL degrees is needed. The counting argument is independent of the experimental bound.

## Exact bounded replay

Run:

    python3 Yamamura/Research/two_prime_odd_power_exception_sieve.py 10000000

The sieve generates prime powers with odd positive exponents, sorts by size, uses unique pairs r<s with distinct bases and product <=X, and counts n=1 mod 4. The order test raises p to the odd part of q-1; the order is odd iff this is 1. For the smaller factor it evaluates all harmonic prefix sums with a fixed scale p^h and modulus p^(h+2), dividing only integers known to be divisible by the scale. This stores exactly the J_p nodes and their residue H_s mod p^2; nonnodes have v_p(H_s)<=0. The larger-factor test uses exact reduced rational H_r and the numerator congruence, with the denominator coprime to q whenever q divides the numerator. These are deterministic modular and rational computations, no primality oracle. For each remaining degree the script searches auxiliary primes <=10000 with maximal power Q<=n and leading digit b=1 or 2. For p not dividing n, the reduction of Q F_n mod p is X^Q or X^Q+X^(2Q)/2. The nontrivial nth roots are permuted by Q-th powers, and their product is 1. Since n=1 mod 4 and n-1 even, the discriminant has the same local quadratic character as n in band 1, or n(2^n+1)/3 in band 2, provided the residue is nonzero. Euler's criterion verifies nonsquareness. This is a separate witness, not a second count of oriented coverage.

Python 3.13.5 standard library, /usr/bin/time measured:

| X | hard pairs | eligible | small orientation success | large orientation success (after small) | eligible exceptions | no orientation | remaining after bands |
|---:|---:|---:|---:|---:|---:|---:|---:|
|10^6|87496|85267|55687|29579|1|2229|0|
|10^7|803181|781802|512085|269716|1|21379|0|

Time/RSS: 2.22 s / 99340 KiB; 13.50 s / 126148 KiB. Both runs independently compare scaled harmonic residues to Fraction sums for 1<=m<=3p and p in {3,5,7,11,13,17,19,23,31,83,127}. The only oriented failure at both bounds is n=21, orientation (l,m,c)=(3,7,1); H_7=363/140, H_7+3=783/140=27*29/140 has valuation 3 (the parity test needs only >=2). The other orientation has odd order. Auxiliary prime 11, Q=11, n mod 11=10 gives a first-band nonresidue. Thus the stronger false claim that the oriented parity test always succeeds is explicitly rejected.

The script is a bounded certificate replay of the arithmetic conditions, not a full-degree resultant calculation or Lean proof. The bound X=10^7 is not evidence that the exceptional set stops at 21. For unbounded X, the O(X^(6/7)) bound is still far from emptiness and the both-odd-order cases remain outside the count. No claim to literature priority.

## Formal handoff

Lean/lake/elan absent locally. Cache, repository standard tests and verifier NOT RUN. First formal goal: verify that every eligible orientation failure entails membership of the opposite prime power in J_l using the whole-fiber and identity-fiber lemma above; then formalize the Wu–Chen counting input (currently external literature) and dyadic summations. Reproducible next commands:

    lake exe cache get
    python3 Yamamura/Research/two_prime_odd_power_exception_sieve.py 10000000
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Pointwise next obstacle: show that the harmonic obstruction in the relevant orientation forces a separate witness (e.g. a nonramified first/second-band certificate), or build a structural restriction on the exceptional set. The n=21 control proves one must not try to assert universal odd valuation in the oriented prime. Both-odd-order semiprimes and even exponents, particularly odd square degrees, need another route. Final theorem not established.

References: Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, https://math.colgate.edu/~integers/z39/z39.pdf ; Wu–Chen, JNT 175 (2017), 66–86, Theorem 1.1; Carofiglio–Cherubini–Gambini, https://doi.org/10.1017/S0004972725100154 ; #125/#129 for oriented local lemma, #113/#116/#121 for even-degree fibers.
