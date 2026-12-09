# Quantitative simultaneous growing-prime and band-two escape

Refs #1 (target/exploration), scope [comment](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544299612), #6/#8/#151/#202/#227/#228/#250/#258/#265/#273/#276/#278/#283/#289/#291. Primary role: refutation research. This is a quantitative refinement of the CRT construction in #6, not a new qualitative bounded-prime obstruction. No claim of a global counterexample, finite exceptional-set bound, or universal witness existence.


**Concurrent review:** #294 appeared during this work and independently establishes a stronger constant 8 in the same two-scale lower bounds (and a fixed-leading-band extension). The results here with constant 20 are therefore an independent verification, not a novelty claim relative to #294. The standalone checker uses exact binary polynomial remainder arithmetic for every possible small-prime leading digit.

## Exact claim

For every integer z>=5, put Y=z^3. There is an explicitly constructed odd root s>6001 (if necessary take a larger dyadic window for the finitely many small controls), n=s^2 in the third dyadic quarter, with log n <= 20Y, such that:

1. disc(F_n) is a square in Q_p at every prime p<=z (all leading bands and singular tests, not just band two).
2. Every prime 5<=p<=Y that lies in band two, at ANY exponent e>=1, is a genuine local square prime. In fact 3(2^n+1)=9 mod p for every such p, independently of its band.

As z grows the constructed n tend to infinity. In particular along an unbounded sequence every possible local witness has p>(log n/20)^(1/3), and every possible band-two witness has p>log n/20. For log n>20 the exponent of any band-two witness on this sequence must satisfy e < log(n/2)/log(log n/20). The first assertion uses the mod-8 theorem of #227 at p=2; the odd-prime part is a direct resultant proof below. Logs are natural.

## Construction

Take M to be the lcm of 8, Y, all p(p-1) for odd primes p<=Y, and all p^j-1 for odd primes p<=z, 2<=j<=p-2. Choose t minimal with 2^t>=16M. Set Q=2^(2t), and choose the least positive integer s=1 mod M with s>=sqrt(3Q/2). The interval [sqrt(3/2)*2^t,sqrt(7/4)*2^t) has length >M: the difference of the two square roots exceeds 1/16. Thus s lies in that interval, s<43M because 2^t<32M and sqrt(7/4)<43/32. It is odd, and s>6001 since for z>=5 the modulus is already divisible by the product of odd primes through 17, which exceeds 6001. Also M>=Y so n grows unboundedly.

Write theta(u)=sum_{p<=u} log p. The dyadic binomial-coefficient proof gives theta(u)<=4u log 2: primes in (2^(k-1),2^k] divide binomial(2^k,2^(k-1)) <= 2^(2^k); summing and taking 2^(K-1)<u<=2^K proves the bound. Hence

    log M <= log(8Y) + 2 theta(Y) + (z^2/2) theta(z)
          <= log(8Y) + 10Y log 2,
    log n < 2 log(344Y) + 20Y log 2 < 20Y (Y>=125).

In the first inequality the extra exponents satisfy sum_{j=2}^{p-2} j <= z^2/2. The final inequality follows from log(344Y)<=Y for Y>=125 and 2+20 log 2<20.

## All-band local square at p<=z

Let p be odd, p<=z. Write q=p^e<=n<pq, m=floor(n/q), and H_m=X+X^2/2+...+X^m/m over F_p. Here e>=1, 1<=m<=p-1 and qF_n is p-integral, reducing to H_m^q by the maximal denominator valuation. Put G_n=1+X+...+X^(n-1). Because n=1 mod M, p does not divide n and n=1 mod p^j-1 for every j=1,...,p-2.

All nonzero roots alpha of H_m have extension degree j<=m-1<=p-2, so alpha^n=alpha. Hence G_n(alpha)=1 for alpha!=0,1; at zero it is 1 and at one it is n=1 mod p. Counting multiplicities gives

    Res(H_m,G_n)=lc(H_m)^(n-1)=1 mod p,

since p-1 divides n-1. Swapping arguments has positive sign as n-1 is even, and reduction of the monic-first resultant gives Res(G_n,qF_n)=Res(G_n,H_m)^q=1 mod p. The exact rational discriminant identity (n=1 mod 8) is

    disc(F_n)=n*q^(-(n-1))*Res(G_n,qF_n).

Both external factors are rational squares, and the integral resultant is a unit congruent to 1, hence a square by Hensel. No hidden separability assumption on H_m. At p=2 use #227, r_6=1 and odd-square n=1 mod 8; the same normalized resultant is a 2-adic unit congruent to 1 mod 8. The real discriminant is positive by #151, but this does not establish a rational square.

## Every band-two exponent at primes <=Y

For p>=5, p<=Y, n=1 mod p(p-1), so 2^n=2 mod p and 3(2^n+1)=9 mod p. At a band-two exponent, #151/#228 gives the normalized resultant congruence 2^(-(n-1))*(1+2^n)/3=1 mod p, a unit square. (The #151 nonsquare theorem has p not dividing n, which holds here. The #228 norm proof in fact also handles ramified p for odd squares.) Thus no band-two singularity or negative unit character at these primes. With p>Y>=log n/20 and 2p^e<=n, the stated exponent restriction follows. This obstruction is stronger than merely choosing a fixed finite set of detector primes, but does not reach the moderate exponents e~sqrt(log s/loglog s) in #228/#278. It neither excludes witnesses there nor proves that any exceptional root for all exponents exists.

## Why the pointwise goal remains open

#228's square-root-sized exceptional bound and #278's simultaneous concentration bound do not force integer cardinality zero for H=1. Their O(sqrt(H) exp(C sqrt(log Y loglog Y))) upper bound grows at H=1. Intersecting exceptional sets does not imply independence or eventual emptiness. #250 provides kernel-checked odd roots through 6001 in its pinned composition, not a cutoff for the remaining infinite set. #222's longer computation is not a kernel-checked universal theorem.

#258's actual Statements.lean/Main.lean give RiemannZetaZerosOnLine and PrimitiveDirichletLZerosOnLine, with corresponding theorem names riemannZeta_eq_zero_re and LFunction_eq_zero_re_of_isPrimitive. These are precisely zero-location inputs named by #283, but do not by themselves supply the effective explicit-formula inequalities or the bound on the actual conductor. #273/#276/#283 use a low-conductor threshold of order sqrt(n) for log conductor. No such bound is proved for all actual seeds; #265's generic countermodel cannot be applied as an actual seed. The #283 low-block collision escape is not a proof against cancellation by complementary factors. #291 supplies infinite inflation families, not a prescribed-degree witness.

The first remaining mathematical obligation is pointwise existence in the moderate/low exponent windows or a complementary-band/singular witness for every isolated survivor. This note only obstructs an overly high-exponent fallback strategy; it does not prove existing analytic methods impossible in general.

## Verification and handoff

Exact standalone Python 3.13.5 replay passed z=5,7,11,13 (degree bit lengths 343,977,3975,6547; odd primes checked 29,67,216,326; all possible small-prime leading-band polynomial checks 6,12,22,34). The checker independently verifies X^n-X=0 in the quotient by the monic (X-1)H_m, which implies the claimed geometric remainder at all these bands. It does not compute the huge rational discriminants or independently verify the dyadic theorem. Lean 4.36.0 now contains `Yamamura.Research.QuantitativeGrowingPrimeEscape`: kernel-reduced exact smallest-control square, hard-quarter inequalities, root congruence/height controls, CRT residues, representative seed residues, and replay dimensions. The quantitative modulus bound, dyadic interval construction, all-band norm composition, and moderate-exponent obstruction remain unformalized. Local verification: PASS exact Python replay for z=5,7,11,13 (638 odd-prime congruence checks and 74 polynomial quotient controls); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). `Yamamura.Research.DyadicIntervalInput` kernel-checks the dyadic interval construction inputs: the square-root conjugate-pairing identity, endpoint difference `1/4`, endpoint sum `< 3`, `sqrt(7/4) < 43/32`, and the exact length lower bounds `1/12` (hence `1/16`). First remaining formal goal: quantitative modulus bound, then all-band norm composition with #202/#227. Next:

    python3 Yamamura/Research/check_quantitative_growing_prime_escape.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Keep at candidate status. No Target, Result, graph, route or verifier changes.
