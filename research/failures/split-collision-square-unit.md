# Split-prime odd/odd collision can have square total local class

Refs #1 (target, exploration), #62/#64/#73, #4/#151. Primary role: refutation research. This refutes the possible rescue suggested in #73 (odd/odd collisions may always give nonsquare normalized units), not the target. No graph, active route, or target edits.

## Exact auxiliary claim refuted

For an odd square n, write D=disc(F_n), L=lcm(1,...,n), R_d=Res(Phi_d,L F_n) for d>1 dividing n. The implication

    p>n prime, p=1 mod n, v_p(R_n) odd,
    v_p(product_(1<d<n,d|n) R_d) odd
    ==> D is nonsquare in Q_p

is false, even if precisely two critical values have valuation one and all others valuation zero, and even in the third dyadic quarter where the usual 2-adic test gives a square.

## Certificates

Both p are prime by trial division; w has exact order n. The complete lists of nonidentity critical zeros modulo p (all other values are units) are:

| n | p | w | j | w^j mod p | exact order | F_n(w^j)/p mod p |
| --- | --- | --- | --- | --- | --- | --- |
| 127449=357^2 | 254899=2n+1 | 4 | 7575 | 99190 | 42483 | 106712 |
| 127449 | 254899 | 4 | 62464 | 68735 | 127449 | 188671 |
| 1750329=1323^2 | 7001317=4n+1 | 1296 | 1289041 | 5849595 | 1750329 | 2153034 |
| 1750329 | 7001317 | 1296 | 1499001 | 3548797 | 83349 | 1038212 |

Here F_n is p-integral. Each nonidentity root of X^n-1 modulo p lifts uniquely to an nth root z in Z_p. Since F_n'(x)=G_n(x)=0 mod p at such a root, F_n(z)=F_n(x) mod p^2 for any integral representative x. The nonzero divided values in the table prove valuation one. Because p>n, L is a unit. Therefore in each case the primitive and one proper cyclotomic factor each have valuation one, and every other factor has valuation zero. The discriminant identity for n=1 mod 4 gives D=n product F_n(z) over all nonidentity nth roots. Thus v_p(D)=2. The product of the unit critical values and the two divided critical values, times n, gives the exact normalized residues:

| n | p | D/p^2 mod p | square root mod p |
| --- | --- | --- | --- |
| 127449 | 254899 | 118674 | 138662 |
| 1750329 | 7001317 | 4642727 | 2104656 |

These nonzero residues are squares, so Hensel gives D in Q_p^{*2}.

The second n lies in [3*2^19,7*2^18) = [1572864,1835008), the third quarter of [2^20,2^21). By #4/#168, D is square in Q_2 as well. It is nonetheless nonsquare over Q: p=7 is in the second leading band, 2*7^7 <= n < 3*7^7. The compressed resultant from #2/#151 has squareclass (2^n+1)/3 = 3 mod 7 (since 3|n), a nonresidue. The prefactor n and denominator scaling are squares; this argument permits p dividing n because the resultant reduction uses multiplicativity and Frobenius and requires no separability. Thus this is not a counterexample to Yamamura.

## Independent exact verification

Discovery used a mixed-radix DFT of the coefficient vector mod p. For each prime q|sqrt(n), first fold coefficients modulo n/q and transform at w^q to detect imprimitive zeros. Only then evaluate all n roots. Singular values are computed via Horner modulo p^2, lifting coefficient inverses by Newton inversion. Two searches stopped at their first square-unit collision: odd roots 317..701, with at least two distinct prime divisors all <=31, p=kn+1 with k even <=60; and odd roots 3..2001 subject to the same factor restriction, third dyadic quarter only, k even <=12. No exhaustive coverage claim for those search rectangles. An intermediate hard-quarter scan (roots 3..1001, k<=100, same factor restriction) had 306 prime pairs, three imprimitive-hit pairs and zero odd/odd collisions; broader attempted scans timed out and are not coverage claims.

The committed independent replay uses neither a DFT nor the modular inverse recurrence. For p=kn+1 and g with g^k=w of order n, set h=g^n of exact order k (k=2 or 4). In F_p, the finite logarithm L_p(t)=(1-t^p-(1-t)^p)/p mod p, with quotient taken on integer representatives, has coefficients 1/j for 1<=j<p by the binomial theorem. Summing L_p(h^r*y) over 0<=r<k projects onto exponents divisible by k, giving F_n(y^k)=1+sum L_p(h^r*y). Pair h^r with -h^r; the odd p powers cancel exactly for opposite integer representatives. Hence F_n(y^k)=1+(k-sum_(r<k/2)((1-h^r*y)^p+(1+h^r*y)^p))/p mod p. The checker evaluates this numerator mod p^2 at every y=g^j, 1<=j<n. For each zero, an independent extended-Euclid inverse Horner evaluation modulo p^2 at x and x+p gives the table. The checker verifies primality by trial division, orders, the two-zero count, primitive count, normalized unit and Euler criterion. All computations exact; 128-bit intermediates avoid overflow for products mod p^2. A separate Python finite-log/Horner check independently confirmed the first case.

    g++ -O3 -std=c++17 -Wall -Wextra Yamamura/Research/check_split_collision_square_unit.cpp -o /tmp/check_split_collision
    /tmp/check_split_collision

Local equivalent replay PASS: 1,877,776 nonidentity values total (127448+1750328); four singular lifts with shifted-representative controls; 1.72 seconds, 1536 KiB RSS. Compiler version recorded separately in PR if available. No claim of universal local squareness or a global square discriminant.

## Consequence and handoff

Any proof that extracts a primitive odd valuation cannot assume either parity isolation or that an odd/odd collision necessarily yields a nonsquare local unit. A different prime or a global argument is required. The second example shows this remains relevant after the dyadic reduction. This does not refute the existential possibility of some other private prime for each n, nor the prime-power-only rescue.

Lean/lake/elan absent and git checkout failed DNS (Could not resolve host: github.com); Lean, cache, project tests and verifier NOT RUN. Candidate/refutation evidence only. The stationary first-order congruence is kernel-checked in `Yamamura.Research.StationaryTaylorCongruence`. First remaining formal goal: the finite-log root-of-unity filter, followed by kernel-checked evaluation of these certificates (or a more compact certified gcd plus resultant computation). Next commands: replay above; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. No formal or linked declarations promoted.
