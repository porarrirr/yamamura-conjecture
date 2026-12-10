# A ramified-sector Jacobi sign forces odd valuations in inert prime classes

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7576043966)), #253, #476, #504, #513, #518, #531. Exploration only; target/result/graph/workflows/verifier unchanged.

## Exact signed projection

Let n be an odd square, q an odd prime divisor of n, N=n/q^v_q(n), and D=lcm(1,…,n). Let
`B = Res(G_N,D F_n)`, the product of all **q-free** conductor factors (empty product if N=1). The polynomial is at the original degree n. Its critical values are nonzero (e.g. their 2-normalized values are units by monomial reduction) and complex conjugate pairs give a positive integer. Write B₀=B/q^v_q(B).

At any prime p≠q with Legendre (p/q)=−1, ord_q(p) is even. For every conductor d|n containing q, the residue degree at p is the order of p mod the prime-to-p part of d, hence divisible by the even ord_q(p). This remains true if p itself divides d, since removing its p-primary part does not remove q. Thus the **omitted q-divisible factors all have even p-valuation**. The rational discriminant differs from the full conductor product only by a square, so
```
v_p(disc(F_n)) ≡ v_p(B)   (mod 2)   for every (p/q)=−1.
```
Consequently **(B₀/q) is the parity product of all actual inert-class odd-valuation witnesses**. A negative value proves at least one such prime distinct from q; a positive value and an odd number of already identified witnesses proves another one exists. Neither inference requires factoring B or assumes a tame/full local unit relation at q. This is distinct from assuming the full rational discriminant is known in Q_q.

## All mixed ramified angular units are square

The same residue argument also applies to **each individual** positive norm R_d with q∣d: every p≠q with (p/q)=−1 occurs to even valuation. Therefore its q-unit part has Legendre symbol +1. In local squareclass language R_d is either a square or q times a square in Q_q, according only to v_q(R_d), irrespective of mixed wild angular corrections. Equivalently use the quadratic subfield Q(sqrt(q*)) of Q(ζ_d), q*=(-1)^((q−1)/2)q: a ramified local norm of a unit has square residue, and the norm of sqrt(q*) is −q*, with (−q*)/q itself square mod q. Thus the normalized full q-unit symbol equals the q-free sector's symbol. The gain is eliminating mixed angular calculations and using the projected pure sector to sieve other-prime supports, not asserting an independent sign. `node Yamamura/Research/check_mixed_ramified_norm_small.js` checks 14 actual mixed units with integer Bareiss determinants, including a mixed norm with v₁₁=10.

## A family of residue-constrained witnesses

For n=3^(2a)·7^(2b), a,b≥1, take q=7,N=3^(2a). Put 7^e≤n<7^(e+1), m=floor(n/7^e). At 7 the normalized polynomial is (X sum_(j=1)^m X^(j−1)/j)^(7^e). If m=2 or 4, the q-free sector is a unit at 7 and its quadratic symbol is negative. At m=2 the regular quotient is G_N(−2)=3 mod 7 (−2 has order six); at m=4 the monic leading factor is (X−3)(X+1)^2, giving G_N(3)=6 times a unit square. Thus **every such n has a witness away from 7 in the residue classes 10,13,19 mod 21**. Indeed p=3 has a square discriminant by #58, and p≡2 mod3 would also give even valuation in the retained 3-sector. The 7-leading digit is fixed as b grows with a fixed; in particular the #510 m=2 tower has an inert-class witness in addition to its ramified 7-witness throughout its strict-Q3 subfamily.

## An above-degree existence proof and actual parity accounting

- At n=1750329 (N=729, 7-leading band 2), the exact below-degree sieve covers **all 17,387 eligible primes p≤n/2** with p≡1 mod 3 and (p/7)=−1. Its only retained stations are p=73 and p=223, each one simple-lift depth-one root (digits 71 and 12). The first band above n/2 is a monomial, hence the count of inert odd witnesses through n is exactly two. The negative Jacobi sign forces an additional **p>n in an inert 7-class**, independent of #518's two p≡1 mod189 witnesses (which split modulo 7 and do not count here). This is a proof of existence, not an explicit location or the conductor-189 mark.
- At n=26040609 (N=531441, 7-leading band 4), an exact sieve covers all **212,667** eligible p≤n/2. It gives seven stationary primes, each at depth one on all its retained roots. Two have even parity (19,39367) and exactly five have odd parity (26479,57097,472393,481141,8503057). The last has m=3, root z=5104474 of exact order 531441 and normalized digit 7442973. The odd count already explains the negative sector sign below n; an above-degree odd support here is not forced by this sign alone. All these inert witnesses are independent of #522's different order-35721 above-degree certificate.
- At n=234365481 (N=4782969, 7-leading band 5), the exact q-free unit is 4 at 7, so the number of inert odd witnesses is even. The checked primes 13,271 and #531's 2219297617 give three; the predicted further witness is recovered at **p=1459**, m=110, retained root 782 of order 729, digit 289. This does not assert the list of four is exhaustive.

The lower support screen uses the proof-specific cap: for p≡1 mod3 a leading root of degree at most m−1 has 3-primary order exponent at most v_3(p−1)+floor(log_3(m−1)) by LTE. Replacing N by this capped 3-power in the Euclidean mask cannot lose an actual station. The singleton masks and depth digits are all independently rechecked.

```sh
node Yamamura/Research/check_inert7_sector_probe.js
g++ -O3 -std=c++17 Yamamura/Research/check_inert7_sector_below.cpp -o /tmp/check-inert7
/tmp/check-inert7 1750329 729
/tmp/check-inert7 26040609 531441
```

Exact arithmetic. Lean 4.36.0 now compiles `Yamamura.Research.RamifiedSectorJacobiProbe` with no `sorry`: kernel-checked tame-sector unit signs, retained inert-prime residue classes, anchor conductor dimensions, and exact replay dimensions. Residue-degree norm valuations, angular-unit determinant identities, complete below-degree sieves, and the actual discriminant bridge remain unformalized. PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. The pointwise forcing uses the explicit q-free sign; it is not asserted to be negative in every leading band and is not a uniform proof of Yamamura.

An additional bounded check at n=1750329 tested the first 1,200 completely split 3-sector inert primes p≡1 mod729 in (n,21027277], all empty. The existence proof is unaffected: it does not require complete splitting or limit the witness to that interval.

## Lean verification status

`Yamamura.Research.RamifiedSectorJacobiProbe` compiles under Lean 4.36 and is kernel-checked: inert-sector sign certificates, residue-class forcing arithmetic in the `3/7` tower classes `10,13,19 mod 21`, exact low-cut census dimensions, and witness arithmetic at the three strict-Q3 controls. Registered as graph node `ramified-sector-jacobi-probe-input`. Norm valuation by residue degree and the Jacobi product bridge remain unformalized.
