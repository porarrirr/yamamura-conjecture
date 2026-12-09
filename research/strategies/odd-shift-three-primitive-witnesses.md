# Primitive odd-shift-three witnesses in the second band

Refs #1 (target/exploration), #151, #177, #186, #188. Primary role: mathematical research. No Target, Result, graph or active-route edits. Mathematical candidate; Lean not run.

## Exact theorem and proof

Let n=s²>1 with s odd, M_-=(n−3)/2 and M_+=(n+3)/4 (both positive odd integers). For each squarefree divisor r>1 of M_-, there exists a prime p with ord_p(2)=r, (3/p)=−1, and odd valuation in Phi_r(2). Different r yield different primes. Every such prime is a discriminant witness if 2p^e<=n<3p^e for some e>=1, including p|n. Thus there are at least 2^omega(M_-)-1 distinct candidate primes before band restrictions.

For odd squarefree r>1, C=Phi_r(2)=product_(d|r)(2^d−1)^mu(r/d). Mod 3 all factors are 1, and mod 4 those with d>1 are −1; their exponent sum is −mu(r), odd. Thus C=7 mod12 and (3/C)=−1. Some prime divisor p has negative (3/p) and odd valuation; p is neither 2 nor 3. If p|r then s²=3 mod p, contradicting this character. Therefore p∤r, and the separable factorization of X^r−1 modulo p shows ord_p(2)=r. No exceptional nonprimitive factor can absorb the negative sign, unlike the general #188 case.

For the local bridge, put q=p^e and G_n=F'_n=1+X+...+X^(n−1). The polynomial qF_n is p-integral, with reduction X^q+(1/2)X^(2q)=(X(X+2)/2)^q. By the monic resultant product formula (including repeated roots), Res(G_n,qF_n)=2^(-(n−1)) (2^n+1)/3 mod p. The positive discriminant identity is q^(n−1) D_n=n Res(G_n,qF_n). Since n=s² and n−1 even, the factors n, q^(n−1), and 2^(n−1) are squares. For n=3 mod r, 2^n=8 mod p and the nonzero local class is [3], a nonsquare. This reasoning includes ramified p|n. For n=−3 mod r, the residue (2^n+1)/3=3/8; 2 is a square mod p because its order is odd, so the local class is again [3]. Hensel gives the stated p-adic class, not just a finite field test.

## Plus-three and joint count

For squarefree r>1 dividing M_+, the same negative-character prime exists but may be nonprimitive. By the exact nonprimitive factor lemma of #188, the only possible nonprimitive divisor of Phi_r(2) is the largest prime P of r, with valuation 1 and ord_P(2)=r/P. Thus only when P has negative (3/P) and r=P ord_P(2) can the primitive negative-character existence argument fail. For each possible largest prime at most one r is exceptional, and the smallest prime cannot be the largest of an exceptional r. At least 2^omega(M_+)−omega(M_+) distinct primitive candidates therefore exist; any satisfying the band condition proves nonsquareness. The exception is genuine: r=21, C=7*337, only negative factor 7 has order 3, while ord_337(2)=21; n=81 is an example with 21|M_+.

Define k0=omega(s), k-=omega(M_-), k+=omega(M_+), k1=omega((n+1)/2), k2=omega(n−2). Combining #188, #177 and #186 with the two new counts gives at least

 (2^k0−k0)+(2^k−−1)+(2^k+−k+)+(2^k1−1)+(2^k2−1)−2*[3|s]

 distinct potential primes. Indeed odd exact orders dividing s,M_-,M_+ overlap only at order 3 (their pairwise gcd divides 3); all three have order-3 candidate 7 if 3|s. The two even-order constructions are disjoint since gcd((n+1)/2,n−2)=1 for square n (3∤n−2). Odd and even orders cannot coincide. Here 2^k− means 2 to the power k-minus and similarly k+. No admissibility conclusion follows from this bound.

## Exact tests and limits

Run python3 Yamamura/Research/check_odd_shift_three.py 200000 100000. Local Python 3.13.5/SymPy 1.14.0 exact run: 61 squarefree cyclotomic congruences, 26 complete factorizations, one genuine plus-three exception r=21 in the tested range, 3 independent full coefficient-reduction modular resultants. For p<=200000 and odd roots s<=100000, all admissible exponents of eligible primes were checked with congruence roots; every witness checked by Euler criterion. Minus-three: 6117 triples, 5772 roots, 834 hard-quarter roots, 550 ramified triples. Plus-three: 6829 triples, 6235 roots, 818 hard-quarter roots, 555 ramified triples. The union adds 3053 distinct roots (674 hard-quarter) relative to the same-bounds union of the restricted #177/#186/#188 criteria, not relative to all earlier PRs (e.g. #166). Examples: n=423801,p=178481,r=23,e=1 (minus-three); n=221841,p=83791,r=399,e=1 (plus-three); n=1585081,p=89,r=11,e=3 (minus-three). Runtime 2.26 s/141216 KiB. Fresh checkout replay not run.

Pointwise obstruction: n=49 (hard quarter). M_-=23, M_+=13 are prime. Every odd exact-order prime for these orders has p>=2r+1>49/2; neither new route applies. Indeed all five restricted routes fail here: #188 r=7 gives p=127; #186 r=47 forces p>=95; #177 r=5 gives Phi_10(2)=11, whose powers miss the second band [49/3,49/2]. But p=19 has ord_p(2)=18 and 2*19<=49<3*19; (2^49+1)/3=14 mod19 is nonsquare. This is not a target counterexample. The new count does not resolve even the combination of restricted criteria pointwise. Next mathematical goal: select an admissible order/prime without restricting it to squarefree divisors of these five shifts, or use a different global obstruction.

## Formal handoff

Lean/lake/elan absent; git ls-remote failed DNS. Lean/cache/repository unit tests/verifier NOT RUN. First formal goal: squarefree cyclotomic mod12 and negative Jacobi prime extraction, then eliminate p|r by s²=3 mod p, then use the #151 resultant bridge. Next commands: python3 Yamamura/Research/check_odd_shift_three.py 200000 100000; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. No complete proof or refutation claimed.
