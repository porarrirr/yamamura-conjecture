# Harmonic trees and finite-field norm filters for 24 ramified primes

Role: mathematical research; target/exploration; refs #1, #40, #113, #117, #121, #125, #135. New delta is the completed 24 harmonic trees, norm-based odd-order filter and 316 certified leading bands, including the exceptional degree-27 factor for p=257. These are candidate mathematical results, not kernel-verified. No change to target, graph or active route.

## Claim

Let P={211,223,227,239,241,251,257,263,277,281,293,307,311,317,331,337,347,349,353,367,373,379,383,389}. For p in P, n=m p^a, m positive odd, p not dividing m, a positive odd, write h=floor(log_p m), b=floor(m/p^h). Then disc(F_n) has odd p-valuation under either condition:
1. ord_r(p) is even for every prime r dividing m (no restriction on b).
2. b is in the certified table below (no restriction on ord_r(p)).
For p=257,b=86 the same conclusion holds if gcd(m,257^18+257^9+1)=1. More generally it holds if the explicit degree-27 factor in the checker does not divide X^m-1 over F_257. The published alternating containment then implies Yamamura in all these cases. No claim that these degrees were not independently covered by other local witnesses.

## Proof candidate

Put H_m=sum_(j=1)^m 1/j and A=p^(h+a) F_n. By the discriminant identity (Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, equation (2)), v_p(disc F_n)=a+v_p(Res(G_n,A)) modulo 2, where G_n=(X^n-1)/(X-1); the normalization exponent is even because n is odd. The irreducibility result in the same literature implies all critical values are nonzero.

Every n-th root decomposes uniquely into a tame m-th root eta and a wild p^a-th root xi. The full product over xi of A(eta xi) lies in the unramified field Q_p(mu_m), is integral and nonzero. Under Frobenius all conjugate products have equal integral valuations. Thus any even-degree orbit contributes an even total, without a bound on valuation depth. For a nonidentity tame eta, reduction of A modulo p equals H_b(X)^(p^(h+a)), where H_b(X)=sum_(j=1)^b X^j/j over F_p; this follows because only coefficient indices divisible by p^(h+a) survive. Consequently any nonidentity tame orbit whose reduction is not a root of H_b contributes zero. Reduction identifies the tame roots with their finite-field images and preserves order. Since m is odd, the only obstruction is a nonidentity odd-order root of H_b of odd Frobenius degree whose order divides m. Condition 1 removes every such orbit. Condition 2 excludes them by the following certificate.

For a monic irreducible factor f of H_b(X)/X of odd degree d, the norm of a root alpha down to F_p is (-1)^d f(0)=-f(0). The norm exponent (p^d-1)/(p-1)=1+p+...+p^(d-1) is odd. Raising an element of finite order to an odd power preserves whether its order is odd. Therefore alpha has odd order if and only if (-f(0))^u=1, where u is the odd part of p-1. The factor X-1 is excluded since its root belongs to the identity fiber. The checker verifies each factor is irreducible, multiplies back to the original polynomial, and independently checks the order condition by modular exponentiation of X to the odd part of p^d-1. It finds the following safe b (not merely a sample of roots):

|p|safe b|
|---:|---|
|211|1,6,9,13,15|
|223|1,2,3,4,5,7,11,14,15|
|227|1,4,7,11,12,13,15|
|239|1,2,5,7,8,9,10,11,15,16|
|241|1,2,3,4,5,6,7,8,9,10,12,13,14|
|251|1,3,5,6,7,14,15|
|257|1–85,87–96|
|263|1,2,3,5,6,8,14|
|277|1,2,4,6,7,8,11,15,16|
|281|1,3,4,6,7,9,10,11,12,13,14,15,16|
|293|1,2,4,5,6,7,8,9,10,12,13,14,15,16|
|307|1,3,4,5,6,12|
|311|1,2,3,4,7,9,14,15|
|317|1,2,3,4,5,7,8,9,10,11,12,13,14,15,16|
|331|1,3,5,6,11,16|
|337|1,2,3,4,5,7,8,9,10,11,12,13,14,16|
|347|1,3,4,9,10,12,14,16|
|349|1,2,3,4,5,6,7,10,13,15,16|
|353|1,2,3,4,5,6,7,8,9,10,11,12,13,15|
|367|1,2,4,6,7,12,14|
|373|1,2,3,5,7,8,11,13,14,16|
|379|1,3,4,5,6,7,11,12,13|
|383|1,2,3,5,6,7,9|
|389|1,2,3,4,5,6,8,9,10,12,13,16|

For p=257,b=86 exactly one nonidentity factor of odd degree and odd root order remains. The checker records its descending coefficients (BAD86), verifies its irreducibility and degree 27, and checks the odd-order condition. Its roots lie in F_(257^27) but not F_(257^9), hence their order divides 257^27-1 but not 257^9-1. The quotient is 257^18+257^9+1. If m is coprime to this quotient, gcd(m,257^27-1) divides 257^9-1, so no root of this factor has order dividing m. This is a precise sufficient condition, not an assertion that all b=86 have a nonsquare discriminant. For example m=61 at p=257 is a safe band and ord_61(257)=3, so this family does not require the earlier global even-order hypothesis. The family n=61*257^(2k+1), k>=0, follows.

### Identity fiber

The entire identity contribution is even as follows (local expansion as in #125/#135, restated to show all assumptions). If a=1, for xi^p=1 and xi!=1:
 A(xi)=p^h(H_m+p)+p^(h+1) S(xi),
 S(X)=sum_(r=1)^(p-1) X^r sum_(j=0)^(m-1) 1/(jp+r).
All coefficients of S are integral, S(1)=0 mod p and S'(1)=m(p-1) mod p !=0. Thus v(S(xi))=1/(p-1) by the uniquely minimal linear term. If v_p(H_m+p)<=1 the first summand has smaller integral valuation and the p-1 nontrivial xi contribute an even sum.

If a>=2, split the terms by p-valuation. Terms with index divisible by p^a give exactly p^h H_m, the next layer is p^(h+1) times a sum which vanishes in the residue field (all p-1 unit denominators occur m times and xi reduces to 1), and the constant and all lower layers have valuation at least h+2. Hence v(A(xi)-p^h H_m)>h+1. If v_p(H_m)<=1, the whole p^a-1 nontrivial roots contribute (p^a-1)(h+v_p(H_m)), even. This proves v_p(disc F_n)=a mod2 under either criterion once the harmonic exceptions are excluded.

### Complete harmonic certificates

For each of the 24 p, the exact finite tree J_p={m>=1:v_p(H_m)>=1} is exhausted by the checker, not bounded in m. Use U(N)=sum_(j<=N,p not dividing j)1/j. H_(pB+r)=H_B/p+U(pB+r), 0<=r<p. If B>=1 is not in J_p its children cannot be in J_p, since the first term has negative valuation and U is integral. Otherwise the child test is H_B/p+H_r=0 mod p. Start from all 1<=m<p. For precision K, the block function f(B)=sum_(s=1)^(p-1)1/(pB+s) is a polynomial in B of degree <=K-1 modulo p^K by the finite geometric expansion. Newton finite differences and the integer hockey-stick identity give U(pB)=sum_(j=1)^K binom(B,j) Delta^(j-1)f(0) mod p^K. At each generation the available precision decreases by one, and the checker raises an error if it runs out before an empty generation. All terminal positive nodes retain at least two digits, enough to test both congruences. Across 24 complete trees there are 395 positive nodes; no odd p-free node has H_m=-p mod p^2 or H_m=0 mod p^2. Nodes outside J_p cannot satisfy either condition. This proves v_p(H_m+p)<=1 and v_p(H_m)<=1 for every allowed m.

## Replay and boundaries

Run:
    python3 Yamamura/Research/check_odd_orbit_harmonic_211_389.py

Equivalent exact Python replay passed (SymPy 1.14.0): 24 complete trees, 395 positive nodes, 464 leading-band polynomials, 316 safe bands, 1 unique bad factor at p=257,b=86. Wall 14.76 s, peak RSS 128652 KiB. An independent polynomial Euclidean-gcd and modular power implementation also agreed on all 384 initial bands (b<=16 for all 24 p), and p=257 through b=40. Factorization is used for discovery but each factor is checked for irreducibility and product reconstruction. The direct odd-order power test cross-checks the norm shortcut. Do not run with Python -O. The examined limits b<=16 or b<=96 are finite, and no claim beyond them except the order-based criterion. The b=86 factor is an obstruction to extending the blanket safe-band claim, not a counterexample to Yamamura.

Lean/lake/elan absent; cache, repository unit tests and verify.py NOT RUN. First unresolved formal goal: norm valuation parity on unramified whole wild fibers (#113/#121), together with the identity-fiber Taylor calculation and certified finite harmonic recurrence. Formal finite-field factor certificates need kernel checks and connection to #117. Next:
    lake exe cache get
    python3 Yamamura/Research/check_odd_orbit_harmonic_211_389.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Remaining mathematical obstacle: odd-square degrees have no odd prime exponent at all; even within nonsquare degrees the finite set of p and bands cannot cover every degree. Next test: extend the factor norm sieve to all b<p for p=257, and classify the exceptional root-order divisibility conditions, then investigate even-exponent unit squareclasses rather than valuation alone. No full proof/refutation or graph promotion.
