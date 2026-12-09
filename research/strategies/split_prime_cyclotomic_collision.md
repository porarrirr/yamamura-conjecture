# Split-prime cyclotomic collision (target, exploration)

Refs #1, #2, #3, #53. Primary role: refutation research; the nilpotent stationary Taylor congruence is Lean verified, while Hensel/resultant correspondence is not. This does not refute Yamamura's conjecture. It refutes unconditional primitive/imprimitive valuation isolation for general odd square degrees. No selected route or target changes.

Let n be odd, p>n prime with n|(p-1), L=lcm(1,...,n), A=L F_n, and R_d=Res(Phi_d,A) for d|n, d>1. Choose w of exact order n in F_p. Write z_j=w^j mod p as an integer representative. Each z_j for 1<=j<n lifts uniquely to an n-th root alpha_j in Z_p by Hensel (p does not divide n). For j nonzero, F'_n(z_j)=G_n(z_j)=0 mod p, where G_n=1+X+...+X^(n-1). Since p>n all coefficients are p-integral, Taylor expansion yields F_n(alpha_j)=F_n(z_j) mod p^2, independently of the representative. The abstract first-order nilpotent stationary congruence is kernel-checked in `Yamamura.Research.StationaryTaylorCongruence`; the p-integral instantiation is not.

If F_n(z_j) mod p is nonzero, that root contributes valuation zero. If it vanishes but F_n(z_j)=p*u_j mod p^2 with u_j nonzero mod p, its valuation is exactly one. In the latter case the normalized unit is u_j. For each divisor d, v_p(R_d) is the number of such simple-valuation zeros of order d provided all zeros of order d have valuation one; the factor L is a p-unit. The adjective simple here refers to valuation one, NOT to a simple root of F_n mod p.

For n=1 mod 4 the discriminant identity is D=n prod_{j=1}^{n-1} F_n(alpha_j). If all zeros have valuation one, its valuation is the number of zeros, and normalized unit is n times the product of the nonzero F_n(z_j) mod p and the u_j. The DFT of length n computes every F_n(z_j) mod p with input coefficients c_0=1+1/n, c_k=1/k for 1<=k<n. In a radix-q decomposition, n=q*m and k indexes output, decompose each input index as q*h+r. Then B_r is the length-m DFT of c_{qh+r} with root w^q, and output is sum_{r=0}^{q-1} w^(kr) B_r[k mod m]. Arithmetic cost O(n sum q_i) for the prime factors q_i of n (with multiplicity); p^2 evaluation is O(n) per zero. It works for general odd n, not just prime powers.

## Counterexamples

Each row has exactly two nonidentity zeros mod p. Both have valuation exactly one, and their orders are different, one primitive.

| n | p | w | indices j | orders | units F_n(z_j)/p mod p | D/p^2 mod p |
|---|---|---|---|---|---|---|
| 1089=33^2 | 2179 | 25 | 677,858 | 1089,33 | 1965,1441 | 972 |
| 42025=205^2 | 252151 | 64 | 5597,28000 | 42025,1681 | 118597,182212 | 222727 |
| 47961=219^2 | 95923 | 9 | 9043,38748 | 47961,15987 | 88685,87944 | 29635 |

Each primitive norm has odd valuation 1 at p, canceled by valuation 1 of the indicated imprimitive norm. All other norms have valuation zero. Thus a prime p>n with odd primitive valuation need not have odd total valuation. Moreover the three displayed normalized units are quadratic nonresidues; these are actual local witnesses via units, not via odd valuations. A purely odd-valuation method at these primes loses information.

The general claim is refuted even for n an odd square. This is NOT a counterexample for the restricted prime-power n=q^(2k) problem in #53: none of the three n are prime powers. An additional exact integer-resultant check found n=147, p=491 with valuations (0,1,0,1,0) for d=(3,7,21,49,147), which is another collision but not a square degree.

## Reproduction and limitations

Run python3 Yamamura/Research/split_prime_collision_certificate.py. Python 3.13.5, SymPy 1.14.0, 2.56 s, RSS 135408 KiB. It independently computes all three full finite-field DFTs, verifies root orders, verifies all 1089 evaluations for n=1089 by direct Horner and spot checks the other two DFTs, checks every zero via direct Horner modulo p^2 at z and z+p, and computes the normalized unit. The initial C++ scan examined all odd squares n=t^2, 3<=t<=315, for split primes p<=min(2000000,200n), 1675 (n,p) pairs, 61 zeros, 3 collisions, 53 odd-total-valuation witnesses, no depth>=2 zeros, 282 direct Horner spot checks; C++17 g++ -O3, 20.01s, RSS 5420 KiB. Separately 15253 split prime pairs for odd prime powers q^a<=2500, a>=2, p<=500000 had 14 zeros, no collisions; this bounded experiment does not establish primitive isolation in that family.

The first formal obligation is the stationary lift congruence for p-integral polynomials when the derivative vanishes mod p, then the Hensel root correspondence, resultant evaluation, and checked finite certificates. Lean/lake/elan absent; git ls-remote failed DNS. Lean, cache, unit tests, and verify.py NOT RUN. Next: python3 Yamamura/Research/split_prime_collision_certificate.py; lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. No formal or linked proof-graph changes. Remaining mathematical goal: an unconditional odd valuation OR nonresidue unit in the full discriminant for every odd square. For prime powers, isolate the restricted primitive norm problem or use a parity-weighted sum of local units rather than independent primitive parity.
