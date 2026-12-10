# Whole ramified congruence ladder and two disjoint upper-prime witnesses

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7576533444)), #531, #532, #533, #534. Mathematical exploration; no route, target, result, graph, workflow or verifier changes.

## Prime-power congruence, not just a square symbol

Write `R_d = Res(Phi_d,D F_n)` with `D=lcm(1,...,n)`, and `P=product R_d` over the nontrivial divisors of n. For odd n these norms are positive: complex conjugates pair, and no value at a nonidentity root of unity vanishes since the leading binary denominator layer (2^e F_n) reduces to (X^{2^e}). If q^a divides d, for every p != q the residue degree of **every** place of Q(zeta_d) over p is divisible by ord_(q^a)(p). Indeed its restriction to the q^a cyclotomic subfield is unramified and its residue field degree there is the order of Frobenius on q^a-th roots. This argument also applies when p divides the other part of d. The norm valuation is a sum of residue degrees times integral ideal valuations. Thus
```
U_q(R_d) := R_d / q^v_q(R_d) = product_(p!=q) p^v_p(R_d) = 1 mod q^a.
U_q(P) = U_q(product_(v_q(d)<b) R_d) mod q^b       (b>=1).
```
The latter product always uses the original F_n, and is an equality for the norm product's angular unit, not an equality modulo q^b for an arbitrarily rescaled discriminant. The square prefactor can be discarded for quadratic symbols when n is an odd square, but not for arbitrary higher residues. Equivalently, the successive angular quotients in conductor level j lie in 1+q^j Z_q. This is stronger than being a local square and does not depend on angular depth bounds. It cannot uniformly be strengthened to q^(a+1): e.g. the actual (n,d,q)=(147,147,7) unit is 246 modulo 343, i.e. 1+5*49. The exact integer control also includes (55,55,11), with nonzero valuation 10 and unit 34 modulo 121.

## The two-sign forcing theorem

Suppose n=q^(2a) r^(2b), with distinct odd primes q,r and (q/r)=(r/q)=+1. If the q- and r-angular quadratic symbols are both negative, there are **two different unramified rational primes** with odd discriminant valuation. The first is in
```
(p/q)=-1, ord_r(p) odd;
```
the second in the interchanged class. To see this, express each angular symbol as the product of Legendre symbols from the factorization of P. The ramified prime other than the probe contributes +1 by the mutual residue condition. The binary contribution is +1 because the monomial numerator layer gives v_2(P)=0. If p is inert for q, all q-divisible conductors contribute evenly. If p also has even order mod r, all remaining nontrivial conductors contribute evenly as well. Therefore the parity of the number of odd witnesses in the displayed class is odd; the same applies to its transpose. They are disjoint, since an odd-order element mod an odd prime is a square. The proof gives existence in each class, not just a nonsquare local unit at the two ramified primes.

## Two actual witnesses above the degree, by complete lower cuts

Take n=(37*73)^2=7295401. Its dyadic interval is (6291456,7340032). The q-free sector at q=37 uses N=73^2, m=3, e=4; the q-free sector at q=73 uses N=37^2, m=18, e=3. With K_m=sum_(j=1)^m X^(j-1)/j, the reductions of the normalized norms at these two primes are 29 and 42 respectively, both negative Euler symbols. More precisely these are Res(G_N,q^e F_n) mod q; D/q^e only multiplies each by a square unit. Two independent quotient methods agree on the signs: first Euclidean resultants after X^N-1 reduction modulo (X-1)K_m; second original-exponent geometric folding and a multiplication determinant, with the leading factor restored. The Euclidean reduced residues without leading factors are 22 and 30, not the full normalized residues. The two probes are mutual residues. The two odd-order subgroups each have size 9.

For each class, all eligible p<=n/2 were covered by two implementations. For n/2<p<=n, the leading band is 1, so no normalized station occurs. Native replay uses the **original** exponent N for the gcd of X^N-1 and the band polynomial (deleting the identity). A separate JS census starts with f=ord_r(p). For a leading root of residue degree d<=m−1, require f|d and use v_r(p^d−1)=v_r(p^f−1)+v_r(d/f); hence r^min(2,v_r(p^f−1)+floor(log_r((m−1)/f))) is a valid cap if m−1>=f. It returned the same masks. The simplification using v_r(p−1) is valid only for f=1. In every reported mask, uniqueness makes the root linear; its depth-one digit is computed both at the original residue representative and at its Hensel lift. Other conductor valuations may be nonzero but are even in the class in question.

| Probe q | Eligible lower primes | Complete odd lower witnesses (p,root,first digit) |
|---:|---:|---|
| 37 | 16,376 | (439,274,67), (1753,1751,1005) |
| 73 | 32,606 | (17761,13843,17646), (30119,7705,17200) |

Both lower counts are even. Each class must have an odd number of witnesses with p>7295401, so there are at least **two distinct above-degree odd-valuation primes**, one in each class, without finding them or factoring a large resultant.

## Second anchor: two upper witnesses and one empty lower class

At n=(53·97)^2=26429881, both full angular residues, 51 modulo 53 and 82 modulo 97, are nonresidues. The probes are mutual residues. The exhaustive low cut in the first class has **no** station among 13,495 eligible primes; in the other class exactly four odd stations occur among 107,654 candidates:

| Prime | Root | First digit |
|---:|---:|---:|
| 107 | 33 | 28 |
| 6361 | 157 | 2640 |
| 2782183 | 1220247 | 1732063 |
| 5952007 | 3353039 | 5830400 |

Thus both disjoint classes contain distinct odd-valuation primes above 26429881. This is independent of the preceding anchor. Neither explicit upper prime is located.

## Control: the upper-prime test works with a positive total sign

At n=(37·137)^2=25694761 (strict Q3), the two full leading residues are 3 modulo 37 (positive Euler symbol) and 89 modulo 137 (negative). Among 52,455 lower candidates in the first class, exactly p=391273 has odd valuation. Thus the *positive* total sign forces at least one further odd witness above n in the first class. Among 105,164 in the second, p=5477 has odd valuation; p=149 has two order-37 roots, 33 and 49, with nonzero first digits 125 and 37, so its total contribution is even. The negative total sign of the second class is already explained below n, and gives no upper-witness conclusion in that class. The reduced raw residue 2 at probe 37 has negative symbol, but that raw residue omits a nontrivial leading factor and must not be substituted for the full residue 3.

## Infinite strict-Q3 family with two unramified witnesses

Keep r=73 and vary n_j=73^2*37^(2(1+Tj)), j>=0. The 37-band 3 and its tame exponent remain fixed. Put L=73*lcm_(1<=i<=18)(73^i-1); the roots of (X-1)K_18 over F73 have degrees at most 18 and multiplicities at most 18, so this polynomial divides X^L-1. The only factor of 37 in L is 37 itself: ord_37(73)=2, v_37(73^2-1)=1, and the remaining even multipliers i/2 are at most 9. Let L'=L/37 and T=phi(L'). The variable 73-tame degree is congruent to 37^2 modulo L by Euler and CRT. Thus it keeps the 73-angular sign whenever the 73-band is 18, since exponent-period reduction modulo (X-1)K_18 commutes with exact division by X-1 to give G_N modulo K_18.

The anchor is interior to both the binary strict-Q3 window and the 73-band. Positive returns of j*(2T log_2 37,2T log_73 37) arbitrarily near zero modulo the two-torus occur infinitely often by elementary simultaneous pigeonhole (if the resulting small return times are bounded, an exact return exists and its multiples work). These returns keep both windows. Thus both unramified-witness types occur for infinitely many strict-Q3 square degrees. The claim that both primes are above degree is **only for the exact anchor**, where the lower cuts were performed.

A tighter explicit choice is E=73^12−1=22902048046490258711520 and T=295630500: the program checks X^E=1 in the quotient by (X−1)K_18, v_37(E)=1, and that 37² has exact order T modulo E/37. With this choice j=53 is the first positive joint return, giving n=73²·37^31336833002, with binary exponent 163247770162 and 73-adic band exponent 26373569817. This is certified by integer interval estimates for logarithms using the atanh series with an explicit geometric tail, not by a floating-point phase test or materializing n.

## A computable forbidden window on the explicit large tower member

The fixed cofactor lets the resultant height argument behind #246 remove an interval whose width is not just a fixed band. If $N=73^2$, $p\in[n/M,n]$, $n>M^2$ and the prime is in the 37-inert class, then $p^2>n$ and its band index satisfies $m\le M$. A retained stationary root would imply that $p$ divides the nonzero integer norm $\operatorname{Res}(\Phi_d,L_m K_m)$, where $d>1$ divides $N$ and $L_m=\operatorname{lcm}(1,\ldots,m)$. It is nonzero by the top binary monomial at every root of unity. Every complex conjugate has absolute value at most $m L_m$, so the norm is at most $(M4^M)^{N-1}$. Here $L_m\le 4^m$: the quotient $L_m/L_{\lceil m/2\rceil}$ divides the central binomial coefficient by the valuation of each prime power in $(\lceil m/2\rceil,m]$; induction uses the sum of the two equal central coefficients for odd $m$. Consequently no prime in that interval is an odd-valuation witness in this class whenever $n/M>(M4^M)^{N-1}$.

For the explicit $j=53$ degree, **$M=15,000,000$** satisfies this test: $M<2^{24}$ and $24+5328(2M+24)<163247770162$. Therefore its forced 37-inert odd witness lies either below $n/15,000,000$ or above $n$. The computation does not eliminate the remaining smaller interval at this tower member.

## Replay and open obligation

```sh
node Yamamura/Research/check_ramified_congruence_ladder.js
node Yamamura/Research/check_double_ramified_masks.js
g++ -O3 -std=c++17 Yamamura/Research/check_double_ramified_above.cpp -o /tmp/check-double-ramified
/tmp/check-double-ramified
/tmp/check-double-ramified --control
/tmp/check-double-ramified --second
node Yamamura/Research/check_double_ramified_masks.js 26429881 53 97
node Yamamura/Research/check_double_ramified_masks.js 25694761 37 137
```

Node v24.22.3; GCC C++17. Exact PASS: 17 integer norms/checks (13 next digits nontrivial), six sector signs by two independent finite-field methods, three paired complete lower cuts, depth-one lifts, and exact period and bit-height certificates. Lean 4.36.0 now compiles `Yamamura.Research.RamifiedCongruenceLadder` with no `sorry`: kernel-checked ramified q-unit congruences, sharp-cutoff arithmetic, disjoint-sector anchor dimensions, and exact replay dimensions. Norm valuation divisibility under residue-field restriction, cyclotomic-sector separation, height bounds, complete lower cuts, and the actual discriminant bridge remain unformalized. PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First formal target: norm valuation divisibility under restriction of residue fields, then the two disjoint parity classes. The forced high primes have not been located; no pointwise witness selector for arbitrary Q3 squares follows.

## Lean verification status

`Yamamura.Research.RamifiedCongruenceLadder` compiles under Lean 4.36 and is kernel-checked: q-adic unit congruence certificates, disjoint prime-class parity arithmetic for the two ramified signs, exact lower-cut census dimensions at both hard squares, and tower recurrence dimensions. Registered as graph node `ramified-congruence-ladder-input`. Norm valuation divisibility through residue-field restriction in the cyclotomic tower and uniform pointwise selection remain unformalized.
