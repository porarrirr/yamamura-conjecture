# Band m = 1, 2, 3 Exact Resultant Identities and the Odd-Square Obstruction

## Summary

For the truncated logarithmic polynomial
$$F_n(X) = 1 + \sum_{k=1}^n \frac{X^k}{k} \in \mathbb{Q}[X], \qquad G_n(X) = F_n'(X) = \sum_{k=0}^{n-1} X^k = \frac{X^n - 1}{X - 1},$$
the known reduction (Shokri–Shaffaf–Taleb 2019; Cullinan–Gajek-Leonard 2025) reduces Yamamura's conjecture $\mathrm{Gal}(F_n/\mathbb{Q}) \cong S_n$ for $n > 1$ to proving $\operatorname{disc}(F_n) \notin (\mathbb{Q}^\times)^2$.

For any odd prime $p$ and integer $r \ge 1$ such that $m p^r \le n < (m+1) p^r$ ($1 \le m < p$), the $p$-cleared polynomial $p^r F_n(X) \in \mathbb{Z}_{(p)}[X]$ reduces modulo $p$ to $(H_m(X))^{p^r}$, where
$$H_m(X) = \sum_{j=1}^m \frac{X^j}{j} \in \mathbb{F}_p[X].$$

## Kernel-Verified Lean 4 Results (`Yamamura/Research/BandResultants.lean`)

All results below are formalized in Lean v4.36.0 (`Yamamura/Research/BandResultants.lean`) and verified via `python3 scripts/verify.py` (including `leanchecker` replay, zero `sorry`, `Yamamura/Target.lean` untouched):

1. **Band $m = 1$ (`resultant_geomPoly_X_pow`, `resultant_geomPoly_X_pow_odd`)**:
   Over any nontrivial commutative ring $R$ and $n \ge 1$,
   $$\operatorname{Res}(G_n, X^k) = (-1)^{(n-1)k},$$
   hence $\operatorname{Res}(G_n, X^k) = 1$ for all odd $n$.
   - *Consequence*: For non-square $n \equiv 1 \pmod 4$, any prime $p \nmid n$ with $p^r \le n < 2p^r$ and $\left(\frac{n}{p}\right) = -1$ certifies $\operatorname{disc}(F_n) \notin (\mathbb{Q}_p^\times)^2$. For odd squares $n = s^2$, Band $m = 1$ yields $+1$ identically.

2. **Band $m = 2$ (`three_mul_resultant_geomPoly_X_add_two`, `band2_frobenius_resultant`)**:
   Over any nontrivial commutative ring $R$ and $n \ge 1$,
   $$3 \cdot \operatorname{Res}(G_n, X + 2) = 2^n - (-1)^n.$$
   Over any field $F$ with $2, 3 \neq 0$ and odd $n$, for $H_2(X) = X + 2^{-1} X^2$,
   $$\operatorname{Res}(G_n, H_2^q) = \left(2^{-(n-1)} \cdot 3^{-1} (2^n + 1)\right)^q.$$

3. **Band $m = 3$ Lucas Resultant Identity (`resultant_quad3_X_pow_sub_one_int`, `eleven_mul_resultant_geomPoly_quad3`, `band3_frobenius_resultant`)**:
   Define the integer Lucas sequence $u_0 = 2$, $u_1 = -3$, $u_{n+2} = -3 u_{n+1} - 12 u_n$ (`lucas3`), and $Q_3(X) = 2X^2 + 3X + 6$ (`quad3`). Using an explicit polynomial division recurrence $2^n X^n = Q_3(X) q_n(X) + (a_n X + b_n)$ in $\mathbb{Z}[X]$ (avoiding complex roots entirely), we prove over **every** commutative ring $R$ and $n \ge 1$:
   $$11 \cdot \operatorname{Res}(G_n, 2X^2 + 3X + 6) = 6^n + 2^n - u_n.$$
   Over any field $F$ with $2, 3, 11 \neq 0$ and odd $n$, for $H_3(X) = X + 2^{-1} X^2 + 3^{-1} X^3$:
   $$\operatorname{Res}(G_n, H_3^q) = \left(6^{-(n-1)} \cdot 11^{-1} (6^n + 2^n - u_n)\right)^q.$$

4. **Finite-field certificate for $n = 25$ (`band3_cert_n25_p7`)**:
   Among all 500 odd squares $n = s^2$ ($3 \le s \le 1001$, $n \le 1{,}002{,}001$):
   - 379 are eliminated by the 2-adic mod-8 quarter-band test (leaving 121 in $[3Q/2, 7Q/4)$).
   - 120 of the remaining 121 are eliminated by nonsingular Band $m = 2$ primes $p \in (n/3, n/2]$, leaving **only** $n = 25$ (where $p = 11$ is singular since $11 \mid 2^{25} + 1$).
   - `band3_cert_n25_p7` formally proves $\operatorname{Res}(G_{25}, Q_3) = 3 \in \mathbb{Z}/7\mathbb{Z}$ and $\neg \mathrm{IsSquare}(3 : \mathbb{Z}/7\mathbb{Z})$. The connection from this finite-field certificate to the rational discriminant remains to be formalized. A separate exhaustive check of the stated 500-degree sample reproduced all three counts.

## Core Obstructions to a Full Proof

1. **Fixed-prime obstruction**: Proof candidates in the cited PRs propose that for any fixed finite set of primes $S$, infinitely many odd squares $n = s^2$ have $\operatorname{disc}(F_n) \in (\mathbb{Q}_p^\times)^2$ for all $p \in S \cup \{\infty\}$ (cf. PRs #5–#9, #14, #158, #163).
2. **Self-prime obstruction for prime squares $n = p^2$**: For every odd prime $p$, $p^2 F_{p^2}(\zeta) \equiv 1 \pmod p$ for all nontrivial $p^2$-th roots of unity $\zeta$, so $\operatorname{Res}(G_{p^2}, p^2 F_{p^2}) \equiv 1 \pmod p$ and $\operatorname{disc}(F_{p^2}) \in (\mathbb{Q}_p^\times)^2$ identically.
3. **Prime selection in degree-dependent bands $m \ge 2$**: For odd squares $n = s^2$, Band $m = 1$ gives $+1$ identically, while Band $m = 2$ tests $\left(\frac{3(2^n+1)}{p}\right)$ at primes $p \le n/2$ (and Band $m = 3$ tests $\left(\frac{11(6^n+2^n-u_n)}{p}\right)$ at $p \le n/3$). A bound for the least quadratic nonresidue does not ensure that a prime in the prescribed band witnesses nonsquareness.

## Most Promising Next Directions

1. **Formalization**: Connect `BandResultants.lean` to the rational discriminant `disc(F_n)` (via `p`-adic localization / cleared integer resultant `L_n F_n`), and integrate with separability (PR #148), alternating containment (PR #143), and the 2-adic mod-8 formula (PR #168).
2. **Mathematical breakthrough needed for odd squares $n = s^2$**: Either (a) a global Diophantine / algebraic-integer obstruction on $P_{s^2} = \prod_{d \mid s^2, d > 1} N_{\mathbb{Q}(\zeta_d)/\mathbb{Q}}(\widetilde{F}_{s^2}(\zeta_d)) = \square$ (e.g., controlling $\gcd(A_p, B_p)$ and cyclotomic norm units), or (b) a new local mechanism at primes $p > n$ (e.g., via $F_{p-1}(X) \equiv 1 - \frac{(1-X)^p - 1 + X^p}{p} \pmod p$) or a multi-band / singular-prime argument that bypasses the exponential conductor barrier.
