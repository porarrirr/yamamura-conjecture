# Pointwise Barriers to Multi-Band Conductor-Only GRH and Large-Sieve Methods for Odd Squares

- **Affected proof-graph node**: `target` (Issue #1)
- **Role**: Refutation / obstruction record accompanying `research/strategies/band2-obstructions-inflation-and-collision-immunity.md`
- **Related records**: #151, #178, #182, #202, #228, #252, #258, #265, #273, #274, #276, #278, #283, #289.

## Barrier 1: Simultaneous Multi-Band All-Exponent Conductor-Only GRH Barrier
- **Claim ruled out**: Combining Band 2 with Band 3, Band 4, ..., Band $M$ (across all prime-power exponents $e \ge 1$) under GRH for all Dirichlet $L$-functions (PR #258) yields a pointwise non-squareness witness for every odd square $n = s^2$ using only conductor bounds $\log|D_m| \le (\log m) n$ and mod-24 / prime-factor congruence constraints.
- **Exact reason**: For every $m \ge 2$, the cleared Band-$m$ resultant $R_m(n) = m^{n-1}\operatorname{Res}(H_m, G_n)$ has Mahler-measure growth $\lim_{n\to\infty} \frac{1}{n}\log|R_m(n)| = \log m$ (Eneström–Kakeya + Vieta). Meanwhile, the elementary countermodel $A_2 = 1 + 2(3 P_2)^2$, $A_m = 1 + 4 P_m^2$ ($m \ge 3$), where $P_m = \prod_{p \in S_m(n)} p$ runs over all Band-$m$ primes across all exponents $e \ge 1$, produces squarefree kernels $d_m = \operatorname{sf}(A_m) > 1$ splitting every Band-$m$ prime at every exponent with $\log|D_m| \le (\frac{2}{m(m+1)} + o(1)) n < (\log m) n$ simultaneously for all $2 \le m \le M$.
- **Reproducible evidence**: `python3 Yamamura/Research/check_band2_obstructions_and_inflation.py` verifies the simultaneous multi-band countermodel explicitly for $m = 2, \dots, 6$ at $n = 101^2 = 10201$ (margins $2.06\times$ to $34.78\times$ below $n\log m$).

## Barrier 2: Extremal Weil Test-Function Barrier on Band 2 (Even for the Prime-Square Factor $R_q(q^2)$)
- **Claim ruled out**: Optimizing the compactly supported smooth test function $f \ge 0$ in the GRH Weil explicit formula on Band $m$ can close the $5.346\times$ constant gap for the prime-square lower cyclotomic factor $R_q(q^2)$ ($\log Q \approx (\log 2) q$) identified in PR #283.
- **Exact reason**: By Fourier inversion and Cauchy–Schwarz, the ratio of the pole main term to the $L^1$ spectral zero-sum $\frac{1}{2\pi}\int |\hat{f}(\gamma)|\,d\gamma$ is bounded above by $c_{\mathrm{opt}}^{\mathrm{PD}}(m)\sqrt{n} = \frac{2\sinh(\frac{1}{4}\log(1+1/m))}{(m(m+1))^{1/4}}\sqrt{n}$ for positive-definite $f = g * \tilde{g}$ ($0.1297566\sqrt{n}$ at $m = 2$, showing PR #283's $0.1296455\sqrt{n}$ is within $0.09\%$ of optimal), and by $2 c_{\mathrm{opt}}^{\mathrm{PD}}(m)\sqrt{n}$ ($0.259513\sqrt{n}$ at $m = 2$) for arbitrary nonnegative $f \in L^1$ with $\hat{f} \in L^1$. Both are strictly below $(\log 2)\sqrt{n} = 0.693147\sqrt{n}$.

## Barrier 3: Irreducible $\Omega(\sqrt{H})$ Floor of the PR #228 / #278 / #289 Large Sieve
- **Claim ruled out**: Refining the common-cofactor large sieve over $s \in J$ ($|J| = H$) or passing to centered higher moments can prove the Band-2 exception set $\mathcal{E}_{\mathrm{B2}}$ is empty ($E = 0$).
- **Exact reason**: For $a_s = \mathbf{1}_{\mathcal{E}\cap J}(s)$, the arithmetic large sieve yields $M E^2 \ll (H + W^2) E$, hence $E \ll (H + W^2)/M \ge H/W + W \ge 2\sqrt{H}$ since $M \le \pi(W) < W$. At $H = 1$ (pointwise), this never falls below $1$.

## Barrier 4: Zero-Witness Band-2 Primes ($p = 5, 17, 1613$) and Finite $e=1$ Counterexamples
- **Exact evidence**: $p \in \{5, 17\}$ satisfy $\operatorname{ord}_p(2) \mid 8$, forcing $3(2^{s^2}+1) \equiv 9 = 3^2 \pmod p$ for every odd square $n = s^2$; $p = 1613$ ($\operatorname{ord}_{1613}(2) = 52$) is a sporadic zero-witness prime; and $s \in \{3, 5\}$ ($n \in \{9, 25\}$) are exact finite counterexamples to universal $e = 1$ Band-2 witness existence. Verified by `Yamamura/Research/check_band2_obstructions_and_inflation.py`.
