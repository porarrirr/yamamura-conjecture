# Multi-Band GRH Spectral Obstructions, Band-2 Prime-Power Inflation, and Six-Band Cyclotomic Collision Immunity for Odd Squares

- **Issue & Node**: Refs #1 (`target`, exploration).
- **Related PRs**: #151, #178, #182, #202, #209, #213, #220, #222, #223, #228, #250, #252, #258, #265, #269, #273, #274, #276, #278, #283, #288, #289, #290, #291.
- **Role**: Mathematical research (with companion obstruction record `research/failures/multi-band-grh-and-large-sieve-pointwise-barriers.md`, standalone Lean 4.36 proof candidate `Yamamura/Research/BandTwoInflationAndObstructions.lean`, and deterministic Python verification script `Yamamura/Research/check_band2_obstructions_and_inflation.py`).
- **Verification status**: Python verification script passes deterministically; `python3 -m unittest discover -s tests` passes; Lean 4.36 verification was **not run** locally (Lean/Lake/Elan are not installed in this environment). No changes to `Yamamura/Target.lean`, `Yamamura/Result.lean`, `research/proof_graph.json`, or `STATUS.md`.

---

## 0. Executive Summary and Exact Mathematical Delta

For odd square degrees $n = s^2$ ($s > 6001$ odd, beyond PR #250's certified finite range) in the third dyadic quarter ($\frac{3}{2} 2^k \le s^2 < \frac{7}{4} 2^k$), complex conjugation and the $2$-adic decomposition group are even, and Band-1 witnesses vanish identically. Proving $\operatorname{disc}(F_{s^2}) \notin (\mathbb{Q}^\times)^2$ universally is the sole remaining core of Yamamura's conjecture.

This note establishes four rigorous results that (i) audit the exact formal scope of PR #258's Lean 4.36 GRH proof, (ii) prove sharp, universal pointwise barriers for multi-band conductor-only GRH and for large-sieve methods, and (iii) prove new unconditional structural theorems on the Band-2 exception set and on prime-square cyclotomic collision immunity:

1. **Exact Formal Alignment of PR #258 (`vendor/grh`)**: PR #258 proves `riemannZeta_eq_zero_re` (`RiemannZetaZerosOnLine`) and `LFunction_eq_zero_re` (`DirichletLZerosOnLine` for all moduli $N \ge 1$ and all Dirichlet characters $\chi$). Because $\zeta_K(s) = \prod_{\chi} L(s, \chi)$ for every abelian number field $K/\mathbb{Q}$ (in particular every quadratic and multiquadratic field), PR #258 **exactly matches** the GRH hypotheses of PR #178, #182, #252, #273, #274, #276, and #283, as well as any multi-band quadratic character criterion. It does **not** directly cover non-abelian Artin $L$-functions.
2. **Theorem 1 (Universal Multi-Band Simultaneous Countermodel, Extremal Weil Constant, and Large-Sieve $\Omega(\sqrt{H})$ Floor)**:
   - For every band $m \ge 2$, the cleared Band-$m$ resultant $R_m(n) = m^{n-1}\operatorname{Res}(H_m, G_n)$ has Mahler-measure growth $\lim_{n\to\infty} \frac{1}{n}\log|R_m(n)| = \log m$.
   - Extending PR #265/#276 from Band 2 alone to **all bands $2 \le m \le M$ simultaneously** across **all exponents $e \ge 1$**, we construct explicit squarefree kernels $d_2, \dots, d_M$ with $\log|D_m| \le (\frac{2}{m(m+1)} + o(1)) n < (\log m) n$ that split every Band-$m$ prime across every exponent $e \ge 1$.
   - Over all positive-definite test functions $f = g * \tilde{g}$ supported on the logarithmic Band-$m$ window $[-h_m, h_m]$ ($h_m = \frac{1}{2}\log(1+1/m)$), the exact supremum of the Weil explicit-formula conductor threshold is
     $$c_{\mathrm{opt}}^{\mathrm{PD}}(m) = \frac{2\sinh(h_m/2)}{(m(m+1))^{1/4}},$$
     attained by the exponentially tilted tent $g^*(u) = e^{u/2}\mathbf{1}_{[-h_m/2, h_m/2]}(u)$ ($c_{\mathrm{opt}}^{\mathrm{PD}}(2) = 0.1297566\dots$, showing PR #283's triangle weight $0.1296455\dots$ is within $0.09\%$ of the absolute PD optimum). For **arbitrary** nonnegative $L^1$ test functions with $\hat{f} \in L^1$, the hard upper bound is $2 c_{\mathrm{opt}}^{\mathrm{PD}}(m)$ ($0.259513\dots$ for $m=2$), strictly below $\log 2 = 0.693147\dots$. Thus **no** test function in the GRH triangle-inequality framework can close even the $5.346\times$ (resp. $2.67\times$) gap for the prime-square lower factor $R_q(q^2)$, let alone the $\Theta(\sqrt{n})$ gap for $C_n = (2^n+1)/3$.
   - We isolate the exact $L^2$/Cauchy–Schwarz $\Omega(\sqrt{H})$ floor of the PR #228/#278/#289 large sieve, showing that no refinement over $s$ can force $E = 0$ pointwise.
3. **Theorem 2 (Band-2 Prime-Power Inflation, Universal Non-Wieferich Parity, and Zero-Witness Prime Classification)**:
   - **Band-2 Prime-Power Inflation (Unconditional)**: Using $2^{p^{2k}} \equiv 2 \pmod p$ and the PR #151/#228 Band-2 bridge (valid even when $p \mid n$), any Band-2 witness $p \ge 5$ for $s_0^2$ (at exponent $e$) remains a Band-2 witness for $(s_0 p^k)^2$ (at exponent $e + 2k$) for every $k \ge 0$. Connected to PR #250's 2,998 certified odd squares $7 \le s_0 \le 6001$, this unconditionally excludes **2,998 explicit infinite prime-power towers** from the Band-2 exception set $\mathcal{E}_{\mathrm{B2}}$ (infinitely many in the third dyadic quarter).
   - **Universal Non-Wieferich Odd-Valuation Parity**: For every odd square $n = s^2$ and **every** prime $\ell > 3$ dividing $C_n = (2^n+1)/3$ (including ramified primes $\ell \mid s$), $v_\ell(C_n) \equiv v_\ell(2^{\ell-1}-1) \pmod 2$. Thus even positive valuation at $\ell > 3$ occurs if and only if $\ell$ is a base-2 Wieferich prime with even $v_\ell(2^{\ell-1}-1)$.
   - **Zero-Witness Band-2 Primes**: For $p \in \{5, 17\}$, $\operatorname{ord}_p(2) \mid 8$ forces $3(2^{s^2}+1) \equiv 9 \pmod p$, so $p$ can never be a Band-2 witness for any odd square. Exhaustive search through $p \le 2000$ reveals exactly one additional sporadic zero-witness prime: $p = 1613$ ($\operatorname{ord}_{1613}(2) = 52$).
4. **Theorem 3 (Unconditional Six-Band Cyclotomic Collision Immunity for Prime Squares $n = q^2$)**:
   - Extending PR #283's Band-2 collision immunity to **all six leading bands $m \in \{1, 2, 3, 4, 5, 6\}$**, we prove unconditionally that for every prime $q \ge 5$ and every unramified prime $p \le q^2$ ($p \neq q$) with $m p^e \le q^2 < (m+1) p^e$ ($1 \le m \le 6$, $p > m$),
     $$\operatorname{ord}_q(p) + \operatorname{ord}_{q^2}(p) \ge 6 > \deg(H_m) = m - 1,$$
     so $p$ can **never** divide both the Band-$m$ reduction of $R_q(q^2)$ and that of $R_{q^2}(q^2)$. For $m \ge 7$, any unramified Band-$m$ collision forces the super-Wieferich congruence $p^k \equiv 1 \pmod{q^2}$ with $k = \operatorname{ord}_{q^2}(p) = \operatorname{ord}_q(p) \le \lfloor(m-1)/2\rfloor$.

We do **not** claim a complete pointwise proof of Yamamura's conjecture. Section 5 charts the resulting new arithmetic route beyond conductor-only GRH.

---

## 1. Exact Audit of PR #258 (`vendor/grh`) Against GRH Hypotheses

Inspecting `vendor/grh/src/Statements.lean` and `vendor/grh/src/Main.lean` in PR #258 shows that the vendored Lean 4.36 project exports:
- `riemannZeta_eq_zero_re : RiemannZetaZerosOnLine` (every nontrivial zero of $\zeta(s)$ has $\operatorname{Re}(s) = 1/2$),
- `LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf`,
- `LFunction_eq_zero_re : DirichletLZerosOnLine` (for every $N \ge 1$ and every Dirichlet character $\chi \pmod N$, every zero of $L(s, \chi)$ in $0 < \operatorname{Re}(s) < 1$ has $\operatorname{Re}(s) = 1/2$),
- `LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine`.

**Exact Compatibility Check**:
- For any fundamental quadratic discriminant $D$, the Dedekind zeta function of $K = \mathbb{Q}(\sqrt{D})$ factors identically as $\zeta_K(s) = \zeta(s) L(s, \chi_D)$ where $\chi_D$ is the primitive real Dirichlet character of conductor $|D|$. Thus `RiemannZetaZerosOnLine ∧ DirichletLZerosOnLine` is **strictly equivalent** to RH for $\zeta$ plus GRH for $\zeta_K$, matching PR #178, #182, #252, #273, #274, #276, and #283 without any gap.
- More generally, for any finite multiquadratic extension $K = \mathbb{Q}(\sqrt{d_1}, \dots, \sqrt{d_r})$ (such as the compositum of Band-$m$ quadratic fields), $\zeta_K(s) = \prod_{\chi} L(s, \chi)$ over the $2^r$ quadratic Dirichlet characters of $\operatorname{Gal}(K/\mathbb{Q})$, so GRH for $\zeta_K$ is **also** completely covered by PR #258's `LFunction_eq_zero_re`.
- Conversely, GRH for non-abelian Artin $L$-functions (such as the splitting field of $F_n$ or non-abelian Kummer fields $\mathbb{Q}(\zeta_d, \alpha^{1/2})$) is **not** provided by PR #258.

---

## 2. Theorem 1: Multi-Band GRH Spectral Obstruction and Large-Sieve Floor

### 2.1 Exact Mahler-Measure Growth of Band-$m$ Resultants

For any integer $m \ge 2$, let $H_m(X) = \sum_{j=1}^m X^{j-1}/j$. For an odd square $n = s^2$ and a prime $p > m$ with $m p^e \le n < (m+1) p^e$, PR #202 gives
$$\operatorname{Res}(G_n, p^e F_n) \equiv \operatorname{Res}(G_n, H_m) \pmod{p}.$$
Clear the leading denominator by defining $R_m(n) := m^{n-1}\operatorname{Res}(H_m, G_n) = \operatorname{Res}(G_n, m H_m) \in \mathbb{Z}$ (up to a fixed denominator dividing $\operatorname{lcm}(1,\dots,m-1)^{n-1}$, which is a square since $n-1$ is even).

**Lemma 2.1.** *For every $m \ge 2$, every root $\alpha \in \mathbb{C}$ of $H_m(X)$ satisfies $|\alpha| > 1$, and*
$$\lim_{n\to\infty} \frac{1}{n} \log |R_m(n)| = \log m.$$

*Proof.* The coefficients $a_j = 1/(j+1)$ of $H_m(X) = \sum_{j=0}^{m-1} a_j X^j$ satisfy $a_0 > a_1 > \dots > a_{m-1} > 0$. By the Eneström–Kakeya theorem, every root $\alpha$ of $H_m$ satisfies $|\alpha| > 1$ (strict inequality since $a_j$ is strictly decreasing: if $|\alpha| \le 1$, then $(1 - \alpha) H_m(\alpha) = 1 - \sum_{j=1}^{m-1} (a_{j-1}-a_j)\alpha^j - a_{m-1}\alpha^m$ has $|1 - (1-\alpha)H_m(\alpha)| \le \sum_{j=1}^{m-1}(a_{j-1}-a_j) + a_{m-1} = a_0 = 1$, with equality forcing $\alpha = 1$, where $H_m(1) > 0$). Since $m H_m(X)$ is monic with constant term $m$, Vieta's formula gives $\prod_{H_m(\alpha)=0} |\alpha| = m$. Because $G_n(X) = (X^n-1)/(X-1)$ is monic of even degree $n-1$,
$$|R_m(n)| = \prod_{H_m(\alpha)=0} \left|\frac{\alpha^n - 1}{\alpha - 1}\right| = \frac{m^n}{\prod_{H_m(\alpha)=0} |\alpha - 1|} (1 + O_m(\rho_m^{-n})),$$
where $\rho_m = \min_{H_m(\alpha)=0} |\alpha| > 1$. Taking logarithms and dividing by $n$ yields $\log m$. $\square$

### 2.2 Simultaneous Multi-Band All-Exponent Countermodel

**Theorem 1(a).** *Fix any integer $M \ge 2$. For every sufficiently large odd square $n$, there exist squarefree integers $d_2, \dots, d_M > 1$ with fundamental discriminants $D_m = \operatorname{disc}(\mathbb{Q}(\sqrt{d_m}))$ such that:*
1. *$d_2 \equiv 3 \pmod 8$, $\gcd(d_2, 6) = 1$, and every prime factor of $d_2$ is $\equiv 1 \text{ or } 3 \pmod 8$;*
2. *for every $2 \le m \le M$, $\left(\frac{D_m}{p}\right) = +1$ simultaneously for **every** prime $p \ge m+1$ and **every** exponent $e \ge 1$ with $m p^e \le n < (m+1) p^e$;*
3. *for every $2 \le m \le M$,*
   $$\log |D_m| \le \left(\frac{2}{m(m+1)} + o(1)\right) n < (\log m)\, n.$$

*Proof.* For each $2 \le m \le M$, let $S_m(n) = \{p \ge m+1 : \exists e \ge 1,\; m p^e \le n < (m+1) p^e\}$ and $P_m = \prod_{p \in S_m(n)} p$. Put $A_2 = 1 + 2(3 P_2)^2$ (as in PR #265) and $A_m = 1 + 4 P_m^2$ for $3 \le m \le M$, and let $d_m = \operatorname{sf}(A_m)$. For $m = 2$, $A_2 \equiv 19 \pmod{24}$, so $d_2 \equiv 19 \pmod{24}$ is nonsquare with all prime divisors $\equiv 1, 3 \pmod 8$. For $m \ge 3$, $A_m = 1 + (2 P_m)^2$ cannot be a square (no two positive squares differ by $1$), so $d_m > 1$. For every $p \in S_m(n)$, $A_m \equiv 1 \pmod p$, so $p \nmid d_m$ and $(d_m/p) = (D_m/p) = +1$. Finally,
$$\sum_{p \in S_m(n)} \log p = \theta\left(\frac{n}{m}\right) - \theta\left(\frac{n}{m+1}\right) + O(\sqrt{n}) = \frac{n}{m(m+1)} + o(n),$$
so $\log |D_m| \le \log(4 A_m) \le \left(\frac{2}{m(m+1)} + o(1)\right) n$. Since $\frac{2}{m(m+1)} \le \frac{1}{3} < \log 2 \le \log m$ for every $m \ge 2$, the countermodel lies strictly inside the Mahler-measure envelope $(\log m) n$ in every band simultaneously. $\square$

### 2.3 Exact Extremal Optimality of the Weil Explicit Formula on Band $m$

For Band $m$ ($e = 1$), set $x_m = n/\sqrt{m(m+1)}$ and $h_m = \frac{1}{2}\log(1 + 1/m)$, so $p \in (n/(m+1), n/m)$ corresponds to $v = \log(p/x_m) \in (-h_m, h_m)$. In the smoothed Weil explicit formula for $\zeta(s)$ and $L(s, \chi_D)$ with a nonnegative weight $f$ supported on $[-h_m, h_m]$ and $\hat{f}(\gamma) = \int_{-\infty}^\infty f(v) e^{-i\gamma v}\,dv \in L^1(\mathbb{R})$, the pole of $\zeta(s)$ contributes main term
$$M(f) = x_m^{1/2} \int_{-h_m}^{h_m} f(v) e^{v/2}\,dv,$$
while the zero sum over nontrivial zeros $\rho = \frac{1}{2} + i\gamma$ of $L(s, \chi_D)$ under GRH has triangle-inequality upper bound governed by the $L^1$ spectral mass
$$Z(f) = \frac{\log |D|}{2\pi} \int_{-\infty}^{\infty} |\hat{f}(\gamma)|\,d\gamma + O(\|f\|_\infty + \|\hat{f}\|_1).$$

**Theorem 1(b).** *For every band $m \ge 2$:*
1. *Over all positive-definite test functions $f = g * \tilde{g}$ supported on $[-h_m, h_m]$ (so $\hat{f} = |\hat{g}|^2 \ge 0$ and $\operatorname{supp}(g) \subseteq [-h_m/2, h_m/2]$),*
   $$\sup_{f = g * \tilde{g}} \frac{M(f)}{\frac{1}{2\pi}\int |\hat{f}|} = c_{\mathrm{opt}}^{\mathrm{PD}}(m)\,\sqrt{n}, \qquad c_{\mathrm{opt}}^{\mathrm{PD}}(m) := \frac{2\sinh(h_m/2)}{(m(m+1))^{1/4}},$$
   *attained uniquely (up to scaling) by $g^*(u) = e^{u/2}\mathbf{1}_{[-h_m/2, h_m/2]}(u)$.*
2. *Over **all** nonnegative $f \in L^1([-h_m, h_m])$ with $\hat{f} \in L^1(\mathbb{R})$,*
   $$\frac{M(f)}{\frac{1}{2\pi}\int |\hat{f}|} \le 2 c_{\mathrm{opt}}^{\mathrm{PD}}(m)\,\sqrt{n}.$$

*Proof.*
(1) When $f = g * \tilde{g}$ with $\operatorname{supp}(g) \subseteq [-h_m/2, h_m/2]$, Fourier inversion gives $\frac{1}{2\pi}\int |\hat{f}(\gamma)|\,d\gamma = f(0) = \int_{-h_m/2}^{h_m/2} |g(u)|^2\,du$, while
$$\int_{-h_m}^{h_m} f(v) e^{v/2}\,dv = \left|\int_{-h_m/2}^{h_m/2} g(u) e^{u/2}\,du\right|^2 \le \left(\int_{-h_m/2}^{h_m/2} e^u\,du\right)\left(\int_{-h_m/2}^{h_m/2} |g(u)|^2\,du\right) = 2\sinh(h_m/2)\, f(0)$$
by Cauchy–Schwarz, with equality iff $g(u) \propto e^{u/2}$ on $[-h_m/2, h_m/2]$. Multiplying by $x_m^{1/2} = (m(m+1))^{-1/4}\sqrt{n}$ yields $c_{\mathrm{opt}}^{\mathrm{PD}}(m)\sqrt{n}$.

(2) For arbitrary nonnegative $f$ supported on $[-h_m, h_m]$ with $\hat{f} \in L^1$, Fourier inversion gives $\|f\|_\infty \le \frac{1}{2\pi}\int |\hat{f}(\gamma)|\,d\gamma$, so
$$\int_{-h_m}^{h_m} f(v) e^{v/2}\,dv \le \|f\|_\infty \int_{-h_m}^{h_m} e^{v/2}\,dv = 4\sinh(h_m/2)\,\|f\|_\infty \le 4\sinh(h_m/2)\cdot \frac{1}{2\pi}\int |\hat{f}(\gamma)|\,d\gamma.$$
Multiplying by $x_m^{1/2}$ gives $2 c_{\mathrm{opt}}^{\mathrm{PD}}(m)\sqrt{n}$. $\square$

**Consequences**:
- For $m = 2$: $c_{\mathrm{opt}}^{\mathrm{PD}}(2) = 0.1297566\dots$ (PR #283's triangle weight achieves $0.1296455\dots$, i.e. $99.91\%$ of the PD optimum) and $2 c_{\mathrm{opt}}^{\mathrm{PD}}(2) = 0.259513\dots < \log 2 = 0.693147\dots$. Thus **even for the low-conductor prime-square factor $R_q(q^2)$** ($\log Q \approx (\log 2) q$), no test function in the GRH triangle-inequality framework can close the constant gap.
- For the full Band-2 seed $C_n = (2^n+1)/3$ ($\log D_2 \asymp n$), the primes in $(n/3, n/2)$ satisfy $p \asymp \log D_2$, whereas under GRH the extremal least quadratic non-residue satisfies $n(D) = \Omega(\log D \cdot \log\log D) \gg n$ (Montgomery 1971; unconditionally $\Omega(\log D \cdot \log\log\log D)$ by Graham–Ringrose 1990). Thus no generic $L$-function theorem can prove a pointwise witness in Band $m$ for $\log D_m \asymp n$.

### 2.4 Exact $\Omega(\sqrt{H})$ Floor of the PR #228 / #278 / #289 Large Sieve

In the common-cofactor large sieve over an interval $J$ of $H$ consecutive odd roots $s$ with $M$ primes in a bin of moduli $Q \le W$, the arithmetic large sieve gives
$$\sum_{p \in \mathcal{P}} Q_p \left|\sum_{s \in J} a_s\, e\left(\frac{b_p s}{Q_p}\right)\right|^2 \le (H + W^2) \sum_{s \in J} |a_s|^2.$$
For $a_s = \mathbf{1}_{\mathcal{E} \cap J}(s)$ with $E = |\mathcal{E} \cap J|$, the local non-witness bias forces the LHS to be $\gg M E^2$ while the RHS is $(H + W^2) E$, giving $E \ll (H + W^2)/M \ge (H + W^2)/W = H/W + W \ge 2\sqrt{H}$ (since $M \le \pi(W) < W$). Passing to $2k$-th moments (PR #278) yields $E^k \ll (H^k + W^2)/M^k$, i.e. $E \ll H/M + W^{2/k}/M$, which for $H = 1$ can never fall below $1$ whenever $M < W^{2/k}$ (and in any case $Q \le W$ is fixed by the prime pool, not by $H$). Hence no refinement of the $L^2$/moment large sieve over $s$ can prove $E = 0$ pointwise.

---

## 3. Theorem 2: Exact Structural Constraints on $\mathcal{E}_{\mathrm{B2}}$ and Band-2 Prime-Power Inflation

Let $\mathcal{E}_{\mathrm{B2}}$ denote the set of odd $s \ge 1$ such that $n = s^2$ has no nonsingular Band-2 witness $p \ge 5$ at any exponent $e \ge 1$.

### 3.1 Unconditional Band-2 Prime-Power Inflation Theorem

**Theorem 2(a).** *Let $p \ge 5$ be prime, $s_0 \ge 1$ odd, and $e \ge 1$ an integer such that $2 p^e \le s_0^2 < 3 p^e$ and $\left(\frac{3(2^{s_0^2}+1)}{p}\right) = -1$. Then for every integer $k \ge 0$, setting $s_k = s_0 p^k$ and $n_k = s_k^2$:*
1. *$2 p^{e+2k} \le n_k < 3 p^{e+2k}$;*
2. *$\left(\frac{3(2^{n_k}+1)}{p}\right) = -1$;*
3. *$\operatorname{disc}(F_{n_k}) \notin (\mathbb{Q}_p^\times)^2$ (unconditionally, even though $p \mid n_k$ for $k \ge 1$).*

*Proof.* Multiplying $2 p^e \le s_0^2 < 3 p^e$ by $p^{2k}$ gives (1). By Fermat's Little Theorem, $2^p \equiv 2 \pmod p$, and by induction on $k$, $2^{p^{2k}} \equiv 2 \pmod p$. Hence
$$2^{n_k} = \left(2^{p^{2k}}\right)^{s_0^2} \equiv 2^{s_0^2} \pmod p,$$
so $3(2^{n_k}+1) \equiv 3(2^{s_0^2}+1) \pmod p$, proving (2). By the PR #151/#228 Band-2 bridge (which uses monic resultant multiplicativity and does not require $p \nmid n_k$), $p^{e+2k} F_{n_k}(X) \equiv (X + X^2/2)^{p^{e+2k}} \pmod p$, so $\operatorname{Res}(G_{n_k}, p^{e+2k} F_{n_k}) \equiv 2^{-(n_k-1)}(2^{n_k}+1)/3 \pmod p$, and the prefactor $n_k (p^{e+2k})^{-(n_k-1)}$ in $\operatorname{disc}(F_{n_k})$ is a rational square because $n_k = s_k^2 \equiv 1 \pmod 8$. Thus (2) implies (3). $\square$

**Connection to PR #250**: PR #250 formally certifies a Band-2 witness $p_0(s_0) \in (s_0^2/3, s_0^2/2)$ for every odd $7 \le s_0 \le 6001$. Theorem 2(a) immediately excludes all **2,998 explicit infinite towers** $\{s_0 p_0(s_0)^k : k \ge 0\}$ from $\mathcal{E}_{\mathrm{B2}}$ (and hence from $\mathcal{E}$), including infinitely many degrees in the third dyadic quarter (since $\log_2 p_0^2$ is irrational for every odd prime $p_0$, Weyl equidistribution places a positive density of $k$ in the third dyadic quarter).

### 3.2 Universal Non-Wieferich Odd-Valuation Parity of $C_n$

**Theorem 2(b).** *For every odd square $n = s^2 > 1$ and **every** prime $\ell > 3$ dividing $C_n = (2^n+1)/3$ (including ramified primes $\ell \mid s$),*
$$v_\ell(C_n) \equiv v_\ell(2^{\ell-1} - 1) \pmod 2.$$
*In particular, $v_\ell(C_n)$ is positive and even if and only if $\ell$ is a base-2 Wieferich prime with $v_\ell(2^{\ell-1}-1)$ even.*

*Proof.* Write $\operatorname{ord}_\ell(2) = 2r$. Since $\ell \mid (2^n+1)$ and $n$ is odd, $r$ is odd and $r \mid n$. Because $2r \mid (\ell-1)$, we have $\gcd(r, \ell) = 1$, so $v_\ell(n/r) = v_\ell(n) = 2 v_\ell(s)$ is even. By odd-prime Lifting the Exponent (LTE) applied to $2^n+1 = (2^r)^{n/r} + 1$ and to $2^{\ell-1}-1 = (2^{2r})^{(\ell-1)/(2r)} - 1$ (with $\ell \nmid (\ell-1)/(2r)$ and $\ell \nmid (2^r-1)$),
$$v_\ell(C_n) = v_\ell(2^r+1) + v_\ell(n/r) = v_\ell(2^{\ell-1}-1) + 2 v_\ell(s) \equiv v_\ell(2^{\ell-1}-1) \pmod 2. \quad \square$$

### 3.3 Exact Classification of Zero-Witness Band-2 Primes and $e=1$ Counterexamples

**Proposition 2.2.**
1. *For $p \in \{5, 17\}$, $\operatorname{ord}_p(2) \mid 8$. Since every odd square satisfies $s^2 \equiv 1 \pmod 8$, we have $3(2^{s^2}+1) \equiv 9 = 3^2 \pmod p$, so $p \in \{5, 17\}$ can **never** be a Band-2 witness for any odd square $n = s^2$.*
2. *Exhaustive verification over all primes $5 \le p \le 2000$ reveals exactly one additional sporadic zero-witness prime: $p = 1613$, which has $\operatorname{ord}_{1613}(2) = 52$ and odd-square residues $\{1, 9, 13, 17, 25, 29, 49\} \pmod{52}$, all of which yield $\left(\frac{3(2^r+1)}{1613}\right) \in \{0, +1\}$.*
3. *For $e = 1$, the only odd squares $s \le 500$ lacking a Band-2 witness in $(s^2/3, s^2/2)$ are $s = 3$ ($n = 9$) and $s = 5$ ($n = 25$).*

---

## 4. Theorem 3: Unconditional Six-Band Cyclotomic Collision Immunity for Prime Squares $n = q^2$

For a prime square $n = q^2$ ($q \ge 5$ prime), the discriminant factors into just two cyclotomic norms:
$$\operatorname{disc}(F_{q^2}) = q^2 \, R_q(q^2) \, R_{q^2}(q^2), \qquad R_d(q^2) = \operatorname{Res}(F_{q^2}, \Phi_d).$$
PR #283 proved that no unramified Band-1 or Band-2 prime $p \le q^2$ can mediate a collision between $R_q(q^2)$ and $R_{q^2}(q^2)$. We extend this unconditionally to **all six leading bands $m = 1, 2, 3, 4, 5, 6$**.

**Theorem 3.** *Let $q \ge 5$ be a prime, and let $p \le q^2$ be any prime with $p \neq q$. Write $m = \lfloor q^2 / p^e \rfloor$ where $p^e \le q^2 < p^{e+1}$ ($1 \le m < p$).*
1. *We always have $\operatorname{ord}_q(p) + \operatorname{ord}_{q^2}(p) \ge 6$.*
2. *Consequently, whenever $1 \le m \le 6$ (which covers every unramified prime $p \in (q^2/7, q^2]$ and every prime power $p^e \in (q^2/7, q^2]$ with $p > m$), the Band-$m$ reduction $H_m(X) \in \mathbb{F}_p[X]$ cannot simultaneously share a root with $\Phi_q(X)$ and with $\Phi_{q^2}(X)$ over $\overline{\mathbb{F}}_p$. In particular, no unramified prime in Bands $m = 1, \dots, 6$ can ever mediate a collision between $R_q(q^2)$ and $R_{q^2}(q^2)$.*
3. *For $m \ge 7$, any unramified Band-$m$ collision ($p > m$, $p \neq q$) forces the super-Wieferich congruence*
   $$k := \operatorname{ord}_{q^2}(p) = \operatorname{ord}_q(p) \le \left\lfloor \frac{m-1}{2} \right\rfloor, \qquad p^k \equiv 1 \pmod{q^2},$$
   *unless $m \ge q + 2$.*

*Proof.*
Let $k_1 = \operatorname{ord}_q(p)$ and $k_2 = \operatorname{ord}_{q^2}(p)$. By the structure of $(\mathbb{Z}/q^2\mathbb{Z})^\times$, either $k_2 = q k_1$ or $k_2 = k_1$.
- If $k_2 = q k_1$, then $k_1 + k_2 = (q + 1) k_1 \ge q + 1 \ge 6$ (since $q \ge 5$).
- If $k_2 = k_1$, suppose for contradiction that $k_1 + k_2 = 2 k_2 \le 5$. Then $k_2 \le 2$, so $q^2 \mid (p^2 - 1) = (p-1)(p+1)$. Since $q$ is odd, $\gcd(p-1, p+1) \mid 2$ is coprime to $q$, forcing $q^2 \mid (p-1)$ or $q^2 \mid (p+1)$. Thus $p \ge q^2 - 1$. Since $p \le q^2$, $p \neq q$, and $q^2 - 1 = (q-1)(q+1)$ is composite for $q \ge 5$, this is impossible.

This proves (1). For (2), if $H_m(X) \bmod p$ has a root $\alpha \in \overline{\mathbb{F}}_p$ of order $q$ and a root $\beta \in \overline{\mathbb{F}}_p$ of order $q^2$, then because $\gcd(p, q) = 1$, their minimal polynomials over $\mathbb{F}_p$ are distinct irreducible divisors of $H_m(X)$ of degrees $k_1$ and $k_2$, respectively. Hence $m - 1 = \deg H_m \ge k_1 + k_2 \ge 6$, contradicting $m \le 6$. The same degree bound gives (3): if $k_2 = q k_1$ then $m - 1 \ge q + 1$, while if $k_2 = k_1$ then $2 k_2 \le m - 1$. $\square$

---

## 5. New Arithmetic Route Beyond Conductor-Only GRH

Theorems 1–3 sharply delineate what is **impossible** and where a **viable new route** lies:

- **Closed routes (Theorem 1)**:
  1. Any pointwise Band-2 or multi-band ($m = 2, \dots, M$) proof relying only on PR #258's GRH + conductor bounds $\log D_m \le (\log m) n$ + mod-24 / prime-factor congruences.
  2. Any test-function optimization of the GRH Weil explicit formula on Band 2 to prove $R_q(q^2) \notin (\mathbb{Q}^\times)^2$ (hard upper bound $2 c_{\mathrm{opt}}^{\mathrm{PD}}(2) = 0.2595 < 0.6931 = \log 2$).
  3. Any pointwise elimination $E = 0$ via the PR #228/#278/#289 large sieve over $s$ ($\Omega(\sqrt{H})$ floor).

- **Viable new arithmetic route (combining PR #258, PR #283, and Theorems 2–3)**:
  Instead of searching for a non-residue at $p \le n/2 \asymp \log D_2$, work directly on the **cyclotomic norm factorization** $\operatorname{disc}(F_{s^2}) = s^2 \prod_{d \mid s^2,\, d > 1} R_d(s^2)$ via **odd $p$-adic valuation witnesses** (where $p$ is unconstrained by $p \le n/2$):
  1. **Composite $s$**: PR #283 already proves under PR #258's GRH that every low-conductor block $R_{\le m}(s^2)$ ($3 \le m \le 0.186 s - 3.5$) is non-square, and Theorem 3's degree-order obstruction restricts low-band collisions. The sole remaining obligation is ruling out global cancellation of all odd-valuation primes of $R_{\le m}(s^2)$ by high-conductor split primes $p > s^2$ ($p \equiv 1 \pmod{s^2}$) dividing $R_{>m}(s^2)$.
  2. **Prime squares $n = q^2$**: Theorem 3 unconditionally eliminates all unramified collisions in Bands $m = 1, \dots, 6$ (i.e. $p \in (q^2/7, q^2]$). Two concrete sub-obligations remain:
     - Prove $R_q(q^2) \notin (\mathbb{Q}^\times)^2$ via a **non-Band-2 mechanism** (such as Archimedean/2-adic square-root gap methods extending PR #141/#290 from $\Phi_{2q}(2)$ to the actual norm $R_q(q^2)$, or a $q$-adic valuation analysis of $F_{q^2}(\zeta_q)$), and
     - Bound $\gcd(\operatorname{num}(R_q(q^2)), \operatorname{num}(R_{q^2}(q^2)))$ at high primes $p > q^2$ ($p \equiv 1 \pmod{q^2}$) and Band $m \ge 7$ super-Wieferich primes ($p^k \equiv 1 \pmod{q^2}$).

---

## 6. Reproducible Verification

Run from the repository root:

```sh
python3 Yamamura/Research/check_band2_obstructions_and_inflation.py
python3 -m unittest discover -s tests
```

For Lean 4.36 verification (not run in this environment due to absence of `elan`/`lake`/`lean`):

```sh
lake exe cache get
lake build Yamamura.Research.BandTwoInflationAndObstructions
python3 scripts/verify.py
```

## Lean verification and proof graph integration

`Yamamura.Research.BandTwoInflationAndObstructions` compiled and kernel-replayed clean under Lean v4.36.0: `two_pow_prime_pow_even_zmod` (Fermat iteration `2^(p^(2k)) = 2` in `ZMod p`), `bandTwo_witness_inflation` (Band-2 witness persistence across prime-power towers), `odd_sq_mod_eight`, `bandTwo_never_witness_5/17` (zero-witness primes), and `prime_le_sq_not_dvd_sq_sub_one` (the `q² ∤ p²−1` input to six-band collision immunity). Registered as graph node `band-two-inflation-obstructions-input`. The full six-band order bound `ord_q(p) + ord_{q²}(p) ≥ 6`, universal non-Wieferich parity of `C_n`, Mahler-measure/Cauchy–Schwarz obstruction analysis, and large-sieve floor remain unformalized.
