# Analytic least-nonresidue barrier for degree-dependent Band-2 probes below $n/2$

Refs #1, #538, #542. Barrier analysis for `research/strategies/universal-degree-dependent-band-reduction.md`; does not refute the Yamamura conjecture.

## Claim tested

Can the universal Band-2 reduction on $\mathcal{P}_2(n) = \{p \text{ prime} : n/3 < p \le n/2\}$ (Theorem 2 of `universal-degree-dependent-band-reduction.md`) unconditionally prove $\exists p \in \mathcal{P}_2(n),\ \operatorname{disc}(F_n) \notin (\mathbb{Q}_p^\times)^2$ by treating $M_n = \frac{2^n+1}{3}$ via general quadratic-nonresidue bounds?

## Exact obstruction

1. **Modulus size vs. prime range.** For odd $n = s^2 \ge 25$, $M_n = \frac{2^n+1}{3}$ satisfies $M_n \equiv 3 \pmod 8$ (unconditionally nonsquare) and $\log_2 M_n = n - \log_2 3 \asymp n$. Meanwhile every prime $p \in \mathcal{P}_2(n)$ satisfies $p \le n/2 = O(\log M_n)$.
2. **Comparison with known nonresidue bounds.**
   - **Unconditional (Burgess):** The least quadratic nonresidue $n_2(M)$ of a nonsquare integer $M$ is bounded by $O(M^{1/(4\sqrt{e}) + \varepsilon}) = 2^{\Theta(n)}$, exponentially larger than $n/2$.
   - **Under GRH (Ankeny / Bach):** Even assuming the Generalized Riemann Hypothesis, the best bound is $n_2(M) = O((\log M)^2) = O(n^2)$, which is still asymptotically larger than $n/2$.
   - **Conditional $\Omega$-barrier (Montgomery / Graham–Ringrose):** There exist arbitrarily large moduli $M$ whose least quadratic nonresidue exceeds $c \log M \log \log M \gg n \log n > n/2$.
3. **General Band-$m$ ($2 \le m \le s - 2$).** For $p \in (n/(m+1), n/m]$, $P_n$ reduces modulo $p$ to a square times $R^{(m)}_n = \operatorname{Res}\big(\frac{X^n-1}{X-1}, K_m(X)\big)$, which also grows exponentially in $n$ ($\log R^{(m)}_n \asymp n$), while $p \le n/m$ and $|\mathcal{P}_m(n)| \sim \frac{n}{m(m+1)\ln n}$.

## Scope and implication

This rules out any proof of the universal $Q_3$ theorem that treats $M_n = \frac{2^n+1}{3}$ (or $R^{(m)}_n$) as a generic nonsquare integer of size $e^{\Theta(n)}$ tested only at primes $p \le n/2$. Together with PR #538 (`angular-matrix-saturation.md`), this maps the two main barriers:
- **Algebraic barrier (#538):** finite angular congruence matrices with square total product are always realizable by abstract cyclotomic norms.
- **Analytic barrier (this note):** degree-dependent Band-$m$ reductions below $n/2$ test $e^{\Theta(n)}$-sized resultants modulo primes $p \le n/2$, below the $O((\log M)^2)$ GRH threshold.

A successful unconditional proof must therefore either (a) exploit arithmetic structure specific to $M_n = \frac{2^n+1}{3} = \prod_{1<d\mid n} \Phi_{2d}(2)$ (or $K_m$) that forces a nonresidue or odd-power divisor inside $(n/3, n/2]$, or (b) establish a global/above-degree contradiction not bounded by $p \le n/2$.
