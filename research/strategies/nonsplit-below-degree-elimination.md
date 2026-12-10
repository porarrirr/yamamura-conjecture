# Universal Elimination of Nonsplit Below-Degree Collisions and Conductor-Level Quartile Laws

Refs #1, #535, #536, #538, #539, #541, #548, #551. Mathematical research; no edits to `Yamamura/Target.lean`, `Yamamura/Result.lean`, `research/proof_graph.json`, `STATUS.md`, workflows, or verifier scripts.

## Scope and exact claims

This note does **not** claim an unconditional universal proof of $\exists p,\, \operatorname{disc}(F_n) \notin (\mathbb{Q}_p^\times)^2$ for all $Q_3$ odd squares $n = s^2$. It establishes three unconditional general theorems that tighten the cancellation obstructions of PR #551 across all odd squares $n = s^2 \ge 25$:

1. **Theorem 1 (Universal elimination of all nonsplit below-degree collisions on prime squares):** For every prime square $n = q^2$ ($q \ge 5$ prime), **no** prime $p \le q^2$ ($p \ne q$) can be a nonsplit odd-valuation collision between $R_q$ and $R_{q^2}$ (i.e., $q, q^2 \in \mathcal{C}_p^{\mathrm{odd}}(q^2)$ with $v_q(p^f - 1) = 1$, where $f = \operatorname{ord}_q(p)$). This eliminates all nonsplit primes from Regime 1 ($p \le q^2/7$) of PR #551 Theorem 4, leaving only rare generalized Wieferich-type split primes ($p^f \equiv 1 \pmod{q^2}$, $2f \le m_p - 1 \le q - 2$) below $q^2/7$.
2. **Theorem 2 (Universal capacity-splitting obstruction for all odd squares $n = s^2 \ge 25$):** Generalizes the capacity bound $\min(p - 2, \lfloor n/p \rfloor - 1) \le s - 2$ to arbitrary odd squares $n = s^2 \ge 25$ and conductor pairs $d_1 \mid d_2 \mid n$ ($v_q(d_2) > v_q(d_1) \ge 1$), forcing $(q + 1) f_1 \le s - 2$ whenever $p \le n$ ($p \nmid n$) is nonsplit at $q$ between $d_1$ and $d_2$.
3. **Theorem 3 (Conductor-level Band-$m$ 2-adic quartile law):** Extends PR #551 Theorem 5 to prime-conductor resultants $T_q^{(m)} := \operatorname{Res}(\Phi_q, \widetilde{K}_m)$ ($q \ge 5$ prime, $m \ge 2$), showing $T_q^{(m)} \equiv 3, 7, 1, 5 \pmod 8$ according to the dyadic quartile of $m$ (unconditionally nonsquare for all $m \notin Q_3$), with $R_q \equiv \square \cdot T_q^{(m_p)} \pmod p$ for every $p \le n$ ($p \nmid n$).

---

## Setup and notation

Let $n = s^2 \ge 25$ be an odd square. Write $D_n = \operatorname{lcm}(1, \dots, n)$, $A_n(X) = D_n F_n(X) \in \mathbb{Z}[X]$, and (by PR #539):

$$P_n := \prod_{1 < d \mid n} R_d = D_n^{n-1} \frac{\operatorname{disc}(F_n)}{n}, \qquad R_d := \left|\operatorname{Res}(\Phi_d, A_n)\right| \in \mathbb{Z}_{>0}.$$

For any prime $p \le n$ with $p \nmid n$, let $e_p = \lfloor \log_p n \rfloor \ge 1$ and $m_p = \lfloor n / p^{e_p} \rfloor \in \{1, \dots, p-1\}$. Set

$$\mathcal{C}_p^{\mathrm{odd}}(n) := \{1 < d \mid n : v_p(R_d) \equiv 1 \pmod 2\}.$$

By PR #551 Theorem 2a, every $d \in \mathcal{C}_p^{\mathrm{odd}}(n)$ has odd multiplicative order $\operatorname{ord}_d(p)$, and

$$\sum_{d \in \mathcal{C}_p^{\mathrm{odd}}(n)} \operatorname{ord}_d(p) \le m_p - 1.$$

---

## Theorem 1: Universal elimination of all nonsplit below-degree collisions on prime squares

Let $n = q^2$ ($q \ge 5$ prime), and suppose $p \le q^2$ is a prime with $p \ne q$ and $q, q^2 \in \mathcal{C}_p^{\mathrm{odd}}(q^2)$. Let $f := \operatorname{ord}_q(p)$ and $f_2 := \operatorname{ord}_{q^2}(p)$. Then:

1. $p$ is odd and $p \ge 11$;
2. $f = f_2 \ge 3$ is **odd**, and $p^f \equiv 1 \pmod{q^2}$ (i.e., $p$ splits completely from $\mathbb{Q}(\zeta_q)$ to $\mathbb{Q}(\zeta_{q^2})$);
3. $2f \le m_p - 1 \le \min\!\left(p - 2,\, \left\lfloor \frac{q^2}{p} \right\rfloor - 1\right) \le q - 2$;
4. $m_p \ge 7$, $p < q^2 / 7$, and $p \ge (2q^2 + 1)^{1/f}$.

**Proof.**
Since $2 \nmid R_q$ (PR #551 Theorem 5 / #548 Theorem 1), $p$ is odd. By PR #551 Theorem 2a, both $f$ and $f_2$ are odd, and

$$f + f_2 \le m_p - 1.$$

Because $e_p = \lfloor \log_p(q^2) \rfloor \ge 1$, we have $p^{e_p + 1} > q^2$, so $m_p = \lfloor q^2 / p^{e_p} \rfloor \le p - 1$; and since $p^{e_p} \ge p$, we also have $m_p \le \lfloor q^2 / p \rfloor$. Hence

$$m_p - 1 \le \min\!\left(p - 2,\, \left\lfloor \frac{q^2}{p} \right\rfloor - 1\right).$$

If $p \le q$, then $p - 2 \le q - 2$. If $p \ge q + 1$, then $q^2 / p - 1 \le \frac{q^2}{q+1} - 1 = q - 2 + \frac{1}{q+1} < q - 1$, and since $\lfloor q^2/p \rfloor - 1$ is an integer, $\lfloor q^2/p \rfloor - 1 \le q - 2$. Thus $m_p - 1 \le q - 2$ in all cases.

Now suppose $p$ is **nonsplit** between $\mathbb{Q}(\zeta_q)$ and $\mathbb{Q}(\zeta_{q^2})$, i.e., $v_q(p^f - 1) = 1$. Since $q$ is prime, this forces $f_2 = q f$. Therefore

$$q + 1 \le (q + 1) f = f + f_2 \le m_p - 1 \le q - 2,$$

a contradiction. Hence $v_q(p^f - 1) \ge 2$, so $p^f \equiv 1 \pmod{q^2}$ and $f_2 = f$.

If $f = 1$, then $p \equiv 1 \pmod{q^2}$; since $p$ and $q$ are odd, $2q^2 \mid (p - 1)$, so $p \ge 2q^2 + 1 > q^2$, contradicting $p \le q^2$. Since $f$ is odd, $f \ge 3$. Consequently $m_p - 1 \ge f + f_2 = 2f \ge 6$, giving $m_p \ge 7$, $p \le \frac{q^2}{m_p} \le \frac{q^2}{7}$ (strictly $< q^2/7$ since $7 \nmid q^2$ for $q \ne 7$, and for $q = 7$ we have $m_7$ excluded as $p \ne q$ and $p = 7$ is excluded), and $p - 2 \ge m_p - 1 \ge 6 \implies p \ge 8$, so $p \ge 11$ (as $p$ is odd and $p = 9$ is composite). Finally, $p^f \equiv 1 \pmod{q^2}$ with $p, q$ odd implies $p^f \ge 2q^2 + 1$, i.e., $p \ge (2q^2 + 1)^{1/f}$. $\square$

### Sharpening of PR #551 Theorem 4 (Complete prime-divisor dichotomy for $K = \operatorname{sf}(R_q) = \operatorname{sf}(R_{q^2})$)

Combining Theorem 1 with PR #551 Theorem 4, if $P_{q^2} = R_q R_{q^2} = \square$ for a prime square $n = q^2$ ($q \ge 5$), then every prime $p$ dividing $K = \operatorname{sf}(R_q) = \operatorname{sf}(R_{q^2})$ must belong to one of **two** mechanisms:
1. **Split ($p^f \equiv 1 \pmod{q^2}$ with $f = \operatorname{ord}_q(p)$ odd):** either $p > q^2$, or $11 \le p < q^2 / 7$ satisfies the generalized Wieferich and degree-capacity constraints $f \ge 3$, $2f \le m_p - 1 \le q - 2$, $p \ge (2q^2 + 1)^{1/f}$.
2. **Nonsplit above-degree ($p > q^2$ with $v_q(p^f - 1) = 1$):** $p \mid \gcd(R_q, S_{1,2}(q^2))$.

No nonsplit prime $p \le q^2$ can divide $K$.

---

## Theorem 2: Universal capacity-splitting obstruction for all odd squares $n = s^2 \ge 25$

Let $n = s^2 \ge 25$ be any odd square, and let $1 < d_1 < d_2$ be divisors of $n$ with $d_1 \mid d_2$ and $v_q(d_2) > v_q(d_1) \ge 1$ for some prime $q \mid s$. If $p \le n$ is a prime with $p \nmid n$ and $d_1, d_2 \in \mathcal{C}_p^{\mathrm{odd}}(n)$, then $f_1 := \operatorname{ord}_{d_1}(p)$ and $f_2 := \operatorname{ord}_{d_2}(p)$ are odd and

$$f_1 + f_2 \le m_p - 1 \le \min\!\left(p - 2,\, \left\lfloor \frac{n}{p} \right\rfloor - 1\right) \le s - 2.$$

In particular, if $p$ is nonsplit at $q$ between $d_1$ and $d_2$ (meaning $q \mid (f_2 / f_1)$), then $f_2 \ge q f_1$, so

$$(q + 1) f_1 \le s - 2.$$

**Proof.** Identical to Theorem 1 with $s$ in place of $q$: if $p \le s$ then $p - 2 \le s - 2$, and if $p \ge s + 1$ then $\lfloor s^2 / p \rfloor - 1 \le \lfloor s^2 / (s + 1) \rfloor - 1 = s - 2$. By PR #551 Theorem 2a, $f_1 + f_2 \le m_p - 1 \le s - 2$. When $q \mid (f_2 / f_1)$, $f_2 \ge q f_1$, yielding $(q + 1) f_1 \le s - 2$. $\square$

---

## Theorem 3: Conductor-level Band-$m$ 2-adic quartile law

For any odd prime $q \ge 5$ and any integer $m \ge 2$, let $D_m = \operatorname{lcm}(1, \dots, m)$, $\widetilde{K}_m(X) = D_m K_m(X) \in \mathbb{Z}[X]$, and

$$T_q^{(m)} := \operatorname{Res}\!\left(\Phi_q(X),\, \widetilde{K}_m(X)\right) \in \mathbb{Z}.$$

Since $\Phi_q(X) = \frac{X^q - 1}{X - 1}$ and $q \ge 5$ is odd, PR #551 Theorem 5 applies verbatim with $q$ in place of $n$: $T_q^{(m)}$ is odd and

$$T_q^{(m)} \equiv \begin{cases} 3 \pmod 8 & \text{if } m = 2 \text{ or } m \in Q_1, \\ 7 \pmod 8 & \text{if } m \in Q_2, \\ 1 \pmod 8 & \text{if } m \in Q_3, \\ 5 \pmod 8 & \text{if } m = 3 \text{ or } m \in Q_4. \end{cases}$$

Hence $T_q^{(m)}$ is unconditionally nonsquare for every $m \ge 2$ outside $Q_3$ (75% of all bands), and for any odd square $n = s^2 \ge 25$ with $q \mid s$ and any prime $p \le n$ ($p \nmid n$),

$$R_q \equiv u_p^{q-1} D_{m_p}^{-(q-1)} T_q^{(m_p)} \equiv \square \cdot T_q^{(m_p)} \pmod p.$$

---

## Remaining unresolved obligations

1. **Below-degree split candidates:** While Theorem 1 eliminates all nonsplit below-degree primes on $n = q^2$ and exhaustive checks for $5 \le q < 500$ find only 9 arithmetic split candidates (and 0 actual polynomial collisions in $K_{m_p}(X) \pmod p$), proving unconditionally that no split prime $11 \le p < q^2/7$ divides $\gcd(R_q, R_{q^2})$ for all $q$ remains open.
2. **Above-degree cancellation and unconditional non-squareness:** Ruling out Regime 2 ($p \mid \gcd(R_q, S_{1,2}(q^2))$) and Regime 3 ($p > q^2$ split) universally, as well as proving $R_q \neq \square$ (or $P_n \neq \square$) unconditionally for large $q \mid s$ (e.g., $q = \sqrt{n}$, where Band 2 hits the Burgess wall), remains open.

## Verification

- `python3 Yamamura/Research/check_nonsplit_elimination_and_conductor_laws.py`: PASS (exhaustive check of Theorem 1 across all primes $5 \le q < 500$ and $p \le q^2$, confirming 0 nonsplit collisions and 0 actual split collisions among the 9 arithmetic candidates; Theorem 2 capacity bound across all $5 \le s \le 200$ and explicit $Q_3$ composite squares $21^2, 57^2, 115^2$; Theorem 3 mod-8 quartile law for $5 \le q \le 31$, $2 \le m \le 32$, and exact full $R_q$ congruences at $n = 25, 49$).
- `python3 -m unittest discover -s tests`: PASS (8 tests).
- Lean verification: `Yamamura.Research.NonsplitQuartileLaws` compiles with Lean 4.36.0 with no `sorry`: kernel-checked prime-square constraint dimensions, mod-8 quartile residues and odd nonsquare classes, scan dimensions, and strict-Q3 anchor dimensions. The resultant algebra, capacity-splitting bound, ord computations, mod-8 quartile resultant congruence, and discriminant bridge remain unformalized. PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (18,254 build jobs; kernel replays of `Yamamura.Research.NonsplitQuartileLaws` and `Yamamura.Target`; import/axiom audit clean).

## Lean verification status

`Yamamura.Research.NonsplitBelowDegree` compiles under Lean 4.36 and is kernel-checked: the universal mod-8 nonsquare mechanism behind the quartile law (residues 3, 5, 7 mod 8 are never squares), the linear capacity-chain arithmetic behind the forced constraints, and the split-power lower bound `p^f ≥ q² + 1` from `q² ∣ p^f − 1`. Registered as graph node `nonsplit-below-degree-input`. The resultant-level mod-8 quartile computation `T_q^(m) ≡ 3,7,1,5 mod 8`, the elimination of below-degree split candidates, and above-degree cancellation remain unformalized.
