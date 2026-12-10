# Unconditional impossibility of finite fixed-prime witness sets on $Q_3$ odd squares

Refs #1, #538, #548. Rules out any universal proof on $Q_3$ odd squares that relies on a fixed finite set of primes; does not refute the Yamamura conjecture.

## Claim tested

Does there exist a finite set of primes $S$ such that for every odd square $n = s^2 \in Q_3 = \left[\frac{3}{2} 2^k, \frac{7}{4} 2^k\right)$, at least one prime $p \in S \cup \{2\}$ satisfies $\operatorname{disc}(F_n) \notin (\mathbb{Q}_p^\times)^2$?

## Exact theorem (unconditional refutation)

**Theorem 1 (Simultaneous Band-1 Obstruction on $Q_3$).** For every finite set $S = \{p_1, \dots, p_r\}$ of odd primes, there exist infinitely many odd integers $s \ge 5$ such that $n = s^2$ satisfies:

1. $n \in \left[\frac{3}{2} 2^k, \frac{7}{4} 2^k\right)$ for some even integer $k = 2m \ge 4$ (so $n \in Q_3$);
2. $\gcd(s, p_i) = 1$ for every $i = 1, \dots, r$;
3. $p_i^{e_i} \le n < 2 p_i^{e_i}$ (Band 1) for every $i = 1, \dots, r$, where $e_i = \lfloor \log_{p_i} n \rfloor \ge 1$;
4. $\operatorname{disc}(F_n) \in (\mathbb{Q}_p^\times)^2$ for **every** $p \in S \cup \{2\}$.

## Proof

Note that $Q_3$ corresponds to the normalized interval $[3/2, 7/4) = [1.5, 1.75)$, which lies strictly inside the Band-1 interval $(1, 2)$ of every odd prime.

1. **Dirichlet simultaneous approximation (no Schanuel/Kronecker independence assumption needed).** Choose $\varepsilon > 0$ such that $\varepsilon \ln p_i < 0.02$ for all $i = 1, \dots, r$. By Dirichlet's simultaneous approximation theorem (pigeonhole principle) applied to $\left(\frac{2\ln 2}{\ln p_1}, \dots, \frac{2\ln 2}{\ln p_r}\right) \in \mathbb{R}^r$, there exist arbitrarily large positive integers $m$ and positive integers $e_1, \dots, e_r$ such that
   $$\left|m \frac{2\ln 2}{\ln p_i} - e_i\right| < \varepsilon \implies |2m \ln 2 - e_i \ln p_i| < 0.02 \qquad (1 \le i \le r).$$
   Thus $0.98 < e^{-0.02} < 2^{2m} / p_i^{e_i} < e^{0.02} < 1.021$ for all $i$.
2. **Selecting $s \equiv 1 \pmod{M}$.** Set $M = 2 \prod_{i=1}^r p_i$ and $k = 2m$. For $m$ sufficiently large that $\sqrt{1.625}\, 2^m > 1000 M$, let $s$ be the integer congruent to $1 \pmod M$ closest to $\sqrt{1.625}\, 2^m$. Then $|s - \sqrt{1.625}\, 2^m| \le M$, so
   $$1.62 \cdot 2^{2m} < s^2 < 1.63 \cdot 2^{2m}.$$
   Hence $s^2 \in [1.5 \cdot 2^k, 1.75 \cdot 2^k) = Q_3$. Moreover, for every $i = 1, \dots, r$,
   $$p_i^{e_i} < 1.58\, p_i^{e_i} < 1.62 \cdot 0.98\, p_i^{e_i} < s^2 < 1.63 \cdot 1.021\, p_i^{e_i} < 1.67\, p_i^{e_i} < 2 p_i^{e_i},$$
   so $m_{p_i}(n) = \lfloor n / p_i^{e_i} \rfloor = 1$, while $s \equiv 1 \pmod M$ ensures $s$ is odd and $p_i \nmid n$.
3. **Local squareness at every $p \in S \cup \{2\}$.**
   - At $p = 2$: for every odd square $n \in Q_3$, $v_2(P_n) = 0$ and $P_n \equiv 1 \pmod 8$, so $\operatorname{disc}(F_n) \in (\mathbb{Q}_2^\times)^2$.
   - At $p = p_i \in S$: since $p_i^{e_i} \le n < 2 p_i^{e_i}$, we have $v_{p_i}(D_n) = e_i$ and $A_n(X) \equiv u_{p_i} X^{p_i^{e_i}} \pmod{p_i}$ with $u_{p_i} = D_n / p_i^{e_i} \not\equiv 0 \pmod{p_i}$. Since $p_i \nmid n$, Frobenius $X \mapsto X^{p_i^{e_i}}$ permutes the primitive $d$-th roots of unity for every $1 < d \mid n$, giving $R_d \equiv u_{p_i}^{\phi(d)} \pmod{p_i}$ and $P_n \equiv u_{p_i}^{n-1} \not\equiv 0 \pmod{p_i}$. Because $n - 1$ is even and $p_i$ is odd, Hensel's lemma gives $P_n \in (\mathbb{Q}_{p_i}^\times)^2$, hence $\operatorname{disc}(F_n) \in (\mathbb{Q}_{p_i}^\times)^2$. $\square$

## Reproducible evidence

`python3 Yamamura/Research/check_universal_witness_structure.py` constructs explicit $Q_3$ odd squares falling simultaneously in Band 1 (and coprime) for:
- $S = \{3, 5, 7\}$ ($k = 28$, $\text{bits}(n) = 29$),
- $S = \{3, 5, 7, 11\}$ ($k = 90$, $\text{bits}(n) = 91$),
- $S = \{3, 5, 7, 11, 13\}$ ($k = 418$, $\text{bits}(n) = 419$).

## Scope and implication

This proves unconditionally that no finite fixed-prime classification can cover all $Q_3$ odd squares: any universal witness theorem must select a degree-dependent prime $p(n) \to \infty$ (or derive a global contradiction from $P_n = \square$).
