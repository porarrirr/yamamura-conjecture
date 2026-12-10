# Universal Cauchy-decimation elimination of nonsplit above-degree prime divisors

Refs #1, #536, #538, #539, #550, #551. Unconditional structural theorem exploiting the exact harmonic coefficients $1/j$; no `Yamamura/Target.lean`, `Yamamura/Result.lean`, `research/proof_graph.json`, `STATUS.md`, workflow, or verifier changes.

## Motivation

In the abstract cyclotomic norm model (#538), primes $r > q^2$ that are nonsplit from $\mathbb{Q}(\zeta_q)$ to $\mathbb{Q}(\zeta_{q^2})$ (i.e., $v_q(r^f - 1) = 1$, where $f = \operatorname{ord}_q(r)$) appear freely as divisors of norms in $\mathbb{Q}(\zeta_{q^2})$. PR #550 introduced single-coordinate harmonic decimation ($G_0(y) = 0$) to test individual conductors computationally.

Here we use **all $t - 1$ non-constant decimation coordinates simultaneously** ($G_1(y) = \dots = G_{t-1}(y) = 0$). Because the actual coefficients of $F_n(X) = 1 + \sum_{j=1}^n X^j/j$ are exact reciprocals $1/j$, these coordinates form a **Cauchy matrix** over $\mathbb{F}_{r^{f_0}}$ whose determinant and unique kernel vector can be evaluated in closed form. This unconditionally eliminates **all** nonsplit above-degree prime divisors of $R_{q^2}(q^2)$ for every odd prime $q \ge 3$, and eliminates the lower half of the nonsplit tower for every prime-power square $n = q^{2e}$.

---

## Theorem 7 (Universal Cauchy-Decimation Theorem)

Let $n \ge 2$ be any integer, $\ell$ an odd prime, $c \ge 1$ with $\gcd(\ell, c) = 1$, and $d = \ell^j c \mid n$ ($j \ge 2$). Let $r > n$ be a rational prime dividing $R_d(n) = |\operatorname{Res}(\Phi_d, D_n F_n)|$. Put $f_0 := \operatorname{ord}_{\ell c}(r)$ and $a := v_\ell(r^{f_0} - 1) \ge 1$. Suppose $a < j$ (so $r$ is nonsplit at level $\ell^j$), and set $t := \ell^{j-a} \ge \ell$. Then:

1. **Strict-bound exclusion:** Necessarily $t \le \sqrt{n}$ (equivalently, $\ell^{2(j-a)} \le n$).
2. **Boundary exclusion:** If $t = \sqrt{n}$ and $\ell^a c \mid t$ (in particular whenever $c = 1$ and $t = \sqrt{n}$), then **no** such prime $r > n$ can exist, so strictly $t < \sqrt{n}$.

### Corollaries

- **Corollary 7a (Prime squares $n = q^2$, all odd primes $q \ge 3$):** Taking $d = q^2$ ($j = 2, c = 1$), any nonsplit prime $r > q^2$ has $a = 1$ and $t = q = \sqrt{n}$ with $q^1 \mid q$, which is impossible by (2). Therefore **every prime divisor $r > q^2$ of $R_{q^2}(q^2)$ satisfies $q^2 \mid (r^f - 1)$** (where $f = \operatorname{ord}_q(r)$). In particular, **Regime 2 of Theorem 4 is unconditionally empty** for every odd prime $q \ge 3$, reducing the cancelling-prime classification for $K = \mathrm{sf}(R_q) = \mathrm{sf}(R_{q^2})$ to a **dichotomy** (Band $\ge 7$ below $q^2/7$, or split above-degree $r > q^2$ with $q^2 \mid r^f - 1$).
- **Corollary 7b (Prime-power squares $n = q^{2e}$, all odd primes $q \ge 3$, $e \ge 1$):** For $d = q^{2e}$, every prime divisor $r > q^{2e}$ of $R_{q^{2e}}(q^{2e})$ satisfies $v_q(r^f - 1) \ge e + 1$ (where $f = \operatorname{ord}_q(r)$).

---

## Proof

Since $r > n$, $D_n = \operatorname{lcm}(1, \dots, n)$ is a unit modulo $r$, so $r \mid R_d(n)$ yields a primitive $d$-th root of unity $z \in \overline{\mathbb{F}}_r^\times$ with $F_n(z) = 0$.

1. **Power-basis decimation.** Set $y := z^t$. Then $\operatorname{ord}(y) = \ell^a c \mid r^{f_0} - 1$, so $y \in K := \mathbb{F}_{r^{f_0}}$. Moreover $y \notin (K^\times)^\ell$: if $y = w^\ell$ for some $w \in K^\times$, then $w^c \in K^\times$ would have exact order $\ell^{a+1}$, forcing $\ell^{a+1} \mid r^{f_0} - 1$ and contradicting $a = v_\ell(r^{f_0} - 1)$. Since $t = \ell^{j-a}$ is a power of the odd prime $\ell$, Capelli's criterion implies $X^t - y$ is irreducible over $K$, so $1, z, \dots, z^{t-1}$ is a $K$-basis of $K(z)$. Put $m_0 := n / t \in \mathbb{Z}_{>0}$. Writing
   $$F_n(z) = G_0(y) + \sum_{b=1}^{t-1} z^b G_b(y) = 0, \qquad G_b(Y) := \sum_{k=0}^{m_0 - 1} \frac{Y^k}{kt + b} \quad (1 \le b \le t - 1),$$
   linear independence forces $G_b(y) = 0$ in $K$ for every $b \in \{1, \dots, t - 1\}$. Equivalently, the nonzero vector $\mathbf{v}(y) := (1, y, \dots, y^{m_0 - 1})^T \in K^{m_0}$ lies in the kernel of the $(t - 1) \times m_0$ Cauchy matrix $M = \left(\frac{1}{kt + b}\right)_{1 \le b \le t-1,\, 0 \le k \le m_0 - 1}$ (every denominator satisfies $1 \le kt + b < m_0 t = n < r$).

2. **Case $t > \sqrt{n}$ (proving (1)).** Here $m_0 = n / t < t$, so $t - 1 \ge m_0$. The top $m_0 \times m_0$ submatrix $M_0 = \left(\frac{1}{kt + b}\right)_{1 \le b \le m_0,\, 0 \le k \le m_0 - 1}$ has Cauchy determinant
   $$\det(M_0) = \frac{\prod_{1 \le b < b' \le m_0} (b' - b) \cdot \prod_{0 \le k < k' \le m_0 - 1} t(k' - k)}{\prod_{b=1}^{m_0} \prod_{k=0}^{m_0 - 1} (kt + b)}.$$
   Every factor in both numerator and denominator lies strictly between $0$ and $n < r$, so $\det(M_0) \ne 0$ in $K$. Thus $M_0 \mathbf{v}(y) = \mathbf{0}$ forces $\mathbf{v}(y) = \mathbf{0}$, contradicting its first coordinate $1 \ne 0$.

3. **Case $t = \sqrt{n}$ and $\ell^a c \mid t$ (proving (2)).** Here $m_0 = t$, and deleting column $0$ from the $(t - 1) \times t$ matrix $M$ yields the $(t - 1) \times (t - 1)$ Cauchy submatrix $M' = \left(\frac{1}{kt + b}\right)_{1 \le b, k \le t - 1}$, whose determinant is again nonzero in $K$ (all factors lie in $(0, n) \subset (0, r)$). Hence $\dim_K \ker(M) = 1$.

   Over $\mathbb{Q}$, consider the partial fraction decomposition of the rational function
   $$\frac{(-1)^{t-1} t^{t-1} \prod_{b=1}^{t-1} (T + b)}{\prod_{k=0}^{t-1} (T - kt)} = \sum_{k=0}^{t-1} \frac{y_k}{T - kt}.$$
   Taking the residue at $T = kt$ gives the exact integers
   $$y_k = (-1)^k \binom{t - 1}{k} \binom{(k + 1)t - 1}{t - 1} \in \mathbb{Z} \qquad (0 \le k \le t - 1),$$
   with $y_0 = 1$. Evaluating at $T = -b$ ($1 \le b \le t - 1$) yields $\sum_{k=0}^{t-1} \frac{y_k}{kt + b} = 0$ in $\mathbb{Q}$, hence also in $K$. Thus $(y_0, \dots, y_{t-1})^T \in \ker(M)$ has first coordinate $1$. Since $\dim_K \ker(M) = 1$, we must have $y^k = y_k$ in $K$ for all $0 \le k \le t - 1$.

   Finally, multiplying the partial fraction identity by $T$ and letting $T \to \infty$ gives the exact integer identity
   $$\sum_{k=0}^{t-1} y_k = (-1)^{t-1} t^{t-1} = t^{t-1}$$
   (since $t$ is odd). Because $\operatorname{ord}(y) = \ell^a c > 1$ divides $t$, we have $y^t = 1$ and $y \ne 1$, so $\sum_{k=0}^{t-1} y^k = (y^t - 1)/(y - 1) = 0$ in $K$. Comparing the two sums in $K$ yields $t^{t-1} = 0$ in $K$, forcing $r \mid t^{t-1}$, which contradicts $r > n = t^2$. $\square$

---

## Verification

Verified in `Yamamura/Research/check_universal_witness_structure.py`:
- Exact Cauchy kernel and $\sum_{k=0}^{t-1} y_k = (-1)^{t-1} t^{t-1}$ verified over $\mathbb{Q}$ for $t = 3, \dots, 20$.
- Complete factorization of $R_9(9) = 1531 \cdot 113564970051005791$: both prime divisors $> 9$ satisfy $r \equiv 1 \pmod 9$.
- Exact $\gcd(\Phi_{81}, F_{81}) \pmod r$ sweep for all primes $81 < r < 5000$: the unique divisor $r = 163$ satisfies $v_3(163 - 1) = 4 \ge 3$ (Corollary 7b).
- Lean verification: `not run` (sandbox disk space constraint; no `.lean` files modified).


---

## Theorem 8: Global universal splitting bound for $R_{q^{2e}}(q^{2e})$ (all primes $r$, no size restriction)

Combining Corollary 7b (for $r > q^{2e}$) with the Band-$m$ degree bound $\operatorname{ord}_{q^{2e}}(r) \le m - 1$ (for $r < q^{2e}$) removes the $r > n$ hypothesis completely:

**Theorem 8 (Global Universal Splitting Bound).** Let $q \ge 3$ be any odd prime and $e \ge 1$ any integer. Then **every** rational prime $r$ dividing $R_{q^{2e}}(q^{2e})$ (whether $r < q^{2e}$ or $r > q^{2e}$) satisfies $r \notin \{2, q\}$ and
$$v_q\!\left(r^{\operatorname{ord}_q(r)} - 1\right) \ge e + 1, \qquad \text{hence } r^{q - 1} \equiv 1 \pmod{q^{e+1}}.$$

**Proof.** Since $R_{q^{2e}}(q^{2e})$ is odd and $\equiv 1 \pmod{q^{2e}}$ (PR #536), $r \notin \{2, q\}$. Put $f := \operatorname{ord}_q(r)$ and $a := v_q(r^f - 1) \ge 1$.
- If $r > q^{2e}$, Corollary 7b gives $a \ge e + 1$.
- If $r < q^{2e}$, put $e_r = \lfloor \log_r(q^{2e}) \rfloor \ge 1$ and $m = \lfloor q^{2e} / r^{e_r} \rfloor$. Then $1 \le m \le r - 1$ (since $r^{e_r + 1} > q^{2e}$). Because $r \ne q$, $r \mid R_{q^{2e}}(q^{2e})$ forces $K_m(X) \pmod r$ (degree $m - 1$) to have an irreducible factor of degree $\operatorname{ord}_{q^{2e}}(r)$, so $r > m \ge \operatorname{ord}_{q^{2e}}(r) + 1$. If $a \le e$, then $\operatorname{ord}_{q^{2e}}(r) = f q^{2e - a} \ge q^e$, so $r > q^e$, which forces $r^2 > q^{2e}$ and hence $e_r = 1$. Then $m = \lfloor q^{2e} / r \rfloor < q^e$, contradicting $m \ge q^e + 1$. Thus $a \ge e + 1$ in all cases. $\square$

### Corollaries for prime squares ($e = 1$, $n = q^2$)

1. **Global Wieferich-type splitting:** Every rational prime $r$ dividing $R_{q^2}(q^2)$ satisfies $\operatorname{ord}_{q^2}(r) = \operatorname{ord}_q(r)$ and $r^{q-1} \equiv 1 \pmod{q^2}$.
2. **Corollary 8a (Unconditional Band 1..3 exclusion from $R_{q^2}(q^2)$):** For every odd prime $q \ge 3$ and every prime $r \le q^2$ with $m_r = \lfloor q^2 / r^{e_r} \rfloor \le 3$ (in particular **every prime $r \in (q^2/4, q^2]$**), $r \nmid R_{q^2}(q^2)$.
   *Proof:* If $r \mid R_{q^2}(q^2)$, Theorem 8 gives $r \ne q$ and $f = \operatorname{ord}_{q^2}(r) \le m_r - 1 \le 2$. If $f = 1$, then $q^2 \mid (r - 1) \implies r \ge 2q^2 + 1 > q^2$. If $f = 2$, then $q^2 \mid (r^2 - 1) = (r - 1)(r + 1)$, so $q^2 \mid (r + 1) \implies r \ge q^2 - 1 > q^2/2$, forcing $m_r = 1$ and $f \le 0$, contradiction. $\square$
   Consequently, $v_p(P_{q^2}) = v_p(R_q)$ identically for every prime $p \in (q^2/4, q^2]$.


---

## Generalization of Theorem 8 to arbitrary degrees $n$ and mixed conductors $d = \ell^j c \mid n$

The same two-case proof (Theorem 7 for $r > n$, and $r > m_r \ge \operatorname{ord}_d(r) + 1 > \sqrt{n} \implies r^2 > n \implies e_r = 1 \implies m_r < \sqrt{n}$ for $r < n$) applies verbatim to **any** degree $n \ge 2$ and **any** conductor $d = \ell^j c \mid n$ ($\ell$ odd prime, $\gcd(\ell, c) = 1$, $j \ge 2$):

**Theorem 8' (General Global Splitting Bound).** For every integer $n \ge 2$, every conductor $d = \ell^j c \mid n$ ($\ell$ odd prime, $\gcd(\ell, c) = 1$, $j \ge 2$), and **every** rational prime $r \mid R_d(n)$ with $r \nmid n$, put $f_0 := \operatorname{ord}_{\ell c}(r)$ and $a := v_\ell(r^{f_0} - 1) \ge 1$. If $a < j$, then:
1. Necessarily $\ell^{j - a} \le \sqrt{n}$.
2. If $\ell^{j - a} = \sqrt{n}$ and $\ell^a c \mid \sqrt{n}$, no such prime $r$ exists, so strictly $\ell^{j - a} < \sqrt{n}$.

In particular, for any composite odd square $n = s^2$ whose largest prime-power factor $\ell^e \parallel s$ satisfies $\ell^e > s / \ell^e$ (i.e., $\ell^{2e} > s$), every prime divisor $r \nmid n$ of $R_{\ell^{2e} c}(n)$ (above or below $n$) satisfies $\ell^{2e - a} \le s$, unconditionally eliminating all nonsplit strata with $\ell^a < \ell^{2e}/s$.


---

## Theorem 9: Vieta constant-term obstruction, Band 1..5 exclusion from $R_{q^2}(q^2)$, and Band 1..8 collision exclusion

For any integer $m \ge 2$, the monic polynomial $m K_m(X) = X^{m-1} + \dots + m \in \mathbb{F}_r[X]$ (defined for every prime $r > m$) has constant term $m$. If an irreducible factor $g(X) \in \mathbb{F}_r[X]$ of degree $f \ge 2$ divides $\Phi_d(X) \pmod r$ ($d \in \{q, q^2\}$, $q \ge 3$ odd prime, $r \ne q$), then its roots are $\alpha, \alpha^r, \dots, \alpha^{r^{f-1}}$ with $\operatorname{ord}(\alpha) = d$ and $d \mid (r^f - 1)$, $q \nmid (r - 1)$ (since $f = \operatorname{ord}_q(r) > 1$ by Theorem 8). Hence $d \mid (1 + r + \dots + r^{f-1})$, so the product of the roots of $g$ is $\alpha^{1 + r + \dots + r^{f-1}} = 1$ in $\mathbb{F}_r^\times$, and the constant term of monic $g(X)$ is $(-1)^f$.

### Theorem 9a (Unconditional Band 1..5 exclusion from $R_{q^2}(q^2)$)

For every odd prime $q \ge 3$ and every prime $r \le q^2$ with $m_r = \lfloor q^2 / r^{e_r} \rfloor \le 5$ (in particular **every prime $r \in (q^2/6, q^2]$**), **$r \nmid R_{q^2}(q^2)$**. Consequently, $v_p(P_{q^2}) = v_p(R_q)$ holds identically on $(q^2/6, q^2]$.

**Proof.** Bands $m_r \le 3$ are excluded by Corollary 8a. For $r \mid R_{q^2}(q^2)$ in Band $m$ ($m < r$), Theorem 8 gives $f = \operatorname{ord}_{q^2}(r) = \operatorname{ord}_q(r) \ge 3$ and $f \le m - 1$.
- **Full degree ($f = m - 1$):** $m K_m(X) = g(X)$ gives $m \equiv (-1)^{m-1} \pmod r$, so $r \mid (m - (-1)^{m-1})$. For odd $m \ge 3$, $m - 1 < r$, impossible. For $m = 4$, $r \mid 5 \implies r = 5$, but $5^3 - 1 = 124 = 4 \cdot 31$ has no odd prime-square factor $q^2$. Thus Band 4 ($m = 4, f = 3$) and Band 5 with $f = 4$ are impossible.
- **Band 5, $f = 3$ (codimension 1):** $5 K_5(X) = (X - \gamma) g(X)$ with constant term $5 = (-\gamma)(-1) = \gamma$, forcing $K_5(5) \equiv 0 \pmod r$. Exact evaluation gives $K_5(5) = 2017/12$ ($2017$ prime), so $r = 2017$. However, $2017^2 + 2017 + 1 = 3 \cdot 331 \cdot 4099$ is squarefree, admitting no prime-square factor $q^2$. Thus Band 5 is completely excluded. $\square$

### Theorem 9b (Unconditional Band 1..8 exclusion from odd-valuation collisions in $\gcd(R_q, R_{q^2})$)

For every prime $q \ge 5$ and every prime $r \le q^2$ with $m_r \le 8$ (in particular **every prime $r \in (q^2/9, q^2]$**, and **every prime $r \le 11$**), $r$ **cannot** have odd valuation in both $R_q(q^2)$ and $R_{q^2}(q^2)$.

**Proof.** Bands $m_r \le 6$ are excluded by Theorem 2. By Theorem 2 and Theorem 8, any odd-valuation collision $r < q^2$ has $f = \operatorname{ord}_q(r) = \operatorname{ord}_{q^2}(r) \ge 3$ odd and $2f \le m_r - 1$, forcing distinct monic factors $g_1 \mid \Phi_q$ and $g_2 \mid \Phi_{q^2}$ of degree $f$ dividing $m_r K_{m_r}(X) \pmod r$, each with constant term $(-1)^f = -1$, so $g_1 g_2$ has constant term $(-1)(-1) = +1$.
- **Band 7 ($m_r = 7$):** $2f \le 6 \implies f = 3$, so $7 K_7(X) = g_1 g_2$ gives $7 \equiv 1 \pmod r \implies r \mid 6$, contradicting $r > 7$.
- **Band 8 ($m_r = 8$):** $2f \le 7 \implies f = 3$, so $8 K_8(X) = (X - \gamma) g_1 g_2$ gives $8 = -\gamma$, forcing $K_8(-8) \equiv 0 \pmod r$. Exact evaluation gives $K_8(-8) = -8030633/35$ with $8030633 = 13 \cdot 151 \cdot 4091$. Each $r \in \{13, 151, 4091\}$ has squarefree $\Phi_3(r) = r^2 + r + 1$: $13^2+13+1 = 3 \cdot 61$, $151^2+151+1 = 3 \cdot 7 \cdot 1093$, $4091^2+4091+1 = 13 \cdot 43 \cdot 29947$, admitting no prime-square factor $q^2$ ($q \ge 5$).
- **Primes $r \le 11$:** $m_r \ge 9 \implies r > 9 \implies r \ge 11$; for $r = 11$, $m_{11} \le 10 \implies 2f \le 9 \implies f = 3$, but $11^2 + 11 + 1 = 133 = 7 \cdot 19$ is squarefree. $\square$
