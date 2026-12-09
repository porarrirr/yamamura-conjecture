# Complete 3-adic and 5-adic Obstruction for Odd Square Degrees

## Exact claim and scope

- **Affected target:** `target` (Issue #1), specifically odd square degrees $n = s^2$ ($s \ge 3$ odd).
- **Disproved route:** Using $p = 3$ or $p = 5$ local square-class tests (valuation parity or unit quadratic character in $\mathbb{Q}_3^\times$ or $\mathbb{Q}_5^\times$) to witness $\operatorname{disc}(F_n) \notin (\mathbb{Q}^\times)^2$ for **any** odd square degree $n = s^2$.
- **Result (proved theorem):** For **every** odd square $n = s^2$ (whether $3 \mid s$, $5 \mid s$, or neither),
  $$\operatorname{disc}(F_n) \in (\mathbb{Q}_3^\times)^2 \cap (\mathbb{Q}_5^\times)^2.$$
  Not a single odd square degree in $\mathbb{N}$ has a $3$-adic or $5$-adic nonsquare witness.

## Proof

Let $p \in \{3, 5\}$ and let $n = s^2$ be an odd square. Write $n = d \cdot p^{2b}$ with $p \nmid d$ and $b \ge 0$, so $d = t^2$ is also an odd square (hence $d \equiv 1 \pmod 8$, and $d \equiv 1 \pmod 4$). Let $q = p^e \le n < p^{e+1}$ and $m = \lfloor n / q \rfloor \in \{1, \dots, p - 1\}$.

Since $n = s^2 \equiv 1 \pmod 8$, $\binom{n}{2}$ is even and $n \in (\mathbb{Q}_p^\times)^2$, so $\operatorname{disc}(F_n) \in (\mathbb{Q}_p^\times)^2$ if and only if $\prod_{\theta^n = 1, \theta \ne 1} F_n(\theta) \in (\mathbb{Q}_p^\times)^2$.

### 1. Unramified cluster ($\theta = \omega \xi$ with $\omega^d = 1, \omega \ne 1$, $\xi^{p^{2b}} = 1$)
For each such $\theta$, $q F_n(\theta) \equiv H_m(\omega^q) \pmod{\mathfrak{p}}$. Because $p \in \{3, 5\}$ and $d$ is odd with $p \nmid d$, $\gcd(G_d, H_m) = 1$ in $\mathbb{F}_p[x]$ (verified in `Yamamura/Research/FiveAdicValuation.lean` for $p = 5$, and immediate for $p = 3$). Taking the product over all $(d - 1) p^{2b}$ roots gives $q^{-(d-1)p^{2b}}$ (a square since $d - 1$ is even) times a $p$-adic unit congruent modulo $p$ to $(\operatorname{Res}(G_d, H_m))^{p^{2b}}$. Since $p^{2b}$ is odd, its Legendre symbol modulo $p$ equals $\left(\frac{\operatorname{Res}(G_d, H_m)}{p}\right)$:

- **Case $p = 3$:**
  - $m = 1$: $H_1(x) = x \implies \operatorname{Res}(G_d, H_1) = 1$ (square mod $3$).
  - $m = 2$: $H_2(x) \equiv -x(x - 1) \pmod 3 \implies \operatorname{Res}(G_d, H_2) \equiv (-1)^{d-1} G_d(0) G_d(1) = d = t^2 \equiv 1 \pmod 3$ (square mod $3$).
- **Case $p = 5$:**
  - $m = 1$: $H_1(x) = x \implies \operatorname{Res}(G_d, H_1) = 1$ (square mod $5$).
  - $m = 2$: $H_2(x) \equiv 3x(x + 2) \pmod 5 \implies \operatorname{Res}(G_d, H_2) \equiv 3^{d-1} \frac{2^d + 1}{3} \pmod 5$. Since $d = t^2 \equiv 1 \pmod 4$, $2^d \equiv 2 \pmod 5$, so $\frac{2^d + 1}{3} \equiv 1 \pmod 5$ (square mod $5$).
  - $m = 3$: $H_3(x) \equiv 2x(x + 1)(x - 2) \pmod 5 \implies \operatorname{Res}(G_d, H_3) \equiv 2^{d-1} G_d(-1) G_d(2) = 2^{d-1} \cdot 1 \cdot (2^d - 1) \equiv 2^{d-1} \cdot 1 \pmod 5$ (square mod $5$, since $d - 1$ is even).
  - $m = 4$: $H_4(x) \equiv 4x(x - 1)(x^2 - x + 1) \pmod 5 \implies \operatorname{Res}(G_d, H_4) \equiv 4^{d-1} G_d(1) \operatorname{Res}(G_d, \Phi_6) \pmod 5$. Here $G_d(1) = d = t^2$ is a square mod $5$, and $\operatorname{Res}(G_d, \Phi_6) \in \{1, 4\}$ (depending on whether $3 \mid d$), both of which are squares mod $5$.

By Hensel's lemma, the unramified cluster product lies in $(\mathbb{Q}_p^\times)^2$ in every case.

### 2. Ramified cluster ($\theta = \xi$ with $\xi^{p^{2b}} = 1, \xi \ne 1$, when $b \ge 1$)
Since $d = t^2$ is an odd square:
- For $p = 3$, $J_3 = \{2, 7, 22\}$ contains no odd squares, so $d \notin J_3$.
- For $p = 5$, $J_5 = \{4, 20, 24\}$ contains no odd integers at all, so $d \notin J_5$.

Hence $v_p(1 + H_n) = v_p(H_n) \le -2b$. Meanwhile, by the unique-minimum binomial Taylor valuation theorem, for every primitive $p^r$-th root of unity $\xi$ ($1 \le r \le 2b$) with $\pi = \xi - 1$:
$$v_p\!\left(F_n(\xi) - (1 + H_n)\right) = 2b - 2r + 1 + \frac{1}{p - 1} \ge -2b + 1 + \frac{1}{p - 1} > -2b \ge v_p(1 + H_n).$$
Therefore $F_n(\xi) = (1 + H_n)(1 + \varepsilon_\xi)$ with $v_p(\varepsilon_\xi) > 0$. Taking the product over all $p^{2b} - 1$ nontrivial roots $\xi$ gives
$$\prod_{\substack{\xi^{p^{2b}} = 1 \\ \xi \ne 1}} F_n(\xi) = (1 + H_n)^{p^{2b} - 1} \cdot u, \qquad u \in 1 + p \mathbb{Z}_p.$$
Since $p^{2b} - 1$ is even, $(1 + H_n)^{p^{2b} - 1} \in (\mathbb{Q}_p^\times)^2$, and $1 + p \mathbb{Z}_p \subset (\mathbb{Z}_p^\times)^2$ by Hensel's lemma.

Combining both clusters, $\operatorname{disc}(F_n) \in (\mathbb{Q}_p^\times)^2$ for every odd square $n = s^2$ and $p \in \{3, 5\}$. $\square$

## Evidence and reproduction

Run `python3 Yamamura/Research/check_five_seven_adic.py` (checks exact rational discriminants for $n = 9, 25, 49$ at $p = 3, 5$, confirming all are squares in $\mathbb{Q}_3^\times$ and $\mathbb{Q}_5^\times$).

## When a similar route still works

- For **non-square** $n \equiv 1 \pmod 4$ with $v_3(n)$, $v_5(n)$, or $v_7(n)$ odd, the same primes $p \in \{3, 5, 7\}$ succeed unconditionally (with zero exceptions for $p = 5, 7$, and only $n = 21$ for $p = 3$).
- For **odd square** degrees, local witnessing must use $p = 2$ (3/4 of dyadic shells), $p \ge 7$ (e.g., $p = 7$ covers ~42.5% of powers of 9 in PR #13), or degree-dependent primes such as $p \in (n/3, n/2]$.
