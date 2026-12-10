# Universal odd-valuation collision capacity bounds, conductor-level Band-2 size collapse, and odd-inertia harmonic decimation

Refs #1, #535, #536, #538, #539, #541, #548, #550. Mathematical research and structural reductions; no `Yamamura/Target.lean`, `Yamamura/Result.lean`, `research/proof_graph.json`, `STATUS.md`, workflow, or verifier changes.

## Setup and notation

Let $n = s^2$ be an odd square ($s \ge 5$, so $n \ge 25$, $n \equiv 1 \pmod 8$) in $Q_3 = \left[\frac{3}{2} 2^k, \frac{7}{4} 2^k\right)$. Write $D_n = \operatorname{lcm}(1, \dots, n)$, $A_n(X) = D_n F_n(X) \in \mathbb{Z}[X]$, and (by PR #539):

$$P_n := \prod_{1 < d \mid n} R_d = D_n^{n-1} \frac{\operatorname{disc}(F_n)}{n}, \qquad R_d := \left|\operatorname{Res}(\Phi_d, A_n)\right| = N_{\mathbb{Q}(\zeta_d)/\mathbb{Q}}(A_n(\zeta_d)) \in \mathbb{Z}_{>0}.$$

Thus $\operatorname{disc}(F_n) \in (\mathbb{Q}_p^\times)^2$ for all primes $p$ if and only if $P_n$ is a square in $\mathbb{Z}_{>0}$. For $m \ge 1$, set $K_m(X) := \sum_{t=1}^m X^{t-1}/t$, and for odd $t \ge 1$, set $M_t := (2^t + 1)/3 \equiv 3 \pmod 8$.

By `research/failures/finite-fixed-prime-q3-impossibility.md` (Theorem 1), no finite fixed set of primes can witness all $Q_3$ odd squares; any universal proof must either select a degree-dependent prime $p(n) \to \infty$ or rule out global cancellation in $P_n = \square$. Below we establish three unconditional general theorems that constrain cancellation across conductors and sharpen the degree-dependent Band-2 structure.

---

## Theorem 2: Universal degree-sum capacity bound for odd-valuation collisions and Band 1..6 exclusion

Let $n = s^2 \ge 25$ be any odd square, and let $p \le n$ be any prime with $p \nmid n$. Put $e = \lfloor \log_p n \rfloor \ge 1$ and $m = \lfloor n / p^e \rfloor \in \{1, \dots, p-1\}$. Define the odd-valuation conductor support at $p$:

$$\mathcal{C}_p^{\mathrm{odd}}(n) := \{1 < d \mid n : v_p(R_d) \equiv 1 \pmod 2\}.$$

### Theorem 2a (Degree-sum capacity bound)

Every $d \in \mathcal{C}_p^{\mathrm{odd}}(n)$ has **odd** multiplicative order $\operatorname{ord}_d(p)$, and

$$\sum_{d \in \mathcal{C}_p^{\mathrm{odd}}(n)} \operatorname{ord}_d(p) \le m - 1.$$

**Proof.** For each $d \in \mathcal{C}_p^{\mathrm{odd}}(n)$, cyclotomic inertia (PR #536) forces $f_d := \operatorname{ord}_d(p)$ to be odd, and $v_p(R_d) \ge 1$ gives $p \mid \operatorname{Res}(\Phi_d, A_n)$. Because $v_p(D_n) = e$ and $1 \le m < p$, all denominators $1, \dots, m$ are units modulo $p$, $K_m(X) \in \mathbb{F}_p[X]$ has exact degree $m - 1$, and $A_n(X) \equiv u_p X^{p^e} K_m(X^{p^e}) \pmod p$ with $u_p = D_n / p^e \not\equiv 0 \pmod p$. Since $\gcd(p, n) = 1$, $X \mapsto X^{p^e}$ permutes the roots of $\Phi_d(X)$ in $\overline{\mathbb{F}}_p^\times$, so $K_m(X) \pmod p$ vanishes at a primitive $d$-th root of unity $\alpha_d \in \overline{\mathbb{F}}_p^\times$. Its minimal polynomial $g_d(X) \in \mathbb{F}_p[X]$ divides both $\Phi_d(X) \pmod p$ and $K_m(X) \pmod p$, and has degree $f_d = \operatorname{ord}_d(p)$. Because $\gcd(p, n) = 1$, $(X^n - 1)/(X - 1) = \prod_{1 < d \mid n} \Phi_d(X)$ is separable over $\mathbb{F}_p$, so the irreducible polynomials $\{g_d\}_{d \in \mathcal{C}_p^{\mathrm{odd}}(n)}$ are pairwise distinct. Their product therefore divides $K_m(X) \pmod p$, yielding $\sum_{d \in \mathcal{C}_p^{\mathrm{odd}}(n)} f_d \le \deg(K_m) = m - 1$. $\square$

### Corollaries (unconditional non-cancellation in Bands 1..6)

1. **Band 2 ($m = 2$, all odd squares $n = s^2 \ge 25$, any $e \ge 1$):** $|\mathcal{C}_p^{\mathrm{odd}}(n)| \le 1$; no Band-2 prime can cancel between two distinct conductors.
2. **Bands 1..6 ($m \le 6$, all prime squares $n = q^2$ with prime $q \ge 5$, any $e \ge 1$):** $p$ **cannot** have odd valuation in both $R_q$ and $R_{q^2}$. In particular, **no prime $p \in (q^2/7, q^2]$** can cancel between $R_q$ and $R_{q^2}$: if $v_p(R_q)$ or $v_p(R_{q^2})$ is odd for any $p \le q^2$ with $m_p \le 6$, then $v_p(P_{q^2})$ is automatically odd and $\operatorname{disc}(F_{q^2}) \notin (\mathbb{Q}_p^\times)^2$.
   *Proof:* If $q, q^2 \in \mathcal{C}_p^{\mathrm{odd}}(q^2)$, then $p$ is odd (since $2 \nmid R_d$), both $f_1 = \operatorname{ord}_q(p)$ and $f_2 = \operatorname{ord}_{q^2}(p)$ are odd, and $f_1 + f_2 \le m - 1 \le 5$. Since $p \le q^2$, we cannot have $f_2 = 1$ (which would force $q^2 \mid (p-1)$ and hence $p \ge 2q^2 + 1 > q^2$). Thus $f_2 \ge 3$. If $f_1 = 1$, then $p \equiv 1 \pmod q$ and $p \not\equiv 1 \pmod{q^2}$, so $f_2 = q \ge 5$ and $f_1 + f_2 = 1 + q \ge 6 > 5$, contradiction. If $f_1 \ge 3$, then $f_2 \ge f_1 \ge 3$ and $f_1 + f_2 \ge 6 > 5$, contradiction. $\square$
3. **Band 3 ($m = 3$, all odd squares $n = s^2 \ge 25$):** If $p$ cancels between two conductors $d_1 \ne d_2$, then $\operatorname{ord}_{d_1}(p) = \operatorname{ord}_{d_2}(p) = 1$, so $\operatorname{lcm}(d_1, d_2) \mid (p - 1)$ and the product of the two roots of $K_3(X) = 1 + X/2 + X^2/3$ forces $3^{\operatorname{lcm}(d_1, d_2)} \equiv 1 \pmod p$.

---

## Theorem 3: Exact Band-2 small-shift reciprocity and conductor-level size collapse

Let $n = s^2 \ge 25$ be any odd square, and let $p \in \mathcal{P}_2(n) = (n/3, n/2]$ (nonempty and automatically coprime to $n$ by PR #548).

### Theorem 3a (Exact small-shift identities at both endpoints of Band 2)

Write $r_p := n - 2p$ (odd, $1 \le r_p < p$) and $t_p := 3p - n$ (even, $2 \le t_p < p$). Then:

$$P_n \equiv \square \cdot M_{r_p + 2} \pmod p, \qquad P_n \equiv \begin{cases} \square \pmod p & (t_p = 2), \\ \square \cdot 2^{-(t_p - 3)} M_{t_p - 3} \pmod p & (t_p \ge 4). \end{cases}$$

**Proof.** Since $p > n/3 > 8$, $p \ge 11$ is coprime to $6$. By Fermat's Little Theorem, $2^{p-1} \equiv 1 \pmod p$, so $2^n = 2^{2(p-1) + r_p + 2} \equiv 2^{r_p + 2} \pmod p$, giving $M_n \equiv M_{r_p + 2} \pmod p$. Similarly, $2^n = 2^{3(p-1) - (t_p - 3)} \equiv 2^{-(t_p - 3)} \pmod p$, giving $2^n + 1 \equiv 3 \pmod p$ for $t_p = 2$ and $M_n \equiv 2^{-(t_p - 3)} M_{t_p - 3} \pmod p$ for $t_p \ge 4$. Combine with $P_n \equiv \square \cdot M_n \pmod p$ (PR #548 Theorem 2). $\square$

### Theorem 3b (Conductor-level Band-2 size collapse across the $O((\log M)^2)$ GRH threshold)

For every divisor $d \mid s$ ($d > 1$) and every $p \in \mathcal{P}_2(n)$:

$$R_d \equiv u_p^{\phi(d)} 2^{-\phi(d)} \Phi_d(-2) \equiv \square \cdot \Phi_d(-2) \pmod p.$$

In particular, for any odd prime $q \mid s$:
1. $\Phi_q(-2) = M_q = (2^q + 1)/3 \equiv 3 \pmod 8$ is **unconditionally nonsquare**.
2. Its quadratic character conductor $D \le 4 M_q$ satisfies $\log D \le q \ln 2 + \ln(4/3) \le (\ln 2)\sqrt{n} + \ln(4/3)$, whereas $\max \mathcal{P}_2(n)$ reaches $n/2$:
   $$\frac{n}{2} \ge \frac{1}{2(\ln 2)^2} (\log M_q)^2 \approx 1.0407 (\log M_q)^2 > (\log D)^2 \qquad (\forall q \ge 29).$$

**Significance relative to PR #548:** For the full product $P_n$, $\log M_n \asymp n$ while $p \le n/2 = O(\log M_n)$, which sits strictly below even the GRH least-nonresidue bound $O((\log M)^2)$. Dropping to the lower conductor factor $R_q$ ($q \mid s$) collapses the logarithmic modulus size from $O(n)$ to $O(\sqrt{n})$ and crosses **above** the $(\log D)^2$ threshold.

---

## Theorem 4: General odd-inertia harmonic decimation trichotomy on prime squares

Let $n = q^2$ ($q \ge 5$ prime), and suppose $P_{q^2} = R_q R_{q^2}$ is a square in $\mathbb{Z}_{>0}$, so $R_q = K U^2$ and $R_{q^2} = K V^2$ for a squarefree integer $K \mid \gcd(R_q, R_{q^2})$.

**Theorem 4 (Odd-inertia decimation and complete prime-divisor trichotomy for $K$).** Every prime $r \mid K$ has odd inertia degree $f := \operatorname{ord}_q(r)$, and must belong to one of exactly three regimes:

1. **Low-band below-degree ($r \le q^2/7$ with $m_r = \lfloor q^2 / r^{e_r} \rfloor \ge 7$):** all primes $r \le q^2$ in Bands $1 \le m_r \le 6$ (including all $r \in (q^2/7, q^2]$) and $r \in \{2, q\}$ are excluded unconditionally by Theorem 2.
2. **Nonsplit above-degree ($r > q^2$ with $v_q(r^f - 1) = 1$):** $r$ must divide the shortened harmonic resultant
   $$S_{1,2}(q^2) := \operatorname{Res}\!\left(\Phi_q,\, D_q\left(q + \sum_{k=1}^q \frac{Y^k}{k}\right)\right) > 0,$$
   extending PR #550 from $f = 1$ to **all odd inertia degrees** $f = \operatorname{ord}_q(r)$.
   *Proof:* Let $z \in \overline{\mathbb{F}}_r$ be a primitive $q^2$-th root of unity with $F_{q^2}(z) = 0$. Then $y = z^q$ has exact order $q$, hence $y \in K_f := \mathbb{F}_{r^f}$. Because $v_q(r^f - 1) = 1$, $K_f^\times$ contains no element of order $q^2$, so $y \notin (K_f^\times)^q$. Since $q$ is an odd prime, $X^q - y$ is irreducible over $K_f$, so $1, z, \dots, z^{q-1}$ is a $K_f$-basis of $K_f(z)$. The $z^0$-coordinate of $F_{q^2}(z) = 0$ is $1 + \sum_{k=1}^q y^k/(qk) = q^{-1}(q + \sum_{k=1}^q y^k/k) = 0$ in $K_f$. Since $r > q^2 > q$, $q$ and $D_q$ are units modulo $r$, forcing $r \mid S_{1,2}(q^2)$. Positivity $S_{1,2}(q^2) > 0$ follows from PR #550's archimedean bound. $\square$
3. **Split above-degree ($r > q^2$ with $v_q(r^f - 1) \ge 2$):** $r^f \equiv 1 \pmod{q^2}$ with $f = \operatorname{ord}_q(r)$ odd, so $r$ splits from $\mathbb{Q}(\zeta_q)$ to $\mathbb{Q}(\zeta_{q^2})$.

---

## Connection to the final goal and remaining open obligations

These theorems do **not** yet yield an unconditional proof of $\exists p,\, \operatorname{disc}(F_n) \notin (\mathbb{Q}_p^\times)^2$ for all $Q_3$ odd squares $n = s^2$. Specifically, for the sharpest open case $n = q^2 \in Q_3$ ($q$ prime), two concrete obligations remain:

1. **Unconditional non-squareness of $R_q$ (or $P_{q^2}$):** Even though Theorem 3b crosses the $(\log D)^2$ GRH threshold for $R_q$ via $M_q$ on $(q^2/3, q^2/2]$, proving unconditionally that $\exists p \in (q^2/3, q^2/2]$ with $(M_q/p) = -1$ (or directly proving $R_q \neq \square$) still requires bypassing Burgess's exponential bound $M_q^{1/(4\sqrt{e})+\varepsilon}$.
2. **Global non-cancellation ($K = \mathrm{sf}(R_q) \ne \mathrm{sf}(R_{q^2})$):** Theorem 4 restricts any cancelling prime $r \mid K$ to three narrow strata (Band $\ge 7$ below $q^2/7$, nonsplit divisors of $\gcd(R_q, S_{1,2}(q^2))$, or split above-degree primes with $r^f \equiv 1 \pmod{q^2}$), but ruling out all three strata simultaneously (especially Regime 3, where $r > q^2$ splits from $\mathbb{Q}(\zeta_q)$ to $\mathbb{Q}(\zeta_{q^2})$) remains open.

## Verification

- **Exact independent Python/SymPy replay:** `python3 Yamamura/Research/check_universal_witness_structure.py` passes all checks:
  - Theorem 1: explicit simultaneous Band-1 $Q_3$ odd squares for $S = \{3,5,7\}$, $\{3,5,7,11\}$, $\{3,5,7,11,13\}$.
  - Theorem 2: exact resultant capacity checks at $n = 25, 49$ and exhaustive verification of $f_1 + f_2 \ge 6$ across all $22{,}111$ odd-order pairs with $5 \le q < 200$ prime and $p \le q^2$ odd prime.
  - Theorem 3: $5{,}240$ exact Band-2 small-shift congruences across all $Q_3$ odd squares $s \le 200$, exact $R_q / R_{q^2}$ Legendre checks at $n = 25, 49$, and threshold crossing $q^2/2 > (\log(4M_q))^2$ for all primes $29 \le q < 2000$.
  - Theorem 4: exact $\gcd(R_q, S_{1,2}(q^2)) = 1$ controls for $q = 3, 5, 7, 11$.
- **Harness unit tests:** `python3 -m unittest discover -s tests` (8 tests, OK).
- **Lean verification:** `not run` (sandbox disk has 44 MB free, insufficient for `lake exe cache get` Mathlib cache; no `.lean` files modified).
