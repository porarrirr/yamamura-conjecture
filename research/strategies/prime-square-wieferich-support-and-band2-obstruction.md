# Prime-Square Cyclotomic Norm Support, Wieferich-Splitting Obstructions, Bands 1–6 Collision Immunity, and the Sharp Band-2 Spectral Barrier

- **Issue & Node**: Refs #1 (`target`, exploration).
- **Related PRs reviewed**: #235, #251, #253, #255, #256, #270, #276, #277, #283, #284, #288, #289 (and foundational bridges #151, #227, #228, #250, #252, #258).
- **Role**: Mathematical research (candidate prose proofs + exact Python verification script `Yamamura/Research/check_prime_square_wieferich_support.py` + companion obstruction record `research/failures/prime-square-band2-spectral-gap-obstruction.md`).
- **Status**: Complete prose proofs of Theorems 1–4; all exact arithmetic, resultant, modular gcd, and spectral-constant controls pass in Python (`3.809s`). Lean 4.36.0 now contains `Yamamura.Research.PrimeSquareWieferichSupport`: kernel-reduced Wolstenholme numerator depth-two certificates, exact Wieferich/order certificates for the two exceptional candidates, their band/order parameters, the `q=5` mod-3 local layer, the `q=463` Band-2 scale row, and census dimensions. Cyclotomic resultant support, splitting-field inertia, spectral explicit formulas, and the global square-hypothesis synthesis remain unformalized. `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit); no changes to `Yamamura/Target.lean`, `Yamamura/Result.lean`, `research/proof_graph.json`, or `STATUS.md`.

---

## 1. Problem Setup and Exact Mathematical Delta

For an odd prime $q \ge 3$, set $n = q^2$, $L = \operatorname{lcm}(1, \dots, q^2)$, $F_n(X) = 1 + \sum_{k=1}^n X^k / k$, $A(X) = L F_n(X) \in \mathbb{Z}[X]$, and
$$R_q := \operatorname{Res}(\Phi_q, A) = N_{K_1/\mathbb{Q}}(A(\zeta_q)) \in \mathbb{Z}_{>0}, \qquad R_{q^2} := \operatorname{Res}(\Phi_{q^2}, A) = N_{K_2/\mathbb{Q}}(A(\zeta_{q^2})) \in \mathbb{Z}_{>0},$$
where $K_1 = \mathbb{Q}(\zeta_q)$ and $K_2 = \mathbb{Q}(\zeta_{q^2})$. Since $n = q^2 \equiv 1 \pmod 4$ is an odd square and $\phi(q) = q-1$, $\phi(q^2) = q(q-1)$ are even, the rational discriminant satisfies
$$[\operatorname{disc}(F_{q^2})] = [R_q \cdot R_{q^2}] \quad \text{in } \mathbb{Q}^\times / (\mathbb{Q}^\times)^2,$$
so proving $\operatorname{disc}(F_{q^2}) \notin \mathbb{Q}^2$ in the hard third dyadic quarter ($\frac{3}{2} 2^k \le q^2 < \frac{7}{4} 2^k$) is equivalent to proving $[R_q] \neq [R_{q^2}]$.

Prior work (#235, #253, #276, #283, #288, #289) isolates prime squares $n = q^2$ as the hardest residual case:
1. Only two actual cyclotomic norm factors exist, so composite-degree low-conductor cuts (#283 Theorem 2, #284, #289 Theorem 2) do not apply.
2. Applying #283's smooth Band-2 GRH explicit formula to $R_q$ alone faces an exact $5.346\times$ constant gap ($\log Q_q \le q \log 2$ vs. $c_{\mathrm{main}} q \approx 0.129645 \, q$), and proving $R_q \notin \mathbb{Q}^2$ alone does not rule out odd-valuation cancellation against $R_{q^2}$.
3. By #288 Theorem 3, inertia witnesses vanish identically for all primes with $2 \mid \operatorname{ord}_q(p)$ (density $\ge 1 - 2^{-v_2(q-1)}$).

This note proves four new structural results specific to prime squares $n = q^2$:
- **Theorem 1 (Unconditional — Universal Wieferich-Splitting Support & Relative-Norm Structure)**: Every prime $p \mid R_{q^2}$ (whether $p < q^2$ or $p > q^2$) satisfies $p \neq 2, q$ and $p^{q-1} \equiv 1 \pmod{q^2}$ (splitting completely in $K_2 / K_1$); odd-valuation primes of $R_{q^2}$ lie in the subgroup $H_{\mathrm{odd}}(q^2) = \{x \bmod q^2 : x^u \equiv 1 \pmod{q^2}\}$ ($u = (q-1)/2^{v_2(q-1)}$), forcing $\left(\frac{p}{q}\right) = +1$; never do all $q$ split primes above $\mathfrak{p} \subset \mathcal{O}_{K_1}$ divide $A(\zeta_{q^2})$; at the ramified prime $q \ge 5$, Wolstenholme's theorem yields $q^{2\phi(d)} \operatorname{Res}(\Phi_d, F_{q^2}) \equiv 1 \pmod{q^2}$ for both $d \in \{q, q^2\}$; and the non-Wieferich part $R_q^{\mathrm{nw}}$ of $R_q$ satisfies $\gcd(R_q^{\mathrm{nw}}, R_{q^2}) = 1$, yielding a direct witness certificate for $[R_q] \neq [R_{q^2}]$ without ever evaluating $\Phi_{q^2}$ or $R_{q^2}$ (sharpening #235 for prime squares).
- **Theorem 2 (Unconditional — Bands 1–3 $R_{q^2}$-Support Exclusion, Bands 1–6 Collision Immunity, and Complete Below-Degree Exclusion for Fermat & Safe Primes)**: No prime $p \le q^2$ in Bands 1–3 ($p^e \le q^2 < 4p^e$) divides $R_{q^2}$ at all; no prime $p \le q^2$ in Bands 1–6 ($p^e \le q^2 < 7p^e$, including all $p \in (q^2/7, q^2]$) divides $\gcd(R_q, R_{q^2})$ to any valuation (extending #283 Lemma 2.2 from Bands 1–2 to Bands 1–6 and bypassing #256's Band-5 collision barrier for prime squares); any odd-valuation prime $p \le q^2$ of $R_q$ in Bands 2–6 automatically certifies $\operatorname{disc}(F_{q^2}) \notin \mathbb{Q}^2$; and for **every Fermat prime** ($q = 2^a + 1$) and **every safe prime** ($q = 2r + 1$, $r$ prime), **no prime $p \le q^2$ at all** can mediate an odd-valuation collision between $R_q$ and $R_{q^2}$.
- **Theorem 3 (GRH Obstruction — Sharp Band-2 Spectral Lower Bound)**: Proves that PR #283's $5.346\times$ gap cannot be closed by optimizing the test function on Band 2 $(q^2/3, q^2/2)$ under triangle-inequality zero-sum bounding: the exact positive-definite supremum is $c_{\mathrm{opt}} = 2\sinh(a)/6^{1/4} = 0.1297565\dots$ ($5.3419\times$ gap, only $0.086\%$ better than #283), and for **any** smooth nonnegative weight $w$ supported on $[q^2/3, q^2/2]$, the autocorrelation has **identically zero prime-power sum** (since $\log(3/2) < \log 2$) and sharp Cauchy-Schwarz ratio $\frac{\sum_\rho |H_w(\rho)|}{M} \ge \frac{\sqrt{6}}{\sqrt{\log(3/2)}} \frac{\log Q_q - 5.38}{q} \to 2.66639\dots > 1$ (improving #276 §4 by a factor of $\sqrt{3}$ and removing the $O(\sqrt{n}\log n)$ error term).
- **Theorem 4 (Global Square-Hypothesis Synthesis & Unconditional $D > 1$ Forcing)**: Combines Theorems 1–2 with #270's cross-index $C'_{q,q^2}$ into a unified constraint system on the hypothetical common squarefree kernel $D = \operatorname{sf}(R_q) = \operatorname{sf}(R_{q^2})$, and proves unconditionally that $D > 1$ on explicit positive-density third-dyadic-quarter congruence/scale families at $p = 3$ and $p = 5$ where the full discriminant is a local square (forcing the existence of a Wieferich-splitting collision prime with $p^u \equiv 1 \pmod{q^2}$).

We do **not** claim a complete proof of $[R_q] \neq [R_{q^2}]$ for all third-dyadic-quarter prime squares. Section 6 records the exact remaining mathematical obligation.

---

## 2. Theorem 1: Universal Wieferich-Splitting Support & Relative-Norm Structure

### Statement
Let $q \ge 3$ be an odd prime, $n = q^2$, $K_1 = \mathbb{Q}(\zeta_q)$, $K_2 = \mathbb{Q}(\zeta_{q^2})$, $A(X) = L F_{q^2}(X)$, $\beta := A(\zeta_q) \in \mathcal{O}_{K_1}$, and $\alpha := N_{K_2/K_1}(A(\zeta_{q^2})) \in \mathcal{O}_{K_1}$, so $R_q = N_{K_1/\mathbb{Q}}(\beta)$ and $R_{q^2} = N_{K_1/\mathbb{Q}}(\alpha)$. Then:

1. **Primes $p = 2$ and $p = q$ (Wolstenholme congruence)**: $v_2(R_q) = v_2(R_{q^2}) = 0$ and $v_q(R_q) = v_q(R_{q^2}) = 0$. Moreover, for every prime $q \ge 5$,
   $$q^2 F_{q^2}(\zeta_q) \equiv 1 \pmod{q^2 \mathcal{O}_{K_1}}, \qquad N_{K_2/K_1}\!\left(q^2 F_{q^2}(\zeta_{q^2})\right) \equiv 1 \pmod{q^2 \mathcal{O}_{K_1}},$$
   and consequently
   $$q^{2(q-1)} \operatorname{Res}(\Phi_q, F_{q^2}) \equiv 1 \pmod{q^2}, \qquad q^{2q(q-1)} \operatorname{Res}(\Phi_{q^2}, F_{q^2}) \equiv 1 \pmod{q^2}.$$
   In particular, both $R_q$ and $R_{q^2}$ are squares in $\mathbb{Q}_q^\times$.
2. **Universal Wieferich-Splitting Law for $R_{q^2}$**: Every prime $p \mid R_{q^2}$ (whether $p < q^2$ or $p > q^2$) satisfies $p \neq 2, q$ and
   $$\operatorname{ord}_{q^2}(p) = \operatorname{ord}_q(p), \qquad \text{equivalently } p^{q-1} \equiv 1 \pmod{q^2}.$$
   Thus every prime ideal $\mathfrak{p} \subset \mathcal{O}_{K_1}$ dividing $\alpha$ splits completely in $K_2 / K_1$. If in addition $v_p(R_{q^2}) \equiv 1 \pmod 2$, then $B := \operatorname{ord}_q(p)$ is odd and
   $$p^u \equiv 1 \pmod{q^2}, \qquad u := \frac{q-1}{2^{v_2(q-1)}},$$
   forcing $\left(\frac{p}{q}\right) = +1$ (and $p$ is a $(2^{v_2(q-1)} q)$-th power residue modulo $q^2$).
3. **Strict Incomplete Fiber Divisibility in $K_2/K_1$**: For every prime ideal $\mathfrak{p} \subset \mathcal{O}_{K_1}$, $\mathfrak{p} \mathcal{O}_{K_2} \nmid A(\zeta_{q^2})$. In particular, at every completely split prime $\mathfrak{p} \mathcal{O}_{K_2} = \mathfrak{P}_1 \cdots \mathfrak{P}_q$ dividing $\alpha$, at most $q - 1$ of the $q$ primes $\mathfrak{P}_i$ divide $A(\zeta_{q^2})$.
4. **Non-Wieferich Private-Support Witness Certificate**: Write $R_q = R_q^{\mathrm{W}} \cdot R_q^{\mathrm{nw}}$, where $R_q^{\mathrm{W}}$ collects all prime powers $p^{v_p(R_q)}$ with $p^{q-1} \equiv 1 \pmod{q^2}$ and $R_q^{\mathrm{nw}}$ collects all prime powers with $p^{q-1} \not\equiv 1 \pmod{q^2}$. Then
   $$\gcd\!\left(R_q^{\mathrm{nw}},\, R_{q^2}\right) = 1.$$
   Therefore, if $R_q^{\mathrm{nw}} \notin \mathbb{Z}^2$ (in particular, if any prime $p$ with $p^{q-1} \not\equiv 1 \pmod{q^2}$ has odd valuation in $R_q$), then $[R_q] \neq [R_{q^2}]$ and $\operatorname{disc}(F_{q^2}) \notin \mathbb{Q}^2$.

### Proof
**(1)** For $p = 2$, $2^k \parallel L$ with $k = \lfloor \log_2(q^2) \rfloor$, so $A(X) \equiv X^{2^k} \pmod 2$ and $\operatorname{Res}(\Phi_d, X^{2^k}) = \Phi_d(0)^{2^k} = 1 \pmod 2$.

For $p = q$, $v_q(L) = 2$ and
$$q^2 F_{q^2}(X) = X^{q^2} + q \sum_{j=1}^{q-1} \frac{X^{qj}}{j} + q^2 \left(1 + \sum_{\substack{1 \le k < q^2 \\ q \nmid k}} \frac{X^k}{k}\right).$$
At $y = \zeta_q$, $y^{q^2} = y^{qj} = 1$, so $q^2 F_{q^2}(y) = 1 + q H_{q-1} + q^2 u_1$ with $u_1 \in \mathcal{O}_{K_1,(q)}$. For $q \ge 5$, Wolstenholme's theorem gives $q^2 \mid H_{q-1}$, so $q H_{q-1} \in q^3 \mathbb{Z}_q$ and $q^2 F_{q^2}(y) \equiv 1 \pmod{q^2 \mathcal{O}_{K_1,(q)}}$. Taking $N_{K_1/\mathbb{Q}}$ gives $q^{2(q-1)} \operatorname{Res}(\Phi_q, F_{q^2}) \equiv 1 \pmod{q^2}$. (For $q = 3$, $3 H_2 = 9/2$, still giving $\equiv 1 \pmod 3$.)

At $x = \zeta_{q^2}$ ($x^q = y$), $q^2 F_{q^2}(x) \equiv 1 + q S(y) \pmod{q^2 \mathcal{O}_{K_2,(q)}}$ where $S(y) = \sum_{j=1}^{q-1} y^j/j \in \mathcal{O}_{K_1,(q)}$. Since $1 + q S(y)$ is fixed by $\operatorname{Gal}(K_2/K_1)$, taking the relative norm gives
$$N_{K_2/K_1}\!\left(q^2 F_{q^2}(x)\right) \equiv (1 + q S(y))^q = 1 + q^2 S(y) + \binom{q}{2} q^2 S(y)^2 + \cdots \equiv 1 \pmod{q^2 \mathcal{O}_{K_1,(q)}}$$
for $q \ge 5$. Taking $N_{K_1/\mathbb{Q}}$ yields $q^{2q(q-1)} \operatorname{Res}(\Phi_{q^2}, F_{q^2}) \equiv 1 \pmod{q^2}$. Because $v_q(L) = 2$, $v_q(R_q) = v_q(R_{q^2}) = 0$, and both are $\equiv (L/q^2)^{\phi(d)} \pmod{q^2}$, hence squares in $\mathbb{Q}_q^\times$ (since $\phi(d)$ is even).

**(2)** Suppose $p \mid R_{q^2}$. By (1), $p \neq 2, q$. Put $B = \operatorname{ord}_q(p)$, $c = \gcd(q^2, p^B - 1) \in \{q, q^2\}$, and $J = q^2 / c \in \{1, q\}$, so by LTE $\operatorname{ord}_{q^2}(p) = B J$.
- If $p > q^2$, PR #253 eq. (1) gives $J(J+1) B \le n = q^2$. If $J = q$, then $q(q+1)B \ge q^2 + q > q^2$, impossible.
- If $p < q^2$, write $p^e \le q^2 < p^{e+1}$ ($e \ge 1$) and $m = \lfloor q^2 / p^e \rfloor < p$. Then $A(X) \bmod p$ is a nonzero scalar times $H_m(X)^{p^e}$ where $H_m(X) = X \sum_{j=1}^m X^{j-1}/j$. Since $p \mid R_{q^2}$, $H_m(X)/X$ (of degree $m - 1$) has a primitive $q^2$-th root of unity in $\overline{\mathbb{F}}_p$, whose minimal polynomial over $\mathbb{F}_p$ has degree $BJ$. Thus $BJ \le m - 1 < p \le p^e$. If $J = q$, then $m \ge q + 1$ and $p^e \ge p \ge m + 1 \ge q + 2$, giving $q^2 \ge m p^e \ge (q+1)(q+2) > q^2$, contradiction.

Therefore $J = 1$ in all cases, so $p^B \equiv 1 \pmod{q^2}$. Since $B \mid (q-1)$ and $\gcd(q, (q-1)/B) = 1$, this is equivalent to $p^{q-1} \equiv 1 \pmod{q^2}$. Since $p \neq q$ is unramified in $K_2$, its residue degree in $K_2$ is $B = \operatorname{ord}_{q^2}(p)$, which divides $v_p(R_{q^2})$. Thus $v_p(R_{q^2})$ odd forces $B$ odd, so $B \mid u = (q-1)/2^{v_2(q-1)}$ and $p^u \equiv 1 \pmod{q^2}$. In particular, $p^{(q-1)/2} = (p^u)^{2^{v_2(q-1)-1}} \equiv 1 \pmod{q^2}$, giving $\left(\frac{p}{q}\right) = +1$.

**(3)** Suppose $\mathfrak{p} \mathcal{O}_{K_2} \mid A(\zeta_{q^2})$ for a prime $\mathfrak{p} \mid p$ of $K_1$. By (1), $p \neq 2, q$, and $A(X) \bmod p$ vanishes on the entire $q$-element coset $\{x \in \overline{\mathbb{F}}_p : x^q = y\}$ where $y = \zeta_q \bmod \mathfrak{p}$.
- If $p > q^2$, PR #253's coset-multiplicity lemma for $J = q$ (with $M = q^2 / q = q$) implies that $y$ is a root of multiplicity $q + 1$ of the degree-$q$ nonzero polynomial $T(Y)$, impossible since $q + 1 > q$.
- If $p < q^2$, $H_m(X)/X$ (of degree $m - 1$) vanishes on all $q$ distinct roots of $X^q - y$, so $m - 1 \ge q \implies m \ge q + 1$ and $p^e \ge p \ge m + 1 \ge q + 2$, giving $q^2 \ge m p^e \ge (q+1)(q+2) > q^2$, contradiction.

**(4)** Immediate from (2): no prime dividing $R_q^{\mathrm{nw}}$ can divide $R_{q^2}$. $\square$

---

## 3. Theorem 2: Bands 1–3 $R_{q^2}$-Support Exclusion, Bands 1–6 Collision Immunity, and Fermat/Safe Prime Below-Degree Exclusion

### Statement
Let $q \ge 3$ be an odd prime and $n = q^2$. For any prime $p \le q^2$ with $p \neq 2, q$, write $p^e \le q^2 < p^{e+1}$ ($e \ge 1$) and $m = \lfloor q^2 / p^e \rfloor < p$ (so $p$ lies in leading Band $m$). Then:

1. **Bands 1–3 $R_{q^2}$-Support Exclusion**: If $m \in \{1, 2, 3\}$ (in particular, for every prime $p \in (q^2/4, q^2]$), then $p \nmid R_{q^2}$.
2. **Bands 1–6 Complete Collision Immunity**: If $m \in \{1, 2, 3, 4, 5, 6\}$ (in particular, for every prime $p \in (q^2/7, q^2]$), then $p \nmid \gcd(R_q, R_{q^2})$ (to any valuation, even or odd).
3. **Automatic Bands 2–6 Singular Witness Principle**: If any prime $p \le q^2$ in Bands 2–6 satisfies $v_p(R_q) \equiv 1 \pmod 2$, then $v_p(R_{q^2}) = 0$, so $v_p(\operatorname{disc}(F_{q^2})) \equiv 1 \pmod 2$ and $\operatorname{disc}(F_{q^2}) \notin \mathbb{Q}^2$ unconditionally.
4. **Sharp Below-Degree Odd-Valuation Collision Budget & Complete Exclusion for Fermat and Safe Primes**: Any prime $p \le q^2$ with $v_p(R_q) \equiv v_p(R_{q^2}) \equiv 1 \pmod 2$ must satisfy:
   - $B = \operatorname{ord}_q(p)$ is odd, $B \mid (q-1)$, and $3 \le B \le \frac{q-3}{2}$;
   - $p^B \equiv 1 \pmod{q^2}$ (in particular, $p$ belongs to the set of at most $u - 1 \le \frac{q-3}{2}$ integers in $(1, q^2)$ solving $x^u \equiv 1 \pmod{q^2}$);
   - $2B + 1 \le m < p \le p^e \le \frac{q^2}{2B+1}$ with $1 \le e < B$.

   Consequently, whenever $q$ is a **Fermat prime** ($q = 2^a + 1$) or a **safe prime** ($q = 2r + 1$, $r$ odd prime), **no prime $p \le q^2$ at all** can mediate an odd-valuation collision between $R_q$ and $R_{q^2}$.

### Proof
Suppose $p \le q^2$ divides $R_{q^2}$. By Theorem 1(2), $p \neq 2, q$ and $p^B \equiv 1 \pmod{q^2}$ with $B = \operatorname{ord}_q(p)$.
- $B = 1$ forces $p \equiv 1 \pmod{q^2}$, impossible for $p \le q^2$.
- $B = 2$ forces $q^2 \mid (p - 1)(p + 1)$. Since $\gcd(p - 1, p + 1) = 2$ and $q$ is odd, $q^2 \mid (p - 1)$ or $q^2 \mid (p + 1)$. For $p \le q^2$, the only possibility is $p = q^2 - 1 = (q - 1)(q + 1)$, which is even and $\ge 8$, never prime.

Hence $B \ge 3$. Since $p \mid R_{q^2}$, $H_m(X)/X$ (of degree $m - 1$) is divisible over $\mathbb{F}_p$ by a degree-$B$ irreducible factor of $\Phi_{q^2}$. Thus $m - 1 \ge B \ge 3$, proving $m \ge 4$ and (1).

If in addition $p \mid R_q$, then $H_m(X)/X$ is also divisible by a degree-$B$ irreducible factor of $\Phi_q$. Since $p \neq q$, $\gcd(\Phi_q, \Phi_{q^2}) = 1$ in $\mathbb{F}_p[X]$, so these two irreducible factors are coprime. Thus $m - 1 \ge 2B \ge 6$, proving $m \ge 7$ and (2). Part (3) follows immediately from (2).

For (4), oddness of $v_p(R_q)$ forces $B$ odd, and $(2B + 1)^2 \le m^2 < m p \le m p^e \le q^2$ gives $2B + 1 < q$, i.e., $B \le \frac{q-3}{2}$. Also $p^B \equiv 1 \pmod{q^2}$ implies $p^B \ge q^2 + 1 > p^e$, so $e < B$. Since $x^u \equiv 1 \pmod{q^2}$ has exactly $u$ solutions in $(\mathbb{Z}/q^2\mathbb{Z})^\times$ and $x = 1$ is excluded, at most $u - 1$ integers in $(1, q^2)$ qualify.
- If $q = 2^a + 1$ (Fermat prime), then $u = 1$, so no odd $B \ge 3$ divides $q - 1$.
- If $q = 2r + 1$ with $r$ odd prime (safe prime), then the only odd divisor $B > 1$ of $q - 1$ is $B = r = (q - 1)/2$, which violates $B \le \frac{q - 3}{2}$. $\square$

---

## 4. Theorem 3: Sharp Band-2 Spectral Obstruction for PR #283's $5.346\times$ GRH Gap

In PR #283, applying Weil's explicit formula with the triangle kernel $\psi(v) = (2a - |v|)_+$ ($a = \frac{1}{4}\log(3/2)$) to $\chi_q(p) = \left(\frac{(2^q+1)/3}{p}\right)$ on Band 2 $(q^2/3, q^2/2)$ requires $\log Q_q < c_{\mathrm{main}} q - O(1)$ with $c_{\mathrm{main}} = \frac{16 \sinh^2(a/2)}{2a \cdot 6^{1/4}} = 0.12964552\dots$, leaving a $5.34648\times$ gap when $\log Q_q \sim (\log 2) q$.

### Statement (Conditional on GRH for $L(s, \chi_D)$)
Let $D > 1$ be squarefree with $D \equiv 3 \pmod 8$, conductor $Q_D = 4D$, and assume GRH for $L(s, \chi_D)$.
1. **Optimal Positive-Definite Shifted Kernel**: Over all nonzero even positive-definite test functions $\psi = h * \tilde{h}$ supported on $[-2a, 2a]$ ($a = \frac{1}{4}\log(3/2)$) shifted to $u_0 = \log(q^2/\sqrt{6})$,
   $$\sup_{\psi = h * \tilde{h}} \frac{e^{u_0/2} \widehat{\psi}(i/2)}{q \, \psi(0)} = c_{\mathrm{opt}} := \frac{2 \sinh(a)}{6^{1/4}} = 0.12975651\dots,$$
   leaving an irreducible positive-definite gap of $\frac{\log 2}{c_{\mathrm{opt}}} = 5.341907\dots$ when $\log Q_D = (\log 2 - o(1)) q$.
2. **Exact Zero-Prime-Sum Autocorrelation Lower Bound (All Smooth Nonnegative Band-2 Weights)**: For **every** nonzero nonnegative $w \in C_c^\infty((q^2/3, q^2/2))$ with main term $M := \int_{q^2/3}^{q^2/2} w(t)\,dt$ and Mellin transform $H_w(s) := \int_0^\infty w(t) t^{s-1}\,dt$,
   $$\frac{\sum_\rho |H_w(\rho)|}{M} \ge \frac{\sqrt{6}}{\sqrt{\log(3/2)}} \cdot \frac{\log Q_D - C_0}{q}, \qquad C_0 := \log \pi - \psi_\Gamma(1/4) = 5.37218\dots < 5.38.$$
   In particular, whenever $\log Q_D = (\log 2 - o(1)) q$,
   $$\liminf_{q \to \infty} \frac{\sum_\rho |H_w(\rho)|}{M} \ge \frac{\sqrt{6} \log 2}{\sqrt{\log(3/2)}} = 2.66639\dots > 1.$$

### Proof
**(1)** Write $\psi = h * \tilde{h}$ with $\operatorname{supp}(h) \subseteq [-a, a]$. Then $\psi(0) = \|h\|_2^2$ and
$$\widehat{\psi}(i/2) = \int_{-2a}^{2a} e^{v/2} \psi(v)\,dv = \left|\int_{-a}^a e^{v/2} h(v)\,dv\right|^2 \le \|h\|_2^2 \int_{-a}^a e^v\,dv = 2\sinh(a) \, \psi(0)$$
by Cauchy–Schwarz (with equality at $h(v) = e^{v/2} \mathbf{1}_{[-a,a]}(v)$). Multiplying by $e^{u_0/2}/q = 6^{-1/4}$ yields $c_{\mathrm{opt}} = 2\sinh(a)/6^{1/4}$.

**(2)** Set $g(u) := e^{u/2} w(e^u)$, supported in $[\log(q^2/3), \log(q^2/2)]$ of length $L_2 = \log(3/2)$, with Fourier transform $F(\gamma) = \int g(u) e^{i\gamma u}\,du = H_w(1/2 + i\gamma)$ and autocorrelation $k(v) := \int g(u) g(u+v)\,du$. Since $\operatorname{supp}(k) \subseteq [-L_2, L_2] \subset (-\log 2, \log 2)$, **$k(\pm \log m) = 0$ for every integer $m \ge 2$**. Applying Weil's explicit formula to $f(t) = t^{-1/2} k(\log t)$ under GRH gives the exact identity (with **zero prime-power sum**, eliminating the $4\sqrt{n}\log n$ loss of PR #276 §4):
$$\sum_\rho |F(\gamma)|^2 = \log\frac{Q_D}{\pi} \|g\|_2^2 + \frac{1}{2\pi} \int_{\mathbb{R}} |F(\gamma)|^2 \operatorname{Re}\psi_\Gamma\!\left(\frac{1}{4} + \frac{i\gamma}{2}\right) d\gamma.$$
Since $\operatorname{Re}\psi_\Gamma(1/4 + i\gamma/2) \ge \psi_\Gamma(1/4) = -\gamma_E - \frac{\pi}{2} - 3\log 2$, Plancherel's identity yields
$$\sum_\rho |F(\gamma)|^2 \ge (\log Q_D - C_0) \|g\|_2^2.$$
On the other hand, $|F(\gamma)| \le \|g\|_1 \le \sqrt{L_2} \|g\|_2$, and Cauchy–Schwarz on $M = \int_{\log(q^2/3)}^{\log(q^2/2)} g(u) e^{u/2}\,du$ gives the sharp bound
$$M \le \|g\|_2 \sqrt{\int_{\log(q^2/3)}^{\log(q^2/2)} e^u\,du} = \|g\|_2 \sqrt{\frac{q^2}{2} - \frac{q^2}{3}} = \frac{q}{\sqrt{6}} \|g\|_2$$
(sharpening PR #276 §4's $\sqrt{q^2/2} \|g\|_2$ by $\sqrt{3}$). Therefore
$$\sum_\rho |H_w(\rho)| = \sum_\rho |F(\gamma)| \ge \frac{\sum_\rho |F(\gamma)|^2}{\|g\|_1} \ge \frac{\log Q_D - C_0}{\sqrt{L_2}} \|g\|_2 \ge \frac{\sqrt{6}}{\sqrt{L_2}} \cdot \frac{\log Q_D - C_0}{q} \cdot M. \quad \square$$

---

## 5. Theorem 4: Global Square-Hypothesis Synthesis & Unconditional $D > 1$ Forcing

### Statement
1. **Unified Global Constraint System**: Suppose $q \ge 5$ is a prime in the third dyadic quarter with $\operatorname{disc}(F_{q^2}) \in (\mathbb{Q}^\times)^2$, so $R_q = D Y_1^2$ and $R_{q^2} = D Y_2^2$ for a common positive odd squarefree kernel $D = \operatorname{sf}(R_q) = \operatorname{sf}(R_{q^2})$. Then $D$ simultaneously satisfies:
   - every prime $p \mid D$ satisfies $p^u \equiv 1 \pmod{q^2}$ ($u = (q-1)/2^{v_2(q-1)}$) and $\left(\frac{p}{q}\right) = +1$;
   - no prime $p \le q^2$ in Bands 1–6 divides $D$ (and if $q$ is a Fermat or safe prime, every prime $p \mid D$ satisfies $p > q^2$);
   - $D$ divides the reduced harmonic cross-index $C'_{q,q^2}$ of PR #270;
   - for every Band $m \ge 2$ and every prime $p$ in Band $m$ not dividing $\operatorname{Res}(\Phi_q, L_m H_m) \operatorname{Res}(\Phi_{q^2}, L_m H_m)$, $\left(\frac{D}{p}\right) = \left(\frac{\operatorname{Res}(\Phi_q, L_m H_m)}{p}\right) = \left(\frac{\operatorname{Res}(\Phi_{q^2}, L_m H_m)}{p}\right)$.
2. **Unconditional Forcing of $D > 1$ at Local-Square Band-2 Primes ($p = 3$ and $p = 5$)**:
   - Whenever $q \equiv 2 \pmod 3$ and $2 \cdot 3^e \le q^2 < 3^{e+1}$ ($e \ge 1$), $\left(\frac{R_q}{3}\right) = \left(\frac{R_{q^2}}{3}\right) = \left(\frac{q}{3}\right) = -1$ while $\left(\frac{\operatorname{disc}(F_{q^2})}{3}\right) = +1$. Thus $R_q \notin \mathbb{Q}^2$ unconditionally, $D \equiv 2 \pmod 3$, and $D > 1$.
   - Whenever $q \equiv 3 \pmod 4$ and $2 \cdot 5^e \le q^2 < 3 \cdot 5^e$ ($e \ge 1$), $\left(\frac{R_q}{5}\right) = \left(\frac{(2^q+1)/3}{5}\right) = \left(\frac{3}{5}\right) = -1$ while $\left(\frac{\operatorname{disc}(F_{q^2})}{5}\right) = \left(\frac{(2^{q^2}+1)/3}{5}\right) = +1$. Thus $R_q \notin \mathbb{Q}^2$ unconditionally, $\left(\frac{D}{5}\right) = -1$, and $D > 1$.

   On both positive-density families, any hypothetical counterexample $\operatorname{disc}(F_{q^2}) \in \mathbb{Q}^2$ is unconditionally forced to possess a nontrivial Wieferich-splitting collision prime $p \mid D$ with $p^u \equiv 1 \pmod{q^2}$ (and $p > q^2$ whenever $q$ is a Fermat or safe prime).

### Proof
Part (1) combines Theorems 1 and 2 with PR #270 eq. (3) and the Band-$m$ reduction formula. For Part (2):
- At $p = 3$ with $2 \cdot 3^e \le q^2 < 3^{e+1}$, $3^e F_{q^2}(X) \equiv X^{3^e}(1 - X^{3^e}) \pmod 3$, so $3^{e\phi(d)} \operatorname{Res}(\Phi_d, F_{q^2}) \equiv \Phi_d(1)^{3^e} = q^{3^e} \equiv q \pmod 3$ for both $d \in \{q, q^2\}$. Since $q \equiv 2 \pmod 3$, both norms are non-squares in $\mathbb{Q}_3^\times$.
- At $p = 5$ with $2 \cdot 5^e \le q^2 < 3 \cdot 5^e$, Band-2 reduction gives $\left(\frac{R_q}{5}\right) = \left(\frac{(2^q+1)/3}{5}\right)$. Since $\operatorname{ord}_5(2) = 4$ and $q \equiv 3 \pmod 4$, $2^q \equiv 3 \pmod 5$, $(2^q+1)/3 \equiv 4/3 \equiv 3 \pmod 5$, a non-square modulo 5, while $q^2 \equiv 1 \pmod 4$ gives $(2^{q^2}+1)/3 \equiv 1 \pmod 5$. $\square$

---

## 6. Exact Arithmetic Verification, Epistemic Boundary, and Handoff

### Exact Replay
Run:
```bash
python3 Yamamura/Research/check_prime_square_wieferich_support.py
```
Passed in `5.730s` locally (Python / SymPy), and repository unit tests passed (8 tests):
- **Theorem 1**: Verified $q^{2\phi(d)} \operatorname{Res}(\Phi_d, F_{q^2}) \equiv 1 \pmod{q^2}$ for $q \in \{5, 7\}$ directly from exact integer resultants, Wolstenholme $q^2 \mid H_{q-1}$ for $q \in \{5, 7, 11, 13, 17, 19, 23, 29\}$, full factorization of $R_9(9) = 1531 \cdot 113564970051005791$ (both $\equiv \pm 1 \pmod 9$), and non-Wieferich private witness certification $R_q^{\mathrm{nw}} \notin \mathbb{Z}^2$ at Q3 prime squares $q = 5$ ($p = 11$ and $35$-digit prime) and $q = 7$ ($p = 88725463, 38879326207, 48318132997$), plus the $q = 3$ control ($R_3^{\mathrm{nw}}(9) = 1$, confirming the certificate is sufficient rather than necessary).
- **Theorem 2**: Checked all 24 Q3 primes $q < 500$ (including the 7 Fermat/safe primes $q \in \{5, 7, 59, 83, 167, 227, 467\}$), verified zero Band 1–3 candidates for $R_{q^2}$ and zero Band 1–6 collision candidates, verified that only 2 below-degree odd-valuation arithmetic candidates exist in $q < 500$ (`(331, 4483, m=24, B=11)` and `(457, 2069, m=100, B=19)`), and confirmed directly over $\mathbb{F}_p[X]$ that both have $\gcd(H_m/X, X^{q^2}-1) = 1$. Also verified the Band-2 singular witness at $n = 25, p = 11$ ($11 F_{25}(\zeta) \equiv 55 \pmod{121}$).
- **Theorem 3**: Verified $c_{\mathrm{main}} = 0.1296455207$, $c_{\mathrm{opt}} = 0.1297565120$ ($5.3419\times$ gap), zero-prime-sum autocorrelation ratio $2.666394\times$, and $C_0 = 5.372183 < 5.38$.
- **Theorem 4**: Verified exact $p = 3$ Band-2 cancellation at $q = 5$ ($R_5 \equiv R_{25} \equiv 2 \pmod 3$) and Q3 $p = 5$ Band-2 control at $q = 463$ ($2 \cdot 5^7 \le 463^2 < 3 \cdot 5^7$).
- **Repository checks**: `python3 -m unittest discover -s tests` (8 tests, OK) and `python3 scripts/generate_status.py --check` passed. Lean v4.36.0 / `lake` / `elan` absent in this environment; `lake exe cache get` and `python3 scripts/verify.py` were **not run**.

### Remaining Open Mathematical Obligations
1. **Ruling out above-degree Wieferich-splitting collisions ($p > q^2$, $p^u \equiv 1 \pmod{q^2}$)**: Theorems 1–2 eliminate all non-Wieferich collisions and all Band 1–6 collisions (and all $p \le q^2$ collisions for Fermat/safe primes), but do not yet prevent an above-degree Wieferich-splitting prime $p > q^2$ from cancelling all odd valuations of $R_q$ against $R_{q^2}$ (nor do they prove $R_q^{\mathrm{nw}} \notin \mathbb{Z}^2$ universally).
2. **Bypassing the Band-2 spectral barrier (Theorem 3)**: Proving $R_q \notin \mathbb{Q}^2$ or $\operatorname{disc}(F_{q^2}) \notin \mathbb{Q}^2$ universally for all Q3 prime squares requires either signed zero-sum cancellation beyond triangle-inequality bounds, a non-Band-2 / multi-prime global reciprocity obstruction, or a direct proof that $R_q^{\mathrm{nw}} \notin \mathbb{Z}^2$ (or $\operatorname{sf}(R_q) \neq \operatorname{sf}(R_{q^2})$) for all $q$ in Q3.

### Next Commands on a Lean 4.36.0 Checkout
First formalization goals: formalize Theorem 1(1) ($q$-adic Wolstenholme congruence), Theorem 1(2) (Wieferich-splitting support from PR #253's coset-multiplicity bound), and Theorem 2(1)–(2) (Bands 1–3 support exclusion and Bands 1–6 collision immunity).
```bash
python3 Yamamura/Research/check_prime_square_wieferich_support.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

## Lean Wieferich lift input

`Yamamura.Research.WieferichLiftInput` kernel-checks the algebraic core of the Wieferich-splitting support analysis: the ideal `(q)` in `ZMod q²` has square zero, principal units multiply by the first-order addition law `(1+qa)(1+qb) = 1+q(a+b)`, exponentiate linearly `(1+qw)^n = 1+q(nw)`, and every principal unit has order dividing `q` since `(1+qw)^q = 1`. The q-adic Wolstenholme congruence derivation for the actual norms, the full support classification, Bands 1–6 collision immunity, and the spectral barrier analysis remain unformalized.
