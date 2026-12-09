# Power-Degree Large-Sieve Bounds and Band-2 Cyclotomic Collision-Cut Obstructions in the Third Dyadic Quarter

Refs #1 (target/exploration), #96 (factorwise mod-8 classes), #117, #143, #151, #202, #223, #227 (mod-8 dyadic discriminant theorem), #228 (common-cofactor large sieve), #230, #235–#259, especially #252 (explicit Grenié–Molteni GRH), #255 (joint fiber capacities and split-prime obstruction), and #256 (marked-factor collision at $p = 19$).
Primary role: **mathematical research**. Candidate prose proofs and exact arithmetic controls; no changes to `Yamamura/Target.lean`, `Yamamura/Result.lean`, `research/proof_graph.json`, or the active route.

---

## Summary of New Results and Mathematical Delta

Existing work leaves the third dyadic quarter ($b = 6$, $\frac{3}{2} 2^k \le n = s^2 < \frac{7}{4} 2^k$) as the sole open obstruction to Yamamura's conjecture under GRH (#227, #252), with two sharp structural barriers:
- **PR #228's $\sqrt{Y}$ barrier**: The unconditional bound $E(Y) \ll \sqrt{Y} \exp(C \sqrt{\log Y \log\log Y})$ on odd $s \le Y$ gives zero information on any sparse family of density $\le Y^{-1/2}$—in particular, it leaves completely open the extremal large-sieve family of fourth powers $n = u^4$ (count $Y^{1/2}$) and all higher even powers $n = u^{2r}$ ($r \ge 2$).
- **PR #255 / PR #256's cyclotomic cancellation barriers**: For $3 \nmid n$, PR #96 produces zero mod-8 marked factors, so PR #255's abstract empty-support model satisfies all mod-8 and fiber-capacity constraints. Even when $9 \mid n$, PR #256 constructs an infinite hard-quarter family ($n_0 = 3579^2$) where $v_{19}(R_3) = v_{19}(R_9) = 1$ cancels to a local square in $\mathbb{Q}_{19}$ and an unmarked mod-8 product $R_3 R_9 \equiv 1 \pmod 8$.

We prove two new theorems that strictly advance beyond both barriers:

1. **Theorem 1 (Unconditional Power-Degree Exceptional Set Theorem).** For every integer $r \ge 1$ and every odd integer $c \ge 1$ (uniformly for $c \le \exp(c_0 \sqrt{\log Z \log\log Z})$), the number of odd $u \le Z$ such that $\operatorname{disc}(F_{c^2 u^{2r}}) \in (\mathbb{Q}^\times)^2$ satisfies
   $$E_{c, 2r}(Z) \ll_r \sqrt{Z} \exp\big(C_r \sqrt{\log Z \log\log Z}\big),$$
   with the corresponding short-interval bound $\ll_r \sqrt{H} \exp(C_r \sqrt{\log Z \log\log Z})$ on any $J \subset [Z, (1 + \frac{1}{10r})Z]$ of length $H$. In degree terms $n = c^2 u^{2r} \le X$, at most $O_{c, r, \epsilon}(X^{\frac{1}{4r} + \epsilon})$ degrees lack a nonsingular Band-2 witness. For $r = 1, c = 1$ this recovers #228; for every $r \ge 2$ it breaks #228's $X^{1/4}$ barrier and proves density-1 nonsquareness of odd fourth powers $n = u^4$ ($O_\epsilon(X^{1/8+\epsilon})$) and all scaled $2r$-th powers.
2. **Theorem 2 (Factorwise Band-2 Cyclotomic Non-Squareness & Global Collision-Cut Obstruction).**
   - **Elementary mod-8 law (unconditional)**: For every odd $d > 1$, $\Phi_{2d}(2) \equiv 3^{[\mu(d)\ne 0]} \pmod 8$. Hence for any subset $S \subseteq \{1 < d \mid n\}$ containing an odd number of squarefree divisors, $\Phi_S := \prod_{d \in S} \Phi_{2d}(2) \equiv 3 \pmod 8$ is never a square.
   - **Unconditional fixed/slow-growing regime (Theorem 2A)**: By PNT in arithmetic progressions / Siegel–Walfisz, for every fixed subset $S$ (or $\log \Phi_S \le c_A \log\log n$) with an odd number of squarefree divisors, $R_S := \prod_{d \in S} R_d \notin (\mathbb{Q}^\times)^2$ for all sufficiently large odd squares $n = s^2$. In particular, for every sufficiently large $n = s^2$ with $9 \mid n$ (including PR #256's infinite family), $R_3 R_9 \notin (\mathbb{Q}^\times)^2$ (certified by a Band-2 prime $p \in (n/3, n/2]$ with $(\frac{19}{p}) = -1$), so $\{3, 9\}$ can **never** be an isolated cancellation pair.
   - **Explicit GRH regime (Theorem 2B)**: Under the exact explicit GRH hypotheses (`SchoenfeldPsiBound` and `GrenieMolteniQuadBound`) already formalized in PR #252, for every odd square $n = s^2 \ge 300$ and every divisor subset $S$ with an odd number of squarefree divisors satisfying $\log \Phi_S < B_{\mathrm{GRH}}(n) \sim \frac{\pi \sqrt{6}}{3(\sqrt{2}+\sqrt{3})} \frac{\sqrt{n}}{\log n} \approx 0.8153 \frac{\sqrt{n}}{\log n}$, there exists a Band-2 prime $p \in (n/3, n/2]$ with $(\frac{R_S}{p}) = -1$, proving $R_S \notin (\mathbb{Q}^\times)^2$.
   - **Global Collision-Cut Corollary (Corollary 2.1)**: Under GRH and $\operatorname{disc}(F_n) \in (\mathbb{Q}^\times)^2$, no qualifying subset $S$—including every prime-power tower $S_q = \{q, q^2, \dots, q^{2k}\}$ with $q^{2k} \le 0.58 \frac{s}{\log s}$, and the smallest prime factor $R_{q_1}$ of **every** composite odd square $n = s^2$ with $s \ge 1200$—can form a union of connected components in the odd-valuation collision graph. This refutes PR #255's empty-support model for every sufficiently large composite odd square with $3 \nmid n$.

---

## 1. Proof of Theorem 1 (Unconditional Power-Degree Large Sieve)

### 1.1 Local Band-2 bridge
For any odd integer $n = c^2 u^{2r}$ ($c, u \ge 1$ odd, $r \ge 1$) and any prime $p > 3$ with $2p^e \le n < 3p^e$ ($e \ge 1$), the local Band-2 resultant congruence (#151, #228 Section 1) gives
$$\operatorname{Res}(Q_n, p^e F_n) \equiv 2^{-(n-1)} \frac{2^n + 1}{3} \pmod p,$$
regardless of whether $p \mid n$. Since $\operatorname{disc}(F_n) = n p^{-e(n-1)} \operatorname{Res}(Q_n, p^e F_n)$ and both $n = (c u^r)^2$ and $p^{-e(n-1)}$ are rational squares, any prime $p > 3$ in Band 2 with $\chi_p(3(1 + 2^n)) = -1$ certifies $\operatorname{disc}(F_n) \notin (\mathbb{Q}_p^\times)^2$ (hence $\notin (\mathbb{Q}^\times)^2$).

### 1.2 Power-multiplier averaging lemma
Let $p > 3$ be prime, $Q$ an odd prime dividing $\operatorname{ord}_p(2)$ exactly once, $b = \operatorname{ord}_p(2)/Q$, and $2 = g h$ in $\mathbb{F}_p^\times$ with $\operatorname{ord}_p(g) = b$ and $\operatorname{ord}_p(h) = Q$. Assume $Q \nmid c$ and $p > \max(2r, R)$ for an integer $R \ge 1$ with $R < Q$ and $R^{2r} < p$.

Fix any residue $u_0 \pmod b$. For $u \equiv u_0 \pmod b$ and $x = u \bmod Q$, we have
$$2^{c^2 u^{2r}} = w \cdot h_c^{x^{2r}}, \qquad w := g^{c^2 u_0^{2r}} \in \mathbb{F}_p^\times, \qquad h_c := h^{c^2}.$$
Because $Q \nmid c$, $h_c$ has exact order $Q$ in $\mathbb{F}_p^\times$. Put $f(z) := \chi_p(3(1 + w h_c^z))$ for $z \in \mathbb{Z}/Q\mathbb{Z}$ (with $\chi_p(0) = 0$), and define
$$A(z) := \frac{1}{R} \sum_{a=1}^R f(a^{2r} z).$$
For every $a \in \{1, \dots, R\}$, $a \not\equiv 0 \pmod Q$, so $x \mapsto a x$ permutes $\mathbb{F}_Q$. Hence
$$\frac{1}{Q} \sum_{x \bmod Q} f(x^{2r}) = \frac{1}{Q} \sum_{x \bmod Q} A(x^{2r}).$$

For distinct $a, d \in \{1, \dots, R\}$ (say $a < d$), the polynomials $1 + w X^{a^{2r}}$ and $1 + w X^{d^{2r}}$ over $\overline{\mathbb{F}}_p$ are separable (since $p \nmid 2r$ and $p > R \ge d > a \ge 1$), do not vanish at $X = 0$, and have strictly different degrees $a^{2r} < d^{2r}$. Hence their product $(1 + w X^{a^{2r}})(1 + w X^{d^{2r}})$ has at least one simple nonzero root (any root of the higher-degree factor not dividing the lower-degree factor) and is not a constant multiple of a square. Expanding the indicator of $\langle h_c \rangle \le \mathbb{F}_p^\times$ as the average of the $(p-1)/Q$ multiplicative characters trivial on $\langle h_c \rangle$, each twist multiplies the quadratic character by a character that is regular at nonzero roots, leaving exponent $(p-1)/2 \not\equiv 0 \pmod{p-1}$ at that simple nonzero root. The total number of distinct roots including $0$ is at most $a^{2r} + d^{2r} + 1 \le 2 R^{2r} + 1$. By Weil's multiplicative character bound (Lidl–Niederreiter, *Finite Fields*, Theorem 5.41),
$$\left|\sum_{z \bmod Q} f(a^{2r} z) f(d^{2r} z)\right| \le (2 R^{2r} + 1)\sqrt{p} + 1 =: B_{R, r}.$$
Expanding the second moment of $A(z)$ yields
$$\frac{1}{Q} \sum_{z \bmod Q} A(z)^2 \le \frac{1}{R} + \frac{B_{R, r}}{Q}.$$
Every $z \in \mathbb{F}_Q$ has at most $\gcd(2r, Q-1) \le 2r$ solutions $x \in \mathbb{F}_Q$ to $x^{2r} = z$. Pulling back this nonnegative second moment costs at most a factor $2r$, so Cauchy–Schwarz gives
$$\left|\frac{1}{Q} \sum_{x \bmod Q} f(x^{2r})\right| \le \sqrt{\frac{2r}{R} + \frac{2r B_{R, r}}{Q}}.$$
Moreover, $w h_c^{x^{2r}} = -1$ has at most $2r$ solutions $x \in \mathbb{F}_Q$. Thus the fraction of $x \in \mathbb{F}_Q$ with $f(x^{2r}) \ge 0$ (including zeros) is at most
$$\frac{1}{2} + \frac{1}{2}\sqrt{\frac{2r}{R} + \frac{2r B_{R, r}}{Q}} + \frac{2r}{Q}.$$
Taking $R = 32 r$ (so $2r/R = 1/16$), for every $Q > p^{0.55}$ and every $p \ge P_0(r)$ (where $P_0(r)^{0.05} > 64 r (2 (32 r)^{2r} + 2)$), this fraction is at most $2/3$, uniformly in $w$ and in every $c$ with $Q \nmid c$.

### 1.3 Common-cofactor prime selection and arithmetic large sieve
Let $\delta_r := \frac{1}{10r}$, so $(1 + \delta_r)^{2r} \le e^{1/5} < 1.222$. Put $L := \log Z$, $e := \lceil \sqrt{L / \log L} \rceil$, $P := (c^2 Z^{2r} / 2)^{1/e}$, and $\alpha := (0.82)^{1/e}$. For every $p \in I := (\alpha P, P]$ and every $u \in [Z, (1 + \delta_r) Z]$,
$$2 p^e \le c^2 Z^{2r} \le c^2 u^{2r} \le (1 + \delta_r)^{2r} c^2 Z^{2r} < 1.222 c^2 Z^{2r} < 1.23 c^2 Z^{2r} = 3 \alpha^e P^e \le 3 p^e,$$
so every $p \in I$ lies in Band 2 simultaneously for all $u \in [Z, (1 + \delta_r)Z]$.

Because $1 - \alpha \asymp 1/e$ and $e$ is polylogarithmic in $P$ (for $c \le \exp(c_0 \sqrt{L \log L})$, $\log P \asymp_r \sqrt{L \log L}$), the exact Bombieri–Vinogradov + Brun–Titchmarsh + order-exclusion argument of PR #228 Section 3 produces at least $c_1 B$ primes $p \in I$ ($B = (1-\alpha)P / \log P$) having a prime factor $Q > P^{0.55}$ dividing $\operatorname{ord}_p(2)$ exactly once. Since $c \le \exp(c_0 \sqrt{L \log L})$, choosing $c_0$ small enough ensures $Q > P^{0.55} > c$ automatically, so $Q \nmid c$ for every selected prime.

Grouping by $t = (p - 1)/Q < P^{0.45}$ via the harmonic pigeonhole inequality (#228 Section 4) yields a single bin $t$ with $M \ge c_2 W / (e \log^2 P)$ distinct primes $Q \in (P^{0.55}, W]$ ($W = P/t$), all coprime to $2t$ and satisfying $b = \operatorname{ord}_p(2)/Q \mid t$. Fixing each odd residue $u_0 \pmod{2t}$ and writing $u = u_0 + 2t j$ ($j$ in an interval of length $N = \lceil H/(2t) \rceil + 1$), the exceptional set $A_{u_0}$ misses at least $Q/3$ residue classes modulo each of the $M$ primes $Q$. Applying the arithmetic large sieve with $D = \lfloor \sqrt{N} \rfloor$ and $k = \lfloor \log D / \log W \rfloor$ (#228 Section 5) yields $|A_{u_0}| \ll \sqrt{N} \exp(C_r' \sqrt{L \log L})$. Summing over the at most $2t \le 2 P^{0.45}$ odd classes $u_0 \pmod{2t}$ gives
$$E_{c, 2r}(J) \ll_r \sqrt{H} \exp\big(C_r \sqrt{\log Z \log\log Z}\big).$$
Covering $[1, Z]$ by blocks of ratio $1 + \delta_r$ and summing the geometric series proves $E_{c, 2r}(Z) \ll_r \sqrt{Z} \exp(C_r \sqrt{\log Z \log\log Z})$. Setting $Z = (X / c^2)^{1/(2r)}$ gives $O_{c, r, \epsilon}(X^{\frac{1}{4r} + \epsilon})$. $\square$

---

## 2. Proof of Theorem 2 (Band-2 Cyclotomic Non-Squareness & Collision-Cut Obstruction)

Let $n = s^2 \ge 9$ be an odd square, $L_n = \operatorname{lcm}(1, \dots, n)$, $G_n(X) = L_n F_n(X) \in \mathbb{Z}[X]$, and $R_d := \operatorname{Res}(\Phi_d, G_n) > 0$ for each divisor $1 < d \mid n$. Recall that $P_n = \prod_{1 < d \mid n} R_d$ has the same rational squareclass as $\operatorname{disc}(F_n)$ (#151, #227).

### 2.1 Elementary mod-8 law and factorwise Band-2 congruence (unconditional)
**Lemma 2.1.**
1. For every odd integer $d > 1$,
   $$\Phi_{2d}(2) \equiv \begin{cases} 3 \pmod 8 & \text{if } \mu(d) \ne 0 \text{ ($d$ squarefree)}, \\ 1 \pmod 8 & \text{if } \mu(d) = 0 \text{ ($d$ non-squarefree)}. \end{cases}$$
   Consequently, for any nonempty subset $S \subseteq \{1 < d \mid n\}$ containing an **odd** number of squarefree divisors, $\Phi_S := \prod_{d \in S} \Phi_{2d}(2) \equiv 3 \pmod 8$, so its squarefree part $D_S := \operatorname{sf}(\Phi_S)$ satisfies $D_S \equiv 3 \pmod 8$ (in particular $D_S > 1$ and $\Phi_S \notin \mathbb{Z}^2$).
2. For every prime $p \in (n/3, n/2]$, we have $p \ge 5$ and $p \nmid n$. For every divisor $1 < d \mid n$ with $p \nmid \Phi_{2d}(2)$,
   $$p \nmid R_d \qquad \text{and} \qquad \left(\frac{R_d}{p}\right) = \left(\frac{\Phi_{2d}(2)}{p}\right).$$

*Proof.*
(1) Since $d$ is odd, $2^d + 1 = \prod_{e \mid d} \Phi_{2e}(2)$, so by multiplicative Möbius inversion $\Phi_{2d}(2) = \prod_{e \mid d} (2^e + 1)^{\mu(d/e)}$. For every odd $e \ge 3$, $2^e + 1 \equiv 1 \pmod 8$, while for $e = 1$, $2^1 + 1 = 3 \equiv 3 \pmod 8$. Because $3^{-1} \equiv 3 \pmod 8$, we obtain $\Phi_{2d}(2) \equiv 3^{\mu(d)} \pmod 8$, which is $3 \pmod 8$ iff $\mu(d) \ne 0$ and $1 \pmod 8$ iff $\mu(d) = 0$.
(2) Since $n = s^2 \ge 9$, any prime $p \mid n$ satisfies $p \le \sqrt{n} \le n/3$, so $p > n/3$ forces $p \nmid n$ and $p > 3$ (hence $p \ge 5$). Thus $2p \le n < 3p$, $v_p(L_n) = 1$, and $G_n(X) \equiv (L_n/p) H_2(X)^p \pmod p$ where $H_2(X) = X(1 + X/2)$. Because $\Phi_d$ is monic of even degree $\phi(d)$ and $\Phi_d(0) = 1$, $\Phi_d(-2) = \Phi_{2d}(2)$ (as $d > 1$ is odd), multiplicativity of the resultant over $\mathbb{F}_p$ yields
$$R_d \equiv \left(\frac{L_n}{2^p p}\right)^{\phi(d)} \Phi_{2d}(2)^p \pmod p.$$
Since $\phi(d)$ is even, $p$ is odd, and $L_n/(2^p p)$ is a $p$-adic unit, $p \nmid \Phi_{2d}(2)$ implies $p \nmid R_d$ and $(\frac{R_d}{p}) = (\frac{\Phi_{2d}(2)}{p})$. $\square$

### 2.2 Unconditional fixed-subset theorem and bypass of PR #256 (Theorem 2A)
**Theorem 2A (Unconditional).** Let $S$ be any fixed finite set of odd integers $d > 1$ containing an odd number of squarefree integers. Then there exists an effective constant $N_0(S)$ such that for every odd square $n = s^2 \ge N_0(S)$ divisible by $\operatorname{lcm}(S)$, there is a prime $p \in (n/3, n/2]$ with $(\frac{R_S}{p}) = -1$, and hence $R_S := \prod_{d \in S} R_d \notin (\mathbb{Q}^\times)^2$. More generally, by the Siegel–Walfisz theorem, the same holds uniformly for any $S \subseteq \{1 < d \mid n\}$ with $\log \Phi_S \le c_A \log\log n$.

*Proof.* By Lemma 2.1(1), $D_S = \operatorname{sf}(\Phi_S) \equiv 3 \pmod 8$, so $\chi(p) = (\frac{D_S}{p})$ is a nontrivial quadratic Dirichlet character of conductor $4 D_S$. Choose a residue class $a \pmod{4 D_S}$ coprime to $4 D_S$ with $\chi(a) = -1$. By the Prime Number Theorem in arithmetic progressions (for fixed $S$) or Siegel–Walfisz (for $4 D_S \le (\log n)^A$), $\pi(n/2; 4D_S, a) - \pi(n/3; 4D_S, a) \sim \frac{n}{6 \phi(4D_S) \log n} \to \infty$, exceeding the at most $\log \Phi_S / \log(n/3)$ primes in $(n/3, n/2]$ dividing $\Phi_S$. Any remaining prime $p \in (n/3, n/2]$ in this progression satisfies $(\frac{R_S}{p}) = (\frac{D_S}{p}) = -1$ by Lemma 2.1(2). $\square$

**Application to PR #256.** Take $S = \{3, 9\}$. It contains one squarefree element ($3$), and $\Phi_{\{3, 9\}} = \Phi_6(2) \Phi_{18}(2) = 3 \cdot 57 = 171 = 3^2 \cdot 19 \equiv 3 \pmod 8$, so $D_S = 19$. Thus for every sufficiently large odd square $n = s^2$ with $9 \mid n$—including all sufficiently large members of PR #256's infinite $A = 98$ family—$R_3 R_9$ is **never** a rational square. For PR #256's concrete seed $n = 3579^2 = 12{,}809{,}241$, the prime $p = 4{,}269{,}767 \in (n/3, n/2]$ satisfies $(\frac{19}{p}) = -1$, unconditionally certifying $R_3 R_9 \notin (\mathbb{Q}^\times)^2$ despite $v_{19}(R_3) = v_{19}(R_9) = 1$ cancelling to a local square in $\mathbb{Q}_{19}$.

### 2.3 Explicit GRH theorem (Theorem 2B) and Global Collision-Cut Corollary
**Theorem 2B (Conditional on Explicit GRH).** Assume `SchoenfeldPsiBound` (Schoenfeld 1976, Thm. 10: $|\psi(x) - x| \le \frac{1}{8\pi} \sqrt{x} \log^2 x$ for $x \ge 73.2$) and `GrenieMolteniQuadBound` (Grenié–Molteni 2016, Cor. 1.2: $|\psi_K(x) - x| \le \sqrt{x}[(\frac{\log x}{2\pi} + 2)\log \Delta_K + (\frac{\log^2 x}{8\pi} + 2) n_K]$ for $x \ge 100$) for real quadratic fields $K = \mathbb{Q}(\sqrt{D})$ with $D > 1$ squarefree, $D \equiv 3 \pmod 8$ ($\Delta_K = 4D$, $n_K = 2$).

For any odd square $n = s^2 \ge 300$, define the explicit threshold $B_{\mathrm{GRH}}(n) := \frac{n/6 - E_0(n)}{C_0(n)}$, where with $x_1 = n/2$, $x_0 = n/3$:
$$C_0(n) := \sqrt{x_1}\left(\frac{\log x_1}{2\pi} + 2\right) + \sqrt{x_0}\left(\frac{\log x_0}{2\pi} + 2\right) + 2,$$
$$E_0(n) := 2(\log 4)\left(\sqrt{x_1} + (\log_2 x_1) x_1^{1/3}\right) + \frac{1}{4\pi}\left(\sqrt{x_1}\log^2 x_1 + \sqrt{x_0}\log^2 x_0\right) + \sum_{x \in \{x_0, x_1\}} \sqrt{x}\left(\frac{\log^2 x}{4\pi} + 4\right) + (C_0(n) - 2)\log 4.$$
Then for every subset $S \subseteq \{1 < d \mid n\}$ containing an odd number of squarefree divisors with
$$\log \Phi_S < B_{\mathrm{GRH}}(n) \sim \frac{\pi \sqrt{6}}{3(\sqrt{2} + \sqrt{3})} \frac{\sqrt{n}}{\log n} \approx 0.8153 \frac{\sqrt{n}}{\log n},$$
there exists a prime $p \in (n/3, n/2]$ with $p \nmid \Phi_S$ and $(\frac{R_S}{p}) = -1$. In particular, $R_S \notin (\mathbb{Q}^\times)^2$.

*Proof.* Suppose for contradiction that $(\frac{D_S}{p}) = +1$ for every prime $p \in (n/3, n/2]$ with $p \nmid \Phi_S$. Put $K = \mathbb{Q}(\sqrt{D_S})$; since $D_S \equiv 3 \pmod 8$, $\Delta_K = 4 D_S \le 4 \Phi_S$ and $n_K = 2$. Every prime $p \in (n/3, n/2]$ not dividing $\Phi_S$ splits in $K$ and contributes $2 \log p$ to $\psi_K(n/2) - \psi_K(n/3)$, while the primes dividing $\Phi_S$ satisfy $\sum_{p \mid \Phi_S} \log p \le \log \Phi_S$. Hence
$$\psi_K(n/2) - \psi_K(n/3) \ge 2\big(\theta(n/2) - \theta(n/3)\big) - 2 \log \Phi_S.$$
Combining the elementary Chebyshev prime-power bound $(\psi(x_1) - \psi(x_0)) - (\theta(x_1) - \theta(x_0)) < (\log 4)(\sqrt{x_1} + (\log_2 x_1) x_1^{1/3})$ with `SchoenfeldPsiBound` on $2(\psi(x_1) - \psi(x_0))$ and `GrenieMolteniQuadBound` on $\psi_K(x_1) - \psi_K(x_0)$ gives $n/6 - E_0(n) \le C_0(n) \log \Phi_S$, contradicting $\log \Phi_S < B_{\mathrm{GRH}}(n)$. $\square$

**Corollary 2.1 (Global Collision-Cut Theorem & Refutation of PR #255's Empty-Support Model).** Assume the GRH hypotheses of Theorem 2B and suppose $\operatorname{disc}(F_n) \in (\mathbb{Q}^\times)^2$ for an odd square $n = s^2 \ge 300$. Define the odd-valuation collision graph $\mathcal{G}_n$ on vertex set $\{1 < d \mid n\}$ by placing an edge between $d, d'$ whenever some prime $p$ has both $v_p(R_d)$ and $v_p(R_{d'})$ odd. Then:
1. No subset $S \subseteq \{1 < d \mid n\}$ containing an odd number of squarefree divisors with $\log \Phi_S < B_{\mathrm{GRH}}(n)$ can be a union of connected components of $\mathcal{G}_n$: at least one prime $p$ must have $\sum_{d \in S} v_p(R_d)$ odd and $\sum_{d \notin S} v_p(R_d)$ odd.
2. For every prime $q \mid s$ with $q^{2k} \parallel n$ and $q^{2k} \log 2 < B_{\mathrm{GRH}}(n)$ (asymptotically $q^{2k} \le 0.588 \frac{s}{\log s}$), the **entire $q$-power tower** $S_q = \{q, q^2, \dots, q^{2k}\}$ has $\Phi_{S_q} = (2^{q^{2k}}+1)/3 \equiv 3 \pmod 8$ and therefore cannot be isolated in $\mathcal{G}_n$: it must collide with a mixed-prime divisor $d$ divisible by another prime $r \mid s$ ($r \ne q$).
3. For **every composite odd** $s \ge 1200$ (including all $3 \nmid s$), its smallest prime factor $q_1 \le \sqrt{s}$ satisfies $\log \Phi_{2 q_1}(2) < \sqrt{s} \log 2 < B_{\mathrm{GRH}}(s^2)$, so $R_{q_1} \notin (\mathbb{Q}^\times)^2$. This rules out the empty-support model of PR #255 Section 5 for all composite odd squares $n = s^2 \ge 1200^2$.

---

## 3. Distinction Between Proved Results, Computational Evidence, and Open Obligations

| Item | Status | Basis / Exact Scope |
| --- | --- | --- |
| Theorem 1 ($E_{c,2r}(Z) \ll_r \sqrt{Z} \exp(C_r \sqrt{\log Z \log\log Z})$) | **Mathematical proof candidate (unconditional)** | Weil bound (Lidl–Niederreiter Thm 5.41), Bombieri–Vinogradov, Brun–Titchmarsh, arithmetic large sieve, Band-2 bridge (#151/#228) |
| Lemma 2.1 ($\Phi_{2d}(2) \bmod 8$ & Band-2 factorwise congruence) | **Mathematical proof candidate (unconditional)** | Elementary Möbius inversion & resultant multiplicativity over $\mathbb{F}_p$ |
| Theorem 2A (fixed/$O(\log\log n)$ subset non-squareness, PR #256 $\{3,9\}$ bypass) | **Mathematical proof candidate (unconditional)** | Lemma 2.1 + PNT in APs / Siegel–Walfisz |
| Theorem 2B & Corollary 2.1 ($\sqrt{n}/\log n$ collision-cut theorem) | **Mathematical proof candidate (conditional on GRH)** | Lemma 2.1 + `SchoenfeldPsiBound` + `GrenieMolteniQuadBound` (same GRH interface as PR #252) |
| Exact finite controls (`check_power_degree_and_cyclotomic_cuts.py`) | **Computational evidence (PASS)** | 24 Weil/pullback configs ($r=2,3$; $c=1,3$), 99 mod-8 checks ($d \le 199$), 19 full-resultant cross-checks ($n=25,49,81$), PR #256 seed $p=4269767$, 20 hard-quarter $9 \mid n$ witnesses, $3 \nmid n$ tower checks ($s=115, 3595$) |
| Pointwise $\operatorname{disc}(F_{s^2}) \notin \mathbb{Q}^2$ for all $b = 6$ odd squares | **Open** | See Section 4 below |

---

## 4. Remaining Mathematical Obligations Toward a Complete Proof

This work does **not** prove pointwise non-squareness for all third-dyadic-quarter odd squares. The exact remaining gaps are now sharpened to two concrete obligations:

1. **Prime squares $n = q^2$ ($q$ odd prime in $b = 6$)**: Here $P_{q^2} = R_q R_{q^2}$ has only two factors. By Theorem 2B, $\log \Phi_{2q}(2) \approx q \log 2 = (\log 2)\sqrt{n}$ exceeds $B_{\mathrm{GRH}}(n) \approx 0.8153 \frac{\sqrt{n}}{\log n}$ by a single factor of $\log n$. Removing this $\log n$ gap (or proving $R_q \notin \mathbb{Q}^2$ by another means) would still leave the possibility of a shared odd-valuation prime $p \mid \gcd(R_q, R_{q^2})$ with $p^{q-1} \equiv 1 \pmod{q^2}$ and odd $\operatorname{ord}_q(p)$ (#253/#255), so resolving prime squares requires either ruling out $\gcd(R_q, R_{q^2})$ parity cancellation or finding a direct non-Band-2 / multi-band witness.
2. **Large-conductor layer for composite $s$**: Corollary 2.1 forces every small prime tower $S_q$ ($q^{2k} \le 0.588 s/\log s$) to collide with the large-conductor layer $\{d \mid n : \log \Phi_{2d}(2) \ge B_{\mathrm{GRH}}(n)\}$, ruling out empty support and isolated small-tower components. Closing the global contradiction still requires excluding split-prime ($p \equiv 1 \pmod n$) cancellations between small-conductor factors and large-conductor factors (the residual split-prime barrier of #255 Section 5).

---

## 5. Verification and Handoff

- **Standalone exact arithmetic checker**:
  ```
  python3 Yamamura/Research/check_power_degree_and_cyclotomic_cuts.py
  ```
  Passed in `0.268 s`, peak RSS `74568 KiB` (Python 3.11.2, SymPy 1.13.3).
- **Repository unit tests**:
  ```
  python3 -m unittest discover -s tests
  ```
  Passed (`8 tests in 0.003s`, OK).
- **Lean 4.36.0**: now contains `Yamamura.Research.PowerDegreeCyclotomicCuts`, with kernel-reduced representative mod-8 cyclotomic rows, the exact `{3,9}` auxiliary product factorization, hard-quarter/Band-2 witness scale data, the negative Euler certificate `(19/4269767)=-1`, and replay dimensions. The full mod-8 cyclotomic law, factorwise resultant congruence, power-degree sieve, GRH threshold theorem, and collision-cut corollary remain unformalized. Local verification: PASS exact Python/SymPy checker (24 Weil/pullback configs, 99 mod-8 conductors, 19 resultant cross-checks, PR256 bypass and tower cuts); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No `proof_graph.json` links are promoted.
- **First formalization obligations** (for an agent with Lean v4.36.0):
  1. Formalize Lemma 2.1(1) (`phi_two_mul_eval_two_mod_eight`) and Lemma 2.1(2) (`legendre_res_phi_band_two`) connecting directly to `Yamamura/Research/DiscriminantNonsquare.lean` (#151) and `DyadicDiscriminantMod8.lean` (#227).
  2. Reuse `SchoenfeldPsiBound` and `GrenieMolteniQuadBound` from `Yamamura/Research/EffectiveGrhNonsquare.lean` (#252) (extending the discriminant branch from $d \equiv 1 \pmod 4$, $\Delta_K = d$ to $D \equiv 3 \pmod 8$, $\Delta_K = 4D$) to kernel-check Theorem 2B (`band_two_factorwise_nonsquare_of_grh_bounds`).
  3. Formalize the $2r$-th power multiplier pullback identity extending #228's `SinglePrivateOrderSieve.lean`.
- **Next commands to run in a Lean environment**:
  ```
  python3 Yamamura/Research/check_power_degree_and_cyclotomic_cuts.py
  lake exe cache get
  python3 -m unittest discover -s tests
  python3 scripts/verify.py
  ```
