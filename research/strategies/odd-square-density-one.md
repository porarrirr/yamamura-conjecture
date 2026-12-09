# Unconditional Density One for Odd-Square Degrees via Band $m = 2$ Variable Primes

## Status and Scope

- **Role**: Mathematical research (exploration; target and `active_route` unchanged); the finite-field band resultant ingredient is Lean verified, while the analytic proof is not.
- **Main theorem (unconditional)**: Asymptotically $100\%$ of odd square degrees $n = s^2$ (natural density $1$, i.e. $o(\sqrt{X})$ exceptions $s^2 \le X$) satisfy $\operatorname{disc}(F_{s^2}) \notin (\mathbb{Q}^\times)^2$. Combined with the published containment $\operatorname{Gal}_{\mathbb{Q}}(F_n) \supseteq A_n$ (Shokri–Shaffaf–Taleb 2019), this establishes Yamamura's conjecture for natural density $1$ of all odd square degrees.
- **Secondary theorem (conditional on GRH)**: Under GRH, all sufficiently large non-square degrees $n \equiv 1 \pmod 4$ satisfy $\operatorname{disc}(F_n) \notin (\mathbb{Q}^\times)^2$ (via Band $m = 1$), and our Band $m = 2$ method eliminates all but $O(\sqrt{X} \exp(-c \sqrt{\log X}))$ odd square degrees $n \le X$.
- **Why this overcomes prior obstructions**:
  - PRs #4–#9 and #14 proved that no *fixed finite set* of primes $S$ can witness all odd square degrees (and 2-adic quarter bands leave $25\%$ of odd squares unresolved).
  - Degree-dependent Band $m = 1$ ($p^e \le n < 2p^e$) yields $\left(\frac{n}{p}\right)$, which is identically $+1$ for all odd squares $n = s^2$ and therefore gives $0\%$ progress on odd squares.
  - Our proof uses **degree-dependent primes in Band $m = 2$** ($2p^e \le n < 3p^e$) together with Goldfeld's Chebyshev/Bombieri–Vinogradov/Brun–Titchmarsh argument, the Chebotarev density theorem in fixed radical extensions $\mathbb{Q}(\zeta_{M_K^2}, 2^{1/\ell_i})$, Weil's character-sum bound on subgroup cosets, and a CRT + union-bound sieve. No unproved conjectures (GRH, Artin, or Schanuel) are required.

---

## 1. Band $m = 2$ Quadratic Character Identity

**Lemma 1 (Band $m = 2$ resultant formula).** The exact finite-field resultant against the displayed two-term polynomial is kernel-checked in `Yamamura.Research.OddSquareBandM2`; coefficient reduction of `p^eF_n` to that polynomial remains unformalized.
Let $n \equiv 1 \pmod 4$ be a positive integer, let $p \ge 5$ be a prime with $p \nmid n$, and let $e \ge 1$ be an integer such that $2p^e \le n < 3p^e$. Let $G_n(X) = \frac{X^n - 1}{X - 1} = \sum_{j=0}^{n-1} X^j$. Then in $\mathbb{Z}_{(p)}$,
$$\operatorname{Res}(G_n, p^e F_n) \equiv \frac{2^n + 1}{3 \cdot 2^{n-1}} \pmod{p}.$$
Consequently, if $p \nmid (2^n + 1)$, then $v_p(\operatorname{disc}(F_n)) = -e(n-1) \equiv 0 \pmod 2$ and
$$\operatorname{disc}(F_n) \in (\mathbb{Q}_p^\times)^2 \iff \left(\frac{3 n (2^n + 1)}{p}\right) = +1.$$
In particular, when $n = s^2$ is an odd square with $p \nmid 3s$, if $\left(\frac{3(2^{s^2} + 1)}{p}\right) = -1$ then $\operatorname{disc}(F_{s^2}) \notin (\mathbb{Q}_p^\times)^2$, hence $\operatorname{disc}(F_{s^2}) \notin (\mathbb{Q}^\times)^2$.

*Proof.*
Since $2p^e \le n < 3p^e$, the only indices $k \in \{1, \dots, n\}$ divisible by $p^e$ are $k = p^e$ and $k = 2p^e$; every other $k \in \{1, \dots, n\}$ has $v_p(k) \le e - 1$. Thus in $\mathbb{Z}_{(p)}[X]$,
$$p^e F_n(X) = p^e + \sum_{k=1}^n \frac{p^e}{k} X^k \equiv X^{p^e} + \frac{1}{2} X^{2p^e} = X^{p^e}\left(1 + \frac{1}{2} X^{p^e}\right) \pmod{p}.$$
Because $G_n(X)$ is monic of degree $n - 1$, $\operatorname{Res}(G_n, A) = \det(M_A)$ where $M_A$ is the multiplication-by-$A$ endomorphism of $\mathbb{Z}_{(p)}[X]/(G_n(X))$; reduction modulo $p$ therefore commutes with $\operatorname{Res}(G_n, \cdot)$ without any degree-drop correction. Over $\overline{\mathbb{F}_p}$, the roots of $G_n$ are the $n - 1$ distinct nontrivial $n$-th roots of unity (as $p \nmid n$). Since $n$ is odd, $\prod_{\theta \neq 1} \theta^{p^e} = ((-1)^{n-1} G_n(0))^{p^e} = 1$. Since $\gcd(p, n) = 1$, $\theta \mapsto \theta^{p^e}$ permutes the nontrivial $n$-th roots of unity, giving
$$\operatorname{Res}(G_n, p^e F_n) \equiv \prod_{\theta^n = 1,\, \theta \neq 1} \left(1 + \frac{1}{2} \theta\right) = \frac{1 - (-1/2)^n}{1 + 1/2} = \frac{2^n + 1}{3 \cdot 2^{n-1}} \pmod{p}.$$
Finally, $\operatorname{disc}(F_n) = (-1)^{\binom{n}{2}} n (p^e)^{-(n-1)} \operatorname{Res}(G_n, p^e F_n)$. Since $n \equiv 1 \pmod 4$, both $\binom{n}{2}$ and $n - 1$ are even, so $(p^e)^{-(n-1)}$ and $2^{n-1}$ are squares in $\mathbb{Q}_p^\times$. When $p \nmid (2^n + 1)$, the $p$-adic unit square class of $\operatorname{disc}(F_n)$ is therefore that of $3 n (2^n + 1)$. $\square$

---

## 2. Unconditional Density One for Odd Squares

**Theorem 1 (Unconditional density one for odd squares).**
$$\lim_{Y \to \infty} \frac{\#\{1 \le s \le Y \text{ odd} : \operatorname{disc}(F_{s^2}) \notin (\mathbb{Q}^\times)^2\}}{\#\{1 \le s \le Y \text{ odd}\}} = 1.$$

### Step 1: Parameter selection
Fix any $\epsilon \in (0, 1)$. Choose an odd integer $L_0 \ge 11$ such that
$$\sum_{\substack{\ell \ge L_0 \\ \ell \text{ prime}}} \frac{1}{2^{(\ell - 1)/2}} < \frac{\epsilon}{4}.$$
Since $\sum_{\ell \ge L_0} \frac{1}{\ell} = \infty$, choose $K \ge 1$ and the first $K$ primes $L_0 \le \ell_1 < \ell_2 < \dots < \ell_K$ such that
$$\prod_{i=1}^K \left(1 - \frac{1}{\ell_i}\right) < \frac{\epsilon}{4}.$$
Set $M_K := \prod_{i=1}^K \ell_i$ and $e := 4K$. Given a large parameter $Y$, set $X := Y^2$, $P := (0.5 X)^{1/e} = 0.5^{1/e} Y^{1/(2K)}$, $c_1 := (0.37 / 0.5)^{1/e} < 1$, and $c_2 := 1$. For every $p \in [c_1 P, c_2 P]$ and every $s \in [Y, 1.05 Y]$, we have $0.37 X \le p^e \le 0.5 X$ and $X \le s^2 \le 1.1025 X < 1.11 X \le 3 p^e$, so $2 p^e \le s^2 < 3 p^e$.

### Step 2: Goldfeld–Chebotarev primes $p_1, \dots, p_K \in [c_1 P, c_2 P]$

**Lemma 2.** For each $i \in \{1, \dots, K\}$, fix $a_i \pmod{M_K^2}$ satisfying $a_i \equiv 1 + \ell_i \pmod{\ell_i^2}$ and $a_i \equiv 2 \pmod{\ell_j^2}$ for all $j \neq i$ (note $\gcd(a_i, M_K^2) = 1$ since $\ell_j \ge 11$). For all sufficiently large $P$ (depending only on $\epsilon$), there exists a prime $p_i \in [c_1 P, c_2 P]$ such that:
1. $p_i \equiv a_i \pmod{M_K^2}$ (so $\ell_i \parallel (p_i - 1)$ and $\ell_j \nmid (p_i - 1)$ for all $j \neq i$),
2. $\ell_i \mid \operatorname{ord}_{p_i}(2)$ (equivalently $2^{(p_i - 1)/\ell_i} \not\equiv 1 \pmod{p_i}$),
3. $Q_i := P^+(p_i - 1) > P^{0.55}$ and $Q_i \mid \operatorname{ord}_{p_i}(2)$.

*Proof.*
By the prime number theorem in arithmetic progressions for the fixed modulus $M_K^2$,
$$\sum_{\substack{p \in [c_1 P, c_2 P] \\ p \equiv a_i \pmod{M_K^2}}} \log(p - 1) = (1 + o(1)) \frac{(c_2 - c_1) P}{\phi(M_K^2)}.$$
Split the prime-power divisors $q^j \mid (p - 1)$:
- Primes $q \mid M_K$ contribute $O\left(\frac{P \log M_K}{\phi(M_K^2) \log P}\right) = o\left(\frac{P}{\phi(M_K^2)}\right)$.
- Prime powers $q^j \le P^{0.49}$ with $\gcd(q, M_K) = 1$: by the Bombieri–Vinogradov theorem (applied to moduli $q^j M_K^2 \le P^{0.495}$), their contribution is $(0.49 + o(1)) \frac{(c_2 - c_1) P}{\phi(M_K^2)}$.
- Prime powers $q^j > P^{0.49}$ with $j \ge 2$ have $q \le \sqrt{P}$ and contribute $O(P^{1 - 0.245} \log P) = o(P)$.
- Primes $q \in (P^{0.49}, P^{0.55}]$: by Montgomery–Vaughan's explicit Brun–Titchmarsh theorem on $[c_1 P, c_2 P]$ for the modulus $q M_K^2$, their contribution is at most
  $$\sum_{P^{0.49} < q \le P^{0.55}} \frac{2(c_2 - c_1) P \log q}{(q - 1) \phi(M_K^2) \log((c_2 - c_1) P / (q M_K^2))} = \left(2 \log\frac{0.51}{0.45} + o(1)\right) \frac{(c_2 - c_1) P}{\phi(M_K^2)},$$
  where $2 \log(0.51 / 0.45) < 0.2504$.

Subtracting, at least $(1 - 0.49 - 0.2504 - o(1)) \frac{(c_2 - c_1) P}{\phi(M_K^2)} \ge 0.25 \frac{(c_2 - c_1) P}{\phi(M_K^2)}$ of the sum comes from primes $p \in [c_1 P, c_2 P]$ with $p \equiv a_i \pmod{M_K^2}$ and $P^+(p - 1) > P^{0.55}$. Dividing by $\log P$ gives at least $0.25 \frac{(c_2 - c_1) P}{\phi(M_K^2) \log P}$ such primes.

Next, consider the fixed Galois extension $L_i = \mathbb{Q}(\zeta_{M_K^2}, 2^{1/\ell_i}) / \mathbb{Q}$. Since $\ell_i$ is an odd prime, $\mathbb{Q}(2^{1/\ell_i})/\mathbb{Q}$ is not Galois (it is real of odd degree $\ell_i$), so $2^{1/\ell_i} \notin \mathbb{Q}(\zeta_{M_K^2})$ and $[L_i : \mathbb{Q}] = \ell_i \phi(M_K^2)$. By the Chebotarev density theorem, the number of primes $p \in [c_1 P, c_2 P]$ with $p \equiv a_i \pmod{M_K^2}$ and $2^{(p-1)/\ell_i} \equiv 1 \pmod{p}$ is
$$\left(\frac{1}{\ell_i} + o(1)\right) \frac{(c_2 - c_1) P}{\phi(M_K^2) \log P} \le 0.092 \frac{(c_2 - c_1) P}{\phi(M_K^2) \log P}$$
(since $\ell_i \ge 11$).

Finally, the number of primes $p \le P$ with $\operatorname{ord}_p(2) \le P^{0.45}$ is at most $\sum_{d \le P^{0.45}} \omega(2^d - 1) \le \sum_{d \le P^{0.45}} d \ll P^{0.90} = o(P / \log P)$. For every remaining prime $p_i$, if $Q_i = P^+(p_i - 1) > P^{0.55}$ did not divide $\operatorname{ord}_{p_i}(2)$, we would have $\operatorname{ord}_{p_i}(2) \mid (p_i - 1)/Q_i < P^{0.45}$, impossible. Thus at least $0.15 \frac{(c_2 - c_1) P}{\phi(M_K^2) \log P} \ge 1$ primes satisfy (1)–(3). $\square$

### Step 3: Weil bound on bad coset elements

Write $\operatorname{ord}_{p_i}(2) = \ell_i Q_i b_i$. Since $\ell_i \parallel (p_i - 1)$ and $Q_i > P^{0.55} > \sqrt{p_i}$, the three factors $\ell_i, Q_i, b_i$ are pairwise coprime. By CRT on $\mathbb{Z}/(\ell_i Q_i b_i)\mathbb{Z}$, writing $s \equiv (t_i, s_{0, Q}, s_{0, b}) \in \mathbb{Z}/\ell_i\mathbb{Z} \times \mathbb{Z}/Q_i\mathbb{Z} \times \mathbb{Z}/b_i\mathbb{Z}$, we have
$$2^{s^2} \equiv u_i(s_{0, b}) \cdot h_i^{s_{0, Q}^2} \cdot g_i^{t_i^2} \pmod{p_i},$$
where $u_i(s_{0, b}) \in \mathbb{F}_{p_i}^\times$, $h_i \in \mathbb{F}_{p_i}^\times$ has order $Q_i$ (generating $H_i = \langle h_i \rangle$), and $g_i \in \mathbb{F}_{p_i}^\times$ has order $\ell_i$.

Let $V_i := \{t^2 \bmod \ell_i : t \in \mathbb{Z}/\ell_i\mathbb{Z}\}$ (of size $d_i = \frac{\ell_i + 1}{2}$), and define
$$B_i := \left\{c \in \mathbb{F}_{p_i}^\times : \left(\frac{3(c g_i^v + 1)}{p_i}\right) \in \{0, +1\} \text{ for all } v \in V_i\right\}.$$

**Lemma 3 (Weil bound on $B_i \cap (u H_i)$).** For every $u \in \mathbb{F}_{p_i}^\times$,
$$|B_i \cap (u H_i)| \le \frac{Q_i}{2^{d_i}} + d_i (\sqrt{p_i} + 1) + 1.$$

*Proof.*
At most $d_i$ elements $c \in \mathbb{F}_{p_i}^\times$ satisfy $c g_i^v + 1 = 0$ for some $v \in V_i$. For every other $c \in B_i \cap (u H_i)$, $\prod_{v \in V_i} \frac{1 + \chi_{p_i}(3(c g_i^v + 1))}{2} = 1$, while this product is $\ge 0$ for all $c \in u H_i$. Expanding over subsets $J \subseteq V_i$:
- $J = \emptyset$ contributes $Q_i / 2^{d_i}$.
- For each nonempty $J \subseteq V_i$, letting $f_J(x) = \prod_{v \in J} (u g_i^v x + 1)$ (squarefree of degree $|J| \le d_i$ with $f_J(0) = 1$), orthogonality on $\mathbb{F}_{p_i}^\times / H_i$ (of index $d = (p_i - 1)/Q_i$) yields
  $$\sum_{x \in H_i} \chi_{p_i}(f_J(x)) = \frac{1}{d} \sum_{\eta : \mathbb{F}_{p_i}^\times / H_i \to \mathbb{C}^\times} \sum_{x \in \mathbb{F}_{p_i}^\times} \eta(x) \chi_{p_i}(f_J(x)).$$
  By Weil's bound for multiplicative character sums (Iwaniec–Kowalski, Theorem 11.23), each inner sum has absolute value at most $|J| \sqrt{p_i} + 1 \le d_i \sqrt{p_i} + 1$. Averaging over the $d$ characters $\eta$ and summing over the $2^{d_i} - 1$ nonempty subsets $J$ gives at most $d_i \sqrt{p_i} + 1$. Adding the at most $d_i$ roots completes the proof. $\square$

### Step 4: CRT + union bound

Let $M_0 := \operatorname{lcm}(2, Q_1 b_1, \dots, Q_K b_K)$ and $M := M_0 M_K$. Since $p_i \equiv a_i \pmod{M_K^2}$ and $Q_i > P^{0.55} > \ell_K$, we have $\gcd(M_0, M_K) = 1$, and $\gcd(2, Q_i \ell_i) = 1$ for every $i$.

For each $i \in \{1, \dots, K\}$ and each fixed odd $s_{0, b} \pmod{\operatorname{lcm}(2, b_i)}$, as $s_{0, Q}$ varies over $\mathbb{Z}/Q_i\mathbb{Z}$, each element $c \in u_i H_i$ is hit by at most $2$ values of $s_{0, Q}$ (as $Q_i$ is an odd prime). By Lemma 3, the fraction of odd $s_0 \in \mathbb{Z}/M_0\mathbb{Z}$ with $c_i(s_0) \in B_i$ is at most
$$\frac{2 |B_i \cap (u_i H_i)|}{Q_i} \le \frac{1}{2^{(\ell_i - 1)/2}} + \frac{2 d_i (\sqrt{p_i} + 2)}{Q_i} = \frac{1}{2^{(\ell_i - 1)/2}} + O_K(P^{-0.05}).$$
By the union bound over $i = 1, \dots, K$, the fraction of odd $s_0 \in \mathbb{Z}/M_0\mathbb{Z}$ that are bad for at least one $i$ is at most $\sum_{i=1}^K 2^{-(\ell_i - 1)/2} + O_K(P^{-0.05}) < \epsilon / 2$ for all sufficiently large $P$.

For every remaining ("good") odd $s_0 \in \mathbb{Z}/M_0\mathbb{Z}$, each $i \in \{1, \dots, K\}$ has at least one residue $t_i \in \mathbb{Z}/\ell_i\mathbb{Z}$ with $\left(\frac{3(2^{s^2}+1)}{p_i}\right) = -1$. By CRT on $\mathbb{Z}/M_K\mathbb{Z} \cong \prod_{i=1}^K \mathbb{Z}/\ell_i\mathbb{Z}$, the fraction of $(t_1, \dots, t_K)$ surviving all $p_1, \dots, p_K$ is at most $\prod_{i=1}^K (1 - 1/\ell_i) < \epsilon / 4$.

Finally, $M \le 2 \prod_{i=1}^K p_i \le 2 P^K \le 2 Y^{1/2} = o(Y)$, and the fraction of $s \in [Y, 1.05 Y]$ divisible by some $p_i$ is $O_K(P^{-1}) = o(1)$. Hence for all sufficiently large $Y$, the fraction of odd $s \in [Y, 1.05 Y]$ with $\operatorname{disc}(F_{s^2}) \in (\mathbb{Q}^\times)^2$ is at most $\epsilon / 2 + \epsilon / 4 + o(1) < \epsilon$. Covering $[1, Y]$ by geometric blocks $[1.05^j, 1.05^{j+1}]$ and letting $\epsilon \to 0$ proves Theorem 1. $\square$

---

## 3. Conditional Quantitative Bound under GRH

Under GRH:
1. **Non-square degrees $n \equiv 1 \pmod 4$**: Band $m = 1$ ($p \in (n/2, n]$) gives $\left(\frac{\operatorname{disc}(F_n)}{p}\right) = \left(\frac{n}{p}\right)$, and GRH for $L(s, \chi_d)$ implies that every sufficiently large non-square $n \equiv 1 \pmod 4$ has a witness prime $p \in (n/2, n]$.
2. **Odd square degrees $n = s^2 \le X$**: Under GRH (Hooley / Erdős–Murty), almost all primes $p \in [c_1 P, c_2 P]$ have $\operatorname{ord}_p(2) \ge P / \log P$, allowing $K = \lfloor c \sqrt{\log X} \rfloor$ and $P = \exp(c' \sqrt{\log X})$ in the 4th-moment Hasse–Weil variant of our argument, yielding at most $O(\sqrt{X} \exp(-c'' \sqrt{\log X}))$ possible odd-square exceptions $n \le X$.

---

## 4. Remaining Obstruction to a Full Proof

Our proof eliminates $100\%$ of odd squares in natural density, leaving a sparse exceptional set of size $o(\sqrt{X})$ (and $O(\sqrt{X} \exp(-c\sqrt{\log X}))$ under GRH). Reaching **zero** exceptions for all $n = s^2$ via Band $m = 2$ alone would require proving that for every large odd square $n = s^2$, there exists a prime $p \in (n/3, n/2]$ with $\left(\frac{3(2^n + 1)}{p}\right) = -1$. Since $D = 3(2^n + 1)$ has $(\log D)^2 \asymp n^2 \gg n/2$, this lies beyond even GRH for a single modulus $D$, and therefore a complete proof of Yamamura's conjecture likely requires either:
1. A new **global** arithmetic/Diophantine obstruction to $y^2 = D_n(1)$ on the hyperelliptic curve $y^2 = \operatorname{disc}(c + \sum_{k=1}^n X^k/k)$, or
2. A uniform multi-band / character-sum breakthrough controlling $\left(\frac{3(2^{s^2} + 1)}{p}\right)$ (and higher $H_m$ bands) over $p \le s^2/2$ for individual $s$.
