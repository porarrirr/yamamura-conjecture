# Smooth GRH Band-2 Explicit Formula, Universal Low-Conductor Cyclotomic Non-Squareness, and Global Collision Escape for Odd Squares

- **Issue & Node**: Refs #1 (`target`, exploration); scope comment [issuecomment-7543372999](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7543372999).
- **Related PRs**: #117, #143, #151, #178, #182, #202, #223, #227, #228, #235, #248, #250, #252, #253, #254, #255, #256, #258.
- **Role**: Mathematical research (with standalone Lean 4.36 proof candidate `Yamamura/Research/SmoothGrhCyclotomicEscape.lean` and deterministic Python verification script `Yamamura/Research/check_smooth_grh_cyclotomic_escape.py`).
- **Status**: Prose mathematical proofs of Theorems 1–3 complete; all numerical constants, exact resultant congruences, collision-immunity checks, and Band-2 prime-sum comparisons verified in Python (`mpmath` + `SymPy`). Lean 4.36 verification was **not run** locally (Lean/Lake/Elan absent in this environment); no changes to `Yamamura/Target.lean`, `research/proof_graph.json`, or `STATUS.md`.

---

## 1. Motivation and Exact Mathematical Delta

By PR #117, #143, #178, #223, #227, #250, #252, and #258, the remaining open core of Yamamura's conjecture is proving $\operatorname{disc}(F_{s^2}) \notin (\mathbb{Q}^\times)^2$ for odd roots $s > 6001$ whose square $n = s^2$ lies in the third dyadic quarter ($b = 6$, i.e., $\frac{3}{2} 2^k \le s^2 < \frac{7}{4} 2^k$).

Two concrete barriers govern the existing literature:
1. **Logarithmic loss in the GRH Band-2 conductor criterion (PR #182)**: Using the sharp-cutoff explicit formula for $\psi(x, \chi)$, PR #182 proved that under GRH a Band-2 witness exists in $(n/3, n/2]$ whenever the squarefree conductor $Q$ of $3(2^n+1)$ satisfies $\log Q < c \sqrt{n}/\log n$ ($c < 0.815284$). Because of the $\log n$ denominator, this criterion is $o(s)$ and cannot even reach fixed-fraction cyclotomic blocks of size $\Theta(s)$.
2. **Local-square cancellation of marked cyclotomic factors (PR #256)**: PR #256 exhibited an infinite third-dyadic-quarter family (seeded by $n = 3579^2$, $p = 19$, Band $m = 5$) where $v_{19}(R_3(n)) = v_{19}(R_9(n)) = 1$ and the $19$-adic unit of $R_3 R_9$ is $4 \in (\mathbb{F}_{19}^\times)^2$. This refutes any naive deduction that an odd valuation in a single marked cyclotomic factor $R_d(n)$ forces $\operatorname{disc}(F_n) \notin \mathbb{Q}^2$.

This note proves three strictly stronger structural theorems that remove both bottlenecks simultaneously:
- **Theorem 1 (Optimal Smooth Weil Explicit Formula under RH + Dirichlet GRH)**: Using the positive-definite triangle test function $\psi(v) = (2a - |v|)_+$ with $a = \frac{1}{4}\log(3/2)$, whose support $[-2a, 2a] \subset (-\log 2, \log 2)$ makes the prime sum at $u = 0$ vanish identically, the archimedean $\Gamma'/\Gamma$ integral cancels identically between $\zeta(s)$ and $L(s, \chi_D)$ for every even primitive real character $\chi_D$. Under RH for $\zeta(s)$ and GRH for $L(s, \chi_D)$ (both formalized in Lean 4.36 in PR #258), a nonsingular Band-2 prime $p \in (s^2/3, s^2/2)$ with $\chi_D(p) = -1$ exists whenever
  $$\log Q_D < c_{\mathrm{main}} \, s - C_{\mathrm{abs}} - \text{(explicit } O(1) \text{ singular/prime-power terms)},$$
  where $c_{\mathrm{main}} = \frac{16 \sinh^2(a/2)}{2a \cdot 6^{1/4}} = 0.12964552\dots$ and $C_{\mathrm{abs}} < 0.712$. This eliminates the $\log n$ loss of PR #182 completely and achieves a **linear** threshold in $s = \sqrt{n}$.
- **Theorem 2 (Universal GRH Non-Squareness of Low-Conductor Cyclotomic Blocks)**: Applying Theorem 1 to the cyclotomic block $R_{\le m}(s^2) := \operatorname{Res}(F_{s^2}, G_m) = \prod_{d \mid m,\, d > 1} R_d(s^2)$ for any odd divisor $m \mid s^2$ ($m \ge 3$), together with the elementary mod-8 identity $(2^m + 1)/3 \equiv 3 \pmod 8$ and Band-2 cyclotomic reduction, proves under RH + Dirichlet GRH that for **every** odd $s \ge 101$ and **every** odd divisor $m \mid s^2$ with
  $$3 \le m \le 0.186 \, s - 3.5$$
  (which includes the smallest prime factor $q_1 \mid s$ for **every** composite odd $s \ge 101$, and every $m \le 1119$ at PR #250's cutoff $s = 6001$), there exists a nonsingular Band-2 prime $p \in (s^2/3, s^2/2)$ with $\left(\frac{R_{\le m}(s^2)}{p}\right) = -1$, so $R_{\le m}(s^2) \notin (\mathbb{Q}^\times)^2$. More generally, the same holds for any nonempty subset $\mathcal{D} \subseteq \{d \mid s^2 : d > 1\}$ with $\sum_{d \in \mathcal{D}} \phi(d) \le 0.186 \, s - O(|\mathcal{D}|)$ containing an odd number of squarefree divisors (since $\Phi_{2d}(2) \equiv 3^{\mu(d)^2} \pmod 8$).
- **Theorem 3 (Global Collision-Escape Theorem & Band-2 Collision Immunity)**: Under RH + Dirichlet GRH, if $\operatorname{disc}(F_{s^2}) \in (\mathbb{Q}^\times)^2$ for an odd $s \ge 101$, then **no** connected component $C$ of the odd-valuation parity-collision graph on $\{R_d(s^2) : d \mid s^2, d > 1\}$ can contain a divisor block $\mathcal{D}_m$ ($3 \le m \le 0.186 \, s - 3.5$) without escaping to the high-conductor complement $\{d \mid s^2 : d \nmid m\}$. In particular, for every composite odd $s \ge 101$ (including all $9 \mid s^2$ degrees such as PR #256's $s = 3579$), local cancellation inside $\{R_3, R_9\}$ can never close off a component. Moreover, **no unramified Band-1 or Band-2 prime $p \le s^2$** can ever mediate a collision between distinct cyclotomic factors $R_{d_1}(s^2)$ and $R_{d_2}(s^2)$.

We do **not** claim a complete proof of Yamamura's conjecture. Section 6 isolates the two exact remaining mathematical obligations: (1) excluding high-conductor split-prime collisions ($p > s^2$, $p \equiv 1 \pmod{s^2}$) for composite $s$, and (2) closing the exact $5.346\times$ GRH constant gap and Wieferich-lifting collisions for prime squares $n = q^2$.

---

## 2. Algebraic Preliminaries: Band-2 Cyclotomic Reduction and Mod-8 Non-Squareness

For any odd integer $n = s^2 \ge 25$, write $F_n(X) = 1 + \sum_{k=1}^n X^k/k$ and $G_n(X) = F_n'(X) = (X^n - 1)/(X - 1) = \prod_{d \mid n,\, d > 1} \Phi_d(X)$. Define the actual cyclotomic norm
$$R_d(n) := \operatorname{Res}(F_n, \Phi_d) = N_{\mathbb{Q}(\zeta_d)/\mathbb{Q}}(F_n(\zeta_d)) \in \mathbb{Q}_{>0}$$
(positive by Eneström–Kakeya and complex-conjugate root pairing, as formalized in PR #151), and for any nonempty subset $\mathcal{D} \subseteq \{d \mid n : d > 1\}$,
$$R_{\mathcal{D}}(n) := \prod_{d \in \mathcal{D}} R_d(n), \qquad M_{\mathcal{D}} := \prod_{d \in \mathcal{D}} \Phi_{2d}(2) \in \mathbb{Z}_{>0}.$$
For any odd divisor $m \mid n$ with $m \ge 3$, write $\mathcal{D}_m := \{d \mid m : d > 1\}$ and $R_{\le m}(n) := R_{\mathcal{D}_m}(n) = \operatorname{Res}(F_n, G_m)$.

### Lemma 2.1 (Band-2 Cyclotomic Reduction)
Let $s \ge 5$ be odd, $n = s^2$, $d \mid n$ with $d > 1$, and $p$ be any odd prime satisfying $p \nmid n$ and $2 p^e \le n < 3 p^e$ for some $e \ge 1$ (in particular, any prime $p \in (s^2/3, s^2/2)$ automatically satisfies $p > s^2/3 > s$, so $p \nmid n$ and $e = 1$). Then:
1. $p^{\phi(d)} R_d(n) \in \mathbb{Z}_p$ satisfies
   $$p^{e \phi(d)} R_d(n) \equiv \left(2^{-\phi(d)} \Phi_{2d}(2)\right)^{p^e} \pmod{p \mathbb{Z}_p}.$$
2. Whenever $p \nmid \Phi_{2d}(2)$, we have $v_p(R_d(n)) = -e \phi(d) \equiv 0 \pmod 2$ and
   $$\left(\frac{R_d(n)}{p}\right) = \left(\frac{\Phi_{2d}(2)}{p}\right).$$
3. Consequently, for any nonempty $\mathcal{D} \subseteq \{d \mid n : d > 1\}$ and any prime $p \in (s^2/3, s^2/2)$ with $p \nmid M_{\mathcal{D}}$,
   $$\left(\frac{R_{\mathcal{D}}(n)}{p}\right) = \left(\frac{M_{\mathcal{D}}}{p}\right).$$

**Proof.** Since $2 p^e \le n < 3 p^e$, the denominators $1, \dots, n$ have maximum $p$-adic valuation $e$, attained precisely at $k = p^e$ and $k = 2 p^e$. Thus $p^e F_n(X) \in \mathbb{Z}_p[X]$ and
$$p^e F_n(X) \equiv X^{p^e} + \frac{1}{2} X^{2 p^e} = \left(X + \frac{1}{2} X^2\right)^{p^e} \pmod{p \mathbb{Z}_p[X]}.$$
Because $\Phi_d(X) \in \mathbb{Z}[X]$ is monic of degree $\phi(d)$ and $p \nmid d$, the resultant $\operatorname{Res}(p^e F_n, \Phi_d) = p^{e \phi(d)} R_d(n)$ reduces modulo $p$ to
$$\operatorname{Res}\left(X \left(1 + \frac{1}{2} X\right), \Phi_d\right)^{p^e} = \Phi_d(0)^{p^e} \cdot \left(2^{-\phi(d)} \Phi_d(-2)\right)^{p^e}.$$
Since $d > 1$ is odd, $\phi(d)$ is even, $\Phi_d(0) = 1$, and the primitive $2d$-th roots of unity are $\{-\zeta : \Phi_d(\zeta) = 0\}$, giving $\Phi_d(-X) = (-1)^{\phi(d)} \Phi_{2d}(X) = \Phi_{2d}(X)$, hence $\Phi_d(-2) = \Phi_{2d}(2)$. Since $\phi(d)$ is even and $p^e$ is odd, $p^{e\phi(d)}$ and $2^{-p^e \phi(d)}$ are squares in $\mathbb{Q}_p^\times$, and the $p^e$-th power preserves the Legendre symbol whenever $p \nmid \Phi_{2d}(2)$. Multiplying over $d \in \mathcal{D}$ yields (3). $\square$

### Lemma 2.2 (Band-2 Collision Immunity)
Let $s \ge 5$ be odd, $n = s^2$, and $p$ be any odd prime with $p \nmid n$ lying in Band $m = 1$ or Band $m = 2$ (i.e., $p^e \le n < 3 p^e$). Then:
1. If $p$ is in Band $m = 1$, $p$ divides the numerator of $p^{e\phi(d)} R_d(n)$ for **no** divisor $d \mid n$, $d > 1$.
2. If $p$ is in Band $m = 2$, then $p \mid p^{e\phi(d)} R_d(n)$ if and only if $p \mid \Phi_{2d}(2)$, if and only if $\operatorname{ord}_p(2) = 2d$. In particular, $p$ can divide $p^{e\phi(d)} R_d(n)$ for **at most one** divisor $d \mid n$, $d > 1$.

**Proof.** In Band $m = 1$, $p^e F_n(X) \equiv X^{p^e} \pmod p$, whose resultant with $\Phi_d$ is $\Phi_d(0)^{p^e} = 1 \not\equiv 0 \pmod p$. In Band $m = 2$, by Lemma 2.1(1), $p \mid p^{e\phi(d)} R_d(n) \iff p \mid \Phi_{2d}(2)$. Because $p \nmid 2d$, the cyclotomic polynomial $\Phi_{2d}(X)$ is separable modulo $p$ and its roots in $\overline{\mathbb{F}}_p^\times$ are precisely the elements of exact multiplicative order $2d$. Thus $p \mid \Phi_{2d}(2) \iff \operatorname{ord}_p(2) = 2d$. Since $\operatorname{ord}_p(2)$ is unique, at most one $d \mid n$ satisfies this equality. $\square$

### Lemma 2.3 (Mod-8 Non-Squareness and Height Bound for $\Phi_{2d}(2)$)
1. For every odd integer $d > 1$,
   $$\Phi_{2d}(2) \equiv \begin{cases} 3 \pmod 8 & \text{if } d \text{ is squarefree } (\mu(d) \neq 0), \\ 1 \pmod 8 & \text{if } d \text{ is not squarefree } (\mu(d) = 0). \end{cases}$$
2. For every odd integer $m \ge 3$, $M_{\mathcal{D}_m} = \prod_{d \mid m,\, d > 1} \Phi_{2d}(2) = \frac{2^m + 1}{3} \equiv 3 \pmod 8$, so $M_{\mathcal{D}_m} \notin \mathbb{Z}^2$ and its squarefree part $D_{\mathcal{D}_m} = \operatorname{sf}(M_{\mathcal{D}_m})$ satisfies $D_{\mathcal{D}_m} \equiv 3 \pmod 8$ ($D_{\mathcal{D}_m} \ge 3$).
3. More generally, any subset $\mathcal{D} \subseteq \{d \mid n : d > 1\}$ containing an odd number of squarefree integers satisfies $M_{\mathcal{D}} \equiv 3 \pmod 8$, hence $D_{\mathcal{D}} = \operatorname{sf}(M_{\mathcal{D}}) \ge 3$.
4. For every odd $d > 1$, $\log \Phi_{2d}(2) < (\log 2)\phi(d) + 0.573$ (and for divisor blocks $\mathcal{D}_m$, $\log M_{\mathcal{D}_m} = \log\frac{2^m+1}{3} < m \log 2 - 0.973$ for all $m \ge 3$).

**Proof.** By Möbius inversion on $2^d + 1 = \prod_{k \mid d} \Phi_{2k}(2)$ (with $\Phi_2(2) = 3$), we have $\Phi_{2d}(2) = \prod_{k \mid d} (2^k + 1)^{\mu(d/k)}$. For $k = 1$, $2^1 + 1 = 3$; for every odd $k \ge 3$, $2^k + 1 \equiv 1 \pmod 8$. Hence $\Phi_{2d}(2) \equiv 3^{\mu(d)} \pmod 8$. Since $3^{-1} \equiv 3 \pmod 8$, we obtain $3^{\mu(d)} \equiv 3 \pmod 8$ when $\mu(d) = \pm 1$ and $1 \pmod 8$ when $\mu(d) = 0$. Part (2) follows immediately from $2^m + 1 \equiv 1 \pmod 8$ for $m \ge 3$, so $(2^m + 1)/3 \equiv 3^{-1} \equiv 3 \pmod 8$. Part (3) is immediate from (1). For (4),
$$\log \Phi_{2d}(2) - (\log 2)\phi(d) = \sum_{k \mid d} \mu(d/k) \log(1 + 2^{-k}) \le \sum_{\substack{k \ge 1 \\ k \text{ odd}}} \log(1 + 2^{-k}) < \log(3/2) + \sum_{j=1}^\infty 2^{-(2j+1)} = \log(3/2) + \frac{1}{6} < 0.573. \quad \square$$

---

## 3. Theorem 1: Optimal Smooth Weil Explicit Formula for Band-2 Characters under RH + Dirichlet GRH

Let $s \ge 49$ be odd, $x = s^2$, $\Delta := \log(3/2)$, $a := \Delta/4 = \frac{1}{4}\log(3/2) \approx 0.10136628$, and $u_0 := \frac{1}{2}(\log(x/3) + \log(x/2)) = \log(s^2 / \sqrt{6})$. Define the even, nonnegative, positive-definite triangle kernel
$$\psi(v) := \max(0,\, 2a - |v|) = (\mathbf{1}_{[-a, a]} * \mathbf{1}_{[-a, a]})(v),$$
supported on $[-2a, 2a] = [-\Delta/2, \Delta/2]$, and its shifted symmetric companion
$$g(u) := \psi(u - u_0) + \psi(-u - u_0),$$
supported on $[-u_0 - 2a, -u_0 + 2a] \cup [u_0 - 2a, u_0 + 2a]$. Note that $u_0 - 2a = \log(x/3) > 0$, so the two supports of $g$ are disjoint and $g(0) = 0$. Their Fourier transforms $\widehat{f}(\gamma) := \int_{-\infty}^\infty f(u) e^{i \gamma u}\,du$ are
$$\widehat{\psi}(\gamma) = \left(\frac{2 \sin(a \gamma)}{\gamma}\right)^2 \ge 0, \qquad \widehat{g}(\gamma) = 2 \cos(\gamma u_0) \widehat{\psi}(\gamma),$$
and at the poles $s = 1, 0$ ($\gamma = \pm i/2$):
$$\widehat{\psi}(\pm i/2) = 16 \sinh^2(a/2), \qquad \widehat{g}(\pm i/2) = (e^{u_0/2} + e^{-u_0/2}) \cdot 16 \sinh^2(a/2).$$

### Crucial Observation (Zero-Prime-Sum Identity & Archimedean Cancellation)
1. Because $2a = \frac{1}{2}\log(3/2) \approx 0.20273 < \log 2 \approx 0.69315$, **every integer $n \ge 2$ satisfies $\psi(\pm \log n) = 0$**. Thus the prime sum in Weil's explicit formula for $\psi$ vanishes identically!
2. Let $M \ge 3$ be any odd integer with squarefree part $D = \operatorname{sf}(M) > 1$. Since $D > 0$, the primitive real Dirichlet character $\chi_D(n) = \left(\frac{D}{n}\right)$ is **even** ($\chi_D(-1) = +1$) of conductor $Q_D = D$ (if $D \equiv 1 \pmod 4$) or $Q_D = 4D$ (if $D \equiv 3 \pmod 4$). Because $\chi_D$ is even, $L(s, \chi_D)$ has the **exact same** archimedean Gamma factor $\Gamma(s/2)$ as $\zeta(s)$.

### Theorem 1 (Smooth GRH Band-2 Witness Criterion)
Assume the Riemann Hypothesis for $\zeta(s)$ (`RiemannZetaZerosOnLine` in PR #258) and GRH for $L(s, \chi_D)$ (`PrimitiveDirichletLZerosOnLine` in PR #258). Let
$$c_{\mathrm{main}} := \frac{16 \sinh^2(a/2)}{2a \cdot 6^{1/4}} = 0.1296455207\dots, \qquad C_{\Gamma} := \frac{1}{\pi (2a)} \int_0^\infty \widehat{\psi}(\gamma) \operatorname{Re}\frac{\Gamma'}{\Gamma}\left(\frac{1}{4} + \frac{i\gamma}{2}\right) d\gamma \in [1.2523, 1.2978],$$
$$C_\zeta := \frac{32 \sinh^2(a/2)}{2a} - \log \pi + C_\Gamma \le 0.5588, \qquad C_{\mathrm{abs}} := C_\zeta + C_\Gamma - \log \pi \le 0.7118,$$
and
$$E_{\ge 3}(s) := \frac{2 \sqrt{3} \log(s^2/2)}{s} \sum_{k=3}^{\lfloor \log_2(s^2/2) \rfloor} \frac{(s^2/2)^{1/k} - (s^2/3)^{1/k} + 1}{k}.$$
If $s \ge 49$ is odd and
$$\log Q_D + C_{\mathrm{abs}} + \frac{\sqrt{3} \log M}{s} + \frac{\sqrt{3} \log Q_D}{s} \cdot \frac{\log(s/\sqrt{2})}{\log(s/\sqrt{3})} + E_{\ge 3}(s) < c_{\mathrm{main}} \cdot s,$$
then there exists a prime $p \in (s^2/3, s^2/2)$ with $p \nmid M$ and $\chi_D(p) = -1$.

**Proof.** Apply Weil's explicit formula (valid for $\psi$ and $g$ since both are compactly supported, continuous, piecewise $C^\infty$, and have $\widehat{\psi}(\gamma) = O((1 + |\gamma|)^{-2}) \in L^1(\mathbb{R})$) to $\zeta(s)$ and $L(s, \chi_D)$:

1. **At $\psi$ (exact zero-sum identities)**: Since $\psi(\pm \log n) = 0$ for all $n \ge 2$, and under RH/GRH every nontrivial zero has $\rho = \frac{1}{2} + i\gamma$ with $\gamma \in \mathbb{R}$ and $\widehat{\psi}(\gamma) \ge 0$:
   $$\sum_{\rho_\zeta} \widehat{\psi}(\gamma) = 32 \sinh^2(a/2) - (2a)\log\pi + (2a) C_\Gamma = (2a) C_\zeta,$$
   $$\sum_{\rho_\chi} \widehat{\psi}(\gamma) = (2a)\log\frac{Q_D}{\pi} + (2a) C_\Gamma.$$
   (No zero-counting formula $N(T, \chi)$ is needed; both identities are exact.)

2. **At $g$ (difference formula with exact archimedean cancellation)**: Since $g(0) = 0$, $g(\log n) + g(-\log n) = 2 \psi(\log n - u_0)$ for $n \ge 2$, and $\zeta(s)$ and $L(s, \chi_D)$ share the exact same Gamma factor $\Gamma(s/2)$, subtracting Weil's explicit formula for $L(s, \chi_D)$ from that for $\zeta(s)$ cancels the $\Gamma'/\Gamma$ integral identically:
   $$2 \sum_{n \in (x/3, x/2)} \frac{\Lambda(n)(1 - \chi_D(n))}{\sqrt{n}} \psi(\log n - u_0) = \widehat{g}(i/2) + \widehat{g}(-i/2) - \sum_{\rho_\zeta} \widehat{g}(\gamma) + \sum_{\rho_\chi} \widehat{g}(\gamma).$$
   Dividing by $2 \psi(0) = 4a$, using $\widehat{g}(i/2) + \widehat{g}(-i/2) > 2 e^{u_0/2} \cdot 16 \sinh^2(a/2)$ (where $e^{u_0/2} = s / 6^{1/4}$), and applying $|\widehat{g}(\gamma)| = 2|\cos(\gamma u_0)| \widehat{\psi}(\gamma) \le 2 \widehat{\psi}(\gamma)$ together with step 1:
   $$\frac{1}{2a} \sum_{n \in (x/3, x/2)} \frac{\Lambda(n)(1 - \chi_D(n))}{\sqrt{n}} \psi(\log n - u_0) > c_{\mathrm{main}} \cdot s - C_\zeta - \left(\log\frac{Q_D}{\pi} + C_\Gamma\right) = c_{\mathrm{main}} \cdot s - \log Q_D - C_{\mathrm{abs}}.$$

3. **Upper bound on the LHS assuming no nonsingular witness exists**: Suppose for contradiction that every prime $p \in (x/3, x/2)$ with $p \nmid M$ satisfies $\chi_D(p) = +1$, hence $1 - \chi_D(p) = 0$. Then the only nonzero terms on the LHS are:
   - **Singular primes $p \in (x/3, x/2)$ with $p \mid M$**: If $v_p(M) = 1$ then $p \mid Q_D$, so $\chi_D(p) = 0$ and $1 - \chi_D(p) = 1 = v_p(M)$; if $v_p(M) \ge 2$ then $1 - \chi_D(p) \le 2 \le v_p(M)$. Thus $1 - \chi_D(p) \le v_p(M)$ for all $p \mid M$. Since $\sqrt{p} > s/\sqrt{3}$ and $\psi(\log p - u_0) \le 2a$, their total contribution is at most
     $$\frac{\sqrt{3}}{s} \sum_{p \mid M} v_p(M) \log p = \frac{\sqrt{3} \log M}{s}.$$
   - **Squares of primes $n = p^2 \in (x/3, x/2)$**: If $p \nmid Q_D$ then $\chi_D(p^2) = 1$, so $1 - \chi_D(p^2) = 0$. If $p \mid Q_D$, then $p \in (s/\sqrt{3}, s/\sqrt{2})$; there are at most $\frac{\log Q_D}{\log(s/\sqrt{3})}$ such primes, each contributing at most $\frac{\log(s/\sqrt{2})}{s/\sqrt{3}}$, for a total of at most $\frac{\sqrt{3} \log Q_D}{s} \cdot \frac{\log(s/\sqrt{2})}{\log(s/\sqrt{3})}$.
   - **Higher prime powers $n = p^k \in (x/3, x/2)$, $k \ge 3$**: Using $1 - \chi_D(p^k) \le 2$, $\sqrt{p^k} > s/\sqrt{3}$, $\log p \le \frac{1}{k}\log(s^2/2)$, and counting integers in $((s^2/3)^{1/k}, (s^2/2)^{1/k})$, their total contribution is at most $E_{\ge 3}(s)$.

   Comparing the lower bound from step 2 with the upper bound from step 3 contradicts the hypothesis. Therefore a prime $p \in (s^2/3, s^2/2)$ with $p \nmid M$ and $\chi_D(p) = -1$ must exist. $\square$

### Remark (Strict Improvement over PR #182)
Applied to $M = (2^{s^2} + 1)/3$, Theorem 1 implies under RH + Dirichlet GRH that $\operatorname{disc}(F_{s^2}) \notin \mathbb{Q}^2$ whenever $\log Q(\operatorname{sf}(3(2^{s^2}+1))) < 0.1296 \, s - O(1)$ (removing the $\log n$ denominator of PR #182's $0.815 \sqrt{n}/\log n$ bound).

---

## 4. Theorem 2: Universal GRH Non-Squareness of Low-Conductor Cyclotomic Blocks

### Theorem 2 (Low-Conductor Cyclotomic Blocks and Odd-Squarefree Subsets)
Assume RH for $\zeta(s)$ and GRH for real primitive Dirichlet $L$-functions.
1. **(Universal Divisor-Block Non-Squareness)**: For every odd $s \ge 101$ and every odd divisor $m \mid s^2$ satisfying
   $$3 \le m \le 0.186 \, s - 3.5$$
   (and for $s \ge 6001$, every $3 \le m \le 0.1866 \, s - 2$), there exists a nonsingular Band-2 prime $p \in (s^2/3, s^2/2)$ with $p \nmid (2^m + 1)/3$ such that
   $$\left(\frac{R_{\le m}(s^2)}{p}\right) = \left(\frac{3(2^m + 1)}{p}\right) = -1.$$
   In particular, $R_{\le m}(s^2) = \operatorname{Res}(F_{s^2}, G_m) \notin (\mathbb{Q}^\times)^2$.
2. **(Every Composite Odd Root $s \ge 101$)**: For every composite odd $s \ge 101$, its smallest prime factor $q_1 \mid s$ satisfies $3 \le q_1 \le \sqrt{s} \le 0.186 \, s - 3.5$, so $R_{q_1}(s^2) = R_{\le q_1}(s^2) \notin (\mathbb{Q}^\times)^2$.
3. **(General Odd-Squarefree Subsets)**: For any odd $s \ge 101$ and any nonempty subset $\mathcal{D} \subseteq \{d \mid s^2 : d > 1\}$ containing an odd number of squarefree divisors, if
   $$(\log 2) \sum_{d \in \mathcal{D}} \phi(d) + 0.573 |\mathcal{D}| + \log 4 < c_{\mathrm{main}} \, s - C_{\mathrm{abs}} - E_{\ge 3}(s) - \frac{2\sqrt{3}(\log 2 \sum_{d \in \mathcal{D}} \phi(d) + 0.573|\mathcal{D}| + \log 4)}{s} \frac{\log(s/\sqrt{2})}{\log(s/\sqrt{3})},$$
   then $R_{\mathcal{D}}(s^2) = \prod_{d \in \mathcal{D}} R_d(s^2) \notin (\mathbb{Q}^\times)^2$.

**Proof.** For (1), take $M = M_{\mathcal{D}_m} = (2^m + 1)/3$. By Lemma 2.3(2), $D = \operatorname{sf}(M) \equiv 3 \pmod 8$, so $D \ge 3$ and $Q_D = 4D \le \frac{4}{3}(2^m + 1)$, giving $\log Q_D \le m \log 2 + \log(4/3) + 2^{-3} < m \log 2 + 0.413$ and $\log M < m \log 2 - 0.973$. Direct substitution into Theorem 1 (verified in `check_smooth_grh_cyclotomic_escape.py` for $s \ge 101$, where $E_{\ge 3}(s) \le 0.804$ and $m_{\max}(101) > 15.55 > 0.186(101) - 3.5 = 15.286$) yields a prime $p \in (s^2/3, s^2/2)$ with $p \nmid M$ and $\chi_D(p) = -1$. By Lemma 2.1(3), $\left(\frac{R_{\le m}(s^2)}{p}\right) = \chi_D(p) = -1$, so $R_{\le m}(s^2) \notin (\mathbb{Q}^\times)^2$. Part (2) follows because $\sqrt{s} \le 0.186 \, s - 3.5$ for all $s \ge 63$ (at $s = 101$, $\sqrt{101} \approx 10.05 < 15.28$). Part (3) follows identically from Lemma 2.3(3)–(4) and Theorem 1. $\square$

---

## 5. Theorem 3: Global Collision-Escape Theorem (Bypassing PR #256)

For an odd square $n = s^2$, define the **odd-valuation parity-collision graph** $\mathcal{G}(n)$ on vertex set $\{d \mid n : d > 1\}$ by placing an edge between distinct $d_1, d_2$ whenever there exists a prime $p$ dividing both the numerator of $L_n^{\phi(d_1)} R_{d_1}(n)$ and the numerator of $L_n^{\phi(d_2)} R_{d_2}(n)$ (where $L_n = \operatorname{lcm}(1, \dots, n)$; since $\phi(d)$ is even, $v_p(L_n^{\phi(d)} R_d(n)) \equiv v_p(R_d(n)) \pmod 2$).

### Theorem 3 (Global Collision Escape)
Assume RH for $\zeta(s)$ and GRH for real primitive Dirichlet $L$-functions. Suppose $s \ge 101$ is odd and $\operatorname{disc}(F_{s^2}) \in (\mathbb{Q}^\times)^2$. Then:
1. For **every** odd divisor $m \mid s^2$ with $3 \le m \le 0.186 \, s - 3.5$, the divisor block $\mathcal{D}_m = \{d \mid m : d > 1\}$ **cannot** be a union of connected components of $\mathcal{G}(s^2)$: there must exist at least one prime $p$ such that
   $$v_p(R_{\le m}(s^2)) \equiv 1 \pmod 2 \quad \text{and} \quad v_p\!\left(\prod_{d \mid s^2,\, d \nmid m} R_d(s^2)\right) \equiv 1 \pmod 2.$$
2. **Band-2 Collision Immunity**: No unramified prime $p \le s^2$ in Band $m = 1$ or Band $m = 2$ can serve as such a mediating prime $p$. Every mediating prime $p$ must either:
   - be ramified ($p \mid s$), or
   - lie in Band $k \ge 3$ ($p \le s^2/3$, $p \nmid s$) with $\operatorname{ord}_{d_1}(p) + \operatorname{ord}_{d_2}(p) \le k - 1$ for some $d_1 \mid m$, $d_2 \nmid m$ (and satisfying the weighted incomplete-band bounds of PR #254/#255), or
   - satisfy $p > s^2$ and divide both $R_{d_1}(s^2)$ and $R_{d_2}(s^2)$ (subject to the coset-compression capacity bounds of PR #253/#254).
3. **Structural Bypass of PR #256**: For every odd $s \ge 101$ with $3 \mid s$ (including PR #256's local-square family seeded at $s = 3579$, where $R_3$ and $R_9$ cancel at $p = 19$ with unit $4$), taking $m = 9$ (since $9 \le 0.186 \, s - 3.5$ for all $s \ge 68$) forces $R_3(s^2) R_9(s^2) = R_{\le 9}(s^2) \notin (\mathbb{Q}^\times)^2$. Thus internal cancellation inside $\{3, 9\}$ can never isolate $\{3, 9\}$ from the high-conductor complement. (Indeed, for fixed $m = 9$, $Q_{\mathcal{D}_9} = 76$, so $R_{\le 9}(s^2) \notin (\mathbb{Q}^\times)^2$ holds unconditionally for all sufficiently large $s$ by PNT in APs mod $76$, and under GRH explicitly for all $s \ge 68$.)

**Proof.** Since $\operatorname{disc}(F_{s^2}) = s^2 \prod_{d \mid s^2,\, d > 1} R_d(s^2) \in (\mathbb{Q}^\times)^2$, we have $R_{\le m}(s^2) \cdot \prod_{d \nmid m} R_d(s^2) \in (\mathbb{Q}^\times)^2$. By Theorem 2(1), $R_{\le m}(s^2) \notin (\mathbb{Q}^\times)^2$, so there exists at least one prime $p$ with $v_p(R_{\le m}(s^2))$ odd. Since the total valuation of the product is even, $v_p(\prod_{d \nmid m} R_d(s^2))$ must also be odd. Hence $p$ divides both $L_n^{\phi(d_1)} R_{d_1}(s^2)$ and $L_n^{\phi(d_2)} R_{d_2}(s^2)$ for some $d_1 \mid m$ ($d_1 > 1$) and $d_2 \nmid m$, creating an edge in $\mathcal{G}(s^2)$ leaving $\mathcal{D}_m$. Part (2) follows directly from Lemma 2.2 (Band-1/2 collision immunity) and PR #253/#254. Part (3) is the specialization $m = 9$. $\square$

---

## 6. Strict Epistemic Boundary and Remaining Open Obligations

We strictly distinguish:
- **Proved conditional theorems (prose, verified computationally)**: Theorems 1, 2, and 3 hold under `RiemannZetaZerosOnLine` and `PrimitiveDirichletLZerosOnLine` (both formally proved in Lean 4.36 in PR #258). Lemmas 2.1, 2.2, and 2.3 are unconditional.
- **Formalization obligations**: Connecting `Yamamura/Research/SmoothGrhCyclotomicEscape.lean` to PR #258 requires formalizing Weil's explicit formula for $\zeta(s)$ and even primitive Dirichlet $L$-functions $L(s, \chi)$ on the triangle kernel $\psi(v) = (2a - |v|)_+$ in Lean 4.36, plus the Band-2 cyclotomic reduction lemma (Lemma 2.1, extending PR #151/#202 from $G_n$ to $\Phi_d$).
- **Exact remaining mathematical obligations to finish the third dyadic quarter ($b = 6$)**:
  1. **Obligation 1 (Composite $s$: High-Conductor Collision Exclusion)**: Theorem 3 reduces any hypothetical composite square counterexample $n = s^2$ ($s \ge 101$) to the existence of an odd-valuation prime collision between every low-conductor block $R_{\le m}(s^2)$ ($3 \le m \le 0.186 \, s - 3.5$) and its complement $\prod_{d \nmid m} R_d(s^2)$. As PR #255 showed, abstract CRT/Dirichlet constraints alone do not forbid split primes $p > s^2$ with $p \equiv 1 \pmod{s^2}$ mediating such collisions; ruling them out requires exploiting the actual algebraic values of $F_{s^2}(\zeta_d)$ or a non-cyclotomic witness mechanism.
  2. **Obligation 2 (Prime Squares $n = q^2$: The $5.346\times$ GRH Constant Gap)**: When $s = q$ is prime, the only proper cyclotomic factor is $R_q(q^2)$ with $\log Q_q \le (\log 2) q + O(1)$. Our optimal Band-2 smooth explicit formula reaches $c_{\mathrm{main}} q \approx 0.129645 \, q$, leaving an exact constant-factor gap of $\frac{\log 2}{c_{\mathrm{main}}} \approx 5.346$ (unless $3(2^q + 1)$ has an unexpectedly huge square factor). Moreover, even if $R_q(q^2) \notin (\mathbb{Q}^\times)^2$ is established, ruling out a Wieferich-lifting collision $p > q^2$ with $q^2 \mid (p^{\operatorname{ord}_q(p)} - 1)$ (PR #253) between $R_q(q^2)$ and $R_{q^2}(q^2)$ remains open.

---

## 7. Reproducible Verification

Run the standalone Python checker:
```bash
python3 Yamamura/Research/check_smooth_grh_cyclotomic_escape.py
```
When Lean v4.36.0 is available, run:
```bash
lake exe cache get
lake env lean Yamamura/Research/SmoothGrhCyclotomicEscape.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```
