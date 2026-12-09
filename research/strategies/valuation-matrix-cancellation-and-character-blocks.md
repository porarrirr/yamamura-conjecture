# $\mathbb{F}_2$ Valuation-Matrix Cancellation, Wieferich-Depth Filtration, and Character-Block Obstructions for Odd Composite Square Degrees

- **Role**: mathematical research, #1 (`target/exploration`)
- **Scope**: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544772282
- **Branch**: `research/valuation-matrix-cancellation-character-blocks`
- **Status**: candidate prose proof + exact Python/SymPy verifier (`Yamamura/Research/check_valuation_matrix_cancellation.py`). No changes to `Yamamura/Target.lean`, `research/proof_graph.json`, or `STATUS.md`.
- **Related PRs reviewed and credited**: #231 (unconditional unit projection & 6 singular pairs), #234, #235, #238, #239 (complementary gcd isolation), #247, #251, #253 (coset-compression support budget), #254, #255 (joint fiber capacity & abstract split-prime CRT model), #256 (Band-5 actual odd-valuation cancellation in $b=6$), #260 (character-filtered cut & $n = 3249, 9q^{2a}$ probe), #283 (smooth Weil RH+GRH escape & Band-1/2 collision immunity), #284 (low prime-power $\mathbb{F}_2$-rank independence), #288, #289, #290.

---

## 1. Setup and Notation

For an odd integer $n > 1$, let
$$F_n(X) = 1 + \sum_{k=1}^{n} \frac{X^k}{k}, \qquad H_n(X) = F_n(X) - 1 = \sum_{k=1}^{n} \frac{X^k}{k}, \qquad L_n = \operatorname{lcm}(1, 2, \dots, n), \qquad A_n(X) = L_n F_n(X) \in \mathbb{Z}[X].$$
Let $D(n) = \{d \mid n : d > 1\}$ be the set of nontrivial divisors of $n$, and for each $d \in D(n)$ define the actual cyclotomic norm factor
$$R_d(n) := \operatorname{Res}(\Phi_d(X), A_n(X)) = N_{\mathbb{Q}(\zeta_d)/\mathbb{Q}}(A_n(\zeta_d)).$$
Because $n$ is odd, the roots of $\Phi_d$ come in complex conjugate pairs and $A_n(X) \equiv X^{2^k} \pmod{2}$ (where $2^k \le n < 2^{k+1}$), so every $R_d(n)$ is a strictly positive odd integer. By the discriminant-resultant identity (cf. #151, #260),
$$\operatorname{disc}(F_n) = n L_n^{1-n} \prod_{d \in D(n)} R_d(n).$$
When $n = s^2$ is an odd square, $n$ and $L_n^{1-n}$ are rational squares, so the square class of $\operatorname{disc}(F_n)$ in $\mathbb{Q}^\times / (\mathbb{Q}^\times)^2$ is
$$[P_n] = \left[\prod_{d \in D(n)} R_d(n)\right].$$
Write $b(n) := \lfloor n / 2^{k-2} \rfloor \in \{4, 5, 6, 7\}$ for the **dyadic quarter** of $n$ (where $2^k \le n < 2^{k+1}$). The remaining hard cases for odd composite squares lie in the **3rd binary quartile** $b(n) = 6$, i.e. $\frac{3}{2} 2^k \le n < \frac{7}{4} 2^k$.

### The $\mathbb{F}_2$ Valuation Matrix and Bipartite Cancellation Graph

Define the $\mathbb{F}_2$ **valuation matrix** $M(n)$ with rows indexed by primes $p \in \mathcal{P}$ and columns indexed by $d \in D(n)$:
$$M(n)_{p, d} := v_p(R_d(n)) \bmod 2 \in \mathbb{F}_2.$$
Equivalently, $M(n)$ is the biadjacency matrix of the **prime-factor bipartite cancellation graph** $G(n) = (\mathcal{P}, D(n), E(n))$ where $(p, d) \in E(n) \iff v_p(R_d(n)) \equiv 1 \pmod 2$.

Under the **contradiction hypothesis** $\operatorname{disc}(F_n) \in (\mathbb{Q}^\times)^2$, we have
$$M(n)\,\mathbf{1}_{D(n)} = \mathbf{0} \quad \text{in } \mathbb{F}_2^{\mathcal{P}}, \tag{$\star$}$$
meaning every row $r_p$ of $M(n)$ has even Hamming weight $\operatorname{wt}(r_p) \in 2\mathbb{Z}_{\ge 0}$. Because PR #256 proved that individual odd-valuation cancellations ($\operatorname{wt}(r_p) \ge 2$ even) do occur infinitely often in $b(n) = 6$ (e.g., at $p = 19$ in Band 5 for $R_3, R_9$), we do **not** assume local cancellation is forbidden. Instead, we determine what $(\star)$ forces globally on the matrix $M(n)$ and derive an unconditional contradiction on a positive-density two-parameter infinite family in $b = 6$.

---

## 2. Theorem 1: $\mathbb{F}_2$ Cut-Rank, Bipartite Incidence Lower Bounds, and Sharpness

Let $D(n) = S \sqcup H$ be any partition of the divisor set into a selected block $S$ (e.g., PR #284's low prime-power block) and its complement $H = D(n) \setminus S$. Let $M_S$ denote the submatrix of $M(n)$ on columns $S$, and partition the rows of $M(n)$ that have nonzero projection onto $S$ into:
- $P_{\mathrm{int}}(S) := \{p \in \mathcal{P} : r_p|_S \neq \mathbf{0},\; r_p|_H = \mathbf{0}\}$ (internal cancellation primes supported solely on $S$),
- $P_{\mathrm{cross}}(S) := \{p \in \mathcal{P} : r_p|_S \neq \mathbf{0},\; r_p|_H \neq \mathbf{0}\}$ (crossing primes bridging $S$ and $H$),
- $P_{\mathrm{odd}}(S) := \{p \in P_{\mathrm{cross}}(S) : \operatorname{wt}(r_p|_S) \equiv 1 \pmod 2\}$, $P_{\mathrm{even}}(S) := P_{\mathrm{cross}}(S) \setminus P_{\mathrm{odd}}(S)$.

Set $\rho_{\mathrm{int}}(S) := \operatorname{rank}_{\mathbb{F}_2}(M_{P_{\mathrm{int}}(S), S})$, $\rho_{\mathrm{cross}}(S) := \operatorname{rank}_{\mathbb{F}_2}(M_{P_{\mathrm{cross}}(S), S})$, and $H_{\mathrm{act}}(S) := \{h \in H : \exists p \in P_{\mathrm{cross}}(S),\, M_{p,h} = 1\}$.

### Theorem 1
Suppose $(\star)$ holds and $\operatorname{rank}_{\mathbb{F}_2}(M_S) = |S|$. Then:
1. **(Collision & Band-1/2 Exclusion)** Every prime $p \in P_{\mathrm{int}}(S) \cup P_{\mathrm{cross}}(S)$ has even weight $\operatorname{wt}(r_p) \ge 2$ (a genuine collision prime dividing at least two distinct $R_d$). By PR #283 Lemma 2.2, no unramified Band-1 or Band-2 prime $p \le n$ lies in $P_{\mathrm{int}}(S) \cup P_{\mathrm{cross}}(S)$. Moreover,
   $$|P_{\mathrm{int}}(S)| + |P_{\mathrm{cross}}(S)| \ge |S|.$$
2. **(Cut-Rank & Crossing-Prime Lower Bound)** We have $\rho_{\mathrm{int}}(S) \le |S| - 1$,
   $$|P_{\mathrm{cross}}(S)| \ge \rho_{\mathrm{cross}}(S) \ge |S| - \rho_{\mathrm{int}}(S) \ge 1, \qquad \text{and} \qquad P_{\mathrm{odd}}(S) \neq \emptyset.$$
   In particular, if no internal odd-valuation cancellations occur inside $S$ ($\rho_{\mathrm{int}}(S) = 0$), then $|P_{\mathrm{cross}}(S)| \ge |S|$.
3. **(Bipartite Incidence Lower Bound)** The rows in $P_{\mathrm{int}}(S) \cup P_{\mathrm{cross}}(S)$ contribute at least $2|S|$ edges to the bipartite cancellation graph $G(n)$.
4. **(Sharpness)** For every $k = |S| \ge 2$ and any singleton $H = \{h\}$, there exists a $k \times (k+1)$ binary matrix $M$ satisfying $M\mathbf{1}_{S \cup H} = \mathbf{0}$ and $\operatorname{rank}_{\mathbb{F}_2}(M_S) = k$ that achieves $\rho_{\mathrm{int}}(S) = k - 1$, $|P_{\mathrm{cross}}(S)| = |P_{\mathrm{odd}}(S)| = 1$, $|H_{\mathrm{act}}(S)| = 1$, and exact edge count $2k$.

### Proof
1. If $p \in P_{\mathrm{int}}(S) \cup P_{\mathrm{cross}}(S)$, then $r_p \neq \mathbf{0}$ and $(\star)$ gives $\operatorname{wt}(r_p) \equiv 0 \pmod 2$, so $\operatorname{wt}(r_p) \ge 2$. Unramified Band-1/2 primes $p \le n$ cannot divide two distinct $R_d$ by PR #283 Lemma 2.2. Since all nonzero rows of $M_S$ lie in $P_{\mathrm{int}}(S) \cup P_{\mathrm{cross}}(S)$, the number of such rows is at least $\operatorname{rank}_{\mathbb{F}_2}(M_S) = |S|$.
2. For every $p \in P_{\mathrm{int}}(S)$, $r_p|_H = \mathbf{0}$, so $\operatorname{wt}(r_p|_S) = \operatorname{wt}(r_p) \equiv 0 \pmod 2$. Hence every row of $M_{P_{\mathrm{int}}(S), S}$ lies in the even-weight hyperplane $W_{\mathrm{even}} = \{v \in \mathbb{F}_2^S : v \cdot \mathbf{1}_S = 0\}$, which has $\dim_{\mathbb{F}_2}(W_{\mathrm{even}}) = |S| - 1$. Thus $\rho_{\mathrm{int}}(S) \le |S| - 1$. By subadditivity of matrix rank,
   $$|S| = \operatorname{rank}_{\mathbb{F}_2}(M_S) \le \rho_{\mathrm{int}}(S) + \rho_{\mathrm{cross}}(S) \le \rho_{\mathrm{int}}(S) + |P_{\mathrm{cross}}(S)|,$$
   giving $|P_{\mathrm{cross}}(S)| \ge \rho_{\mathrm{cross}}(S) \ge |S| - \rho_{\mathrm{int}}(S) \ge 1$. Furthermore, since $\operatorname{rank}_{\mathbb{F}_2}(M_S) = |S|$, $\ker(M_S) = \{\mathbf{0}\}$, so $M_S \mathbf{1}_S \neq \mathbf{0}$. Any coordinate $p$ where $(M_S \mathbf{1}_S)_p = 1$ has $\operatorname{wt}(r_p|_S) \equiv 1 \pmod 2$, so $p \in P_{\mathrm{odd}}(S) \neq \emptyset$.
3. Each of the $\ge |S|$ rows in $P_{\mathrm{int}}(S) \cup P_{\mathrm{cross}}(S)$ has $\operatorname{wt}(r_p) \ge 2$, yielding $\ge 2|S|$ edges in $G(n)$.
4. Let $S = \{1, \dots, k\}$, $H = \{h\}$, and define the $k$ rows $e_1 + e_2, e_2 + e_3, \dots, e_{k-1} + e_k$ (internal, weight $2$, spanning $W_{\mathrm{even}}$ of rank $k - 1$) and $e_k + e_h$ (crossing, weight $2$, in $P_{\mathrm{odd}}(S)$). Then $M\mathbf{1}_{S \cup H} = \mathbf{0}$, $\operatorname{rank}_{\mathbb{F}_2}(M_S) = k$, $|P_{\mathrm{cross}}(S)| = |P_{\mathrm{odd}}(S)| = |H_{\mathrm{act}}(S)| = 1$, and the total edge count is $2k$. $\square$

### Structural Consequence
Part 4 establishes an exact algebraic limitation: **full column rank on $S$ (PR #284) cannot by itself force $|P_{\mathrm{cross}}(S)| \ge 2$ or $|H_{\mathrm{act}}(S)| \ge 2$** without either (i) upper-bounding internal cancellation rank $\rho_{\mathrm{int}}(S)$ (which PR #256 shows can be nonzero), or (ii) imposing arithmetic/support/character filters on the rows of $M(n)$. Theorems 2 and 3 provide those exact arithmetic filters.

---

## 3. Theorem 2: Wieferich-Depth Block-Triangular Filtration on Prime-Power Towers $n = q^{2a}$

Let $n = q^{2a}$ where $q$ is an odd prime and $a \ge 2$, so $D(n) = \{q, q^2, \dots, q^{2a}\}$ and $s = q^a$. For any odd prime $p \neq q$, define
$$B(p) := \operatorname{ord}_q(p) \mid (q - 1), \qquad w(p) := v_q\!\left(p^{B(p)} - 1\right) \ge 1,$$
the **Wieferich depth** of $p$ at $q$ ($w(p) = 1$ for non-Wieferich primes; $w(p) \ge 2$ for $q$-Wieferich primes).

### Theorem 2
Let $n = q^{2a}$ ($q$ odd prime, $a \ge 2$).
1. **(Exact Non-Ramification and Quadratic-Residue Filter)** For every $1 \le j \le 2a$,
   $$v_q(R_{q^j}(q^{2a})) = 0 \qquad \text{and} \qquad \left(\frac{R_{q^j}(q^{2a})}{q}\right) = +1.$$
   Consequently, every active row $p$ of $M(q^{2a})$ is an odd prime $p \neq q$ with **odd** $B(p) = \operatorname{ord}_q(p)$ (in particular $\left(\frac{p}{q}\right) = +1$).
2. **(Wieferich-Depth Block-Triangular Staircase)** For every odd prime $p \neq q$ and every $1 \le j \le 2a$,
   $$p \mid R_{q^j}(q^{2a}) \implies j \le w(p) + a - 1.$$
   In particular:
   - Sorting rows of $M(q^{2a})$ by increasing $w(p)$ puts $M(q^{2a})$ in **upper-left block-triangular form**;
   - Every non-Wieferich prime ($w(p) = 1$) vanishes identically on the entire upper half $\{q^{a+1}, \dots, q^{2a}\}$;
   - Every prime dividing $R_{q^{a+t}}$ ($1 \le t \le a$) must have $w(p) \ge t + 1$, hence $p^{B(p)} \equiv 1 \pmod{q^{t+1}}$ and $p^{B(p)} \ge 2 q^{t+1} + 1$;
   - Every prime dividing the top factor $R_{q^{2a}}$ must have $w(p) \ge a + 1$, hence $p^{B(p)} \ge 2 q^{a+1} + 1 = 2qs + 1$.
3. **(Split/Lifting-Prime Dichotomy and Small-Prime Simultaneous-Collision Budget)**
   - Every completely split prime $p \equiv 1 \pmod{q^{2a}}$ satisfies $p \ge 2q^{2a} + 1 = 2n + 1$ and contributes rank at most $1$ to $M(q^{2a})$. Thus no single split or lifting prime can cancel any low block $S$ of rank $\ge 2$ (such as PR #284's block); under $(\star)$, if the lower half $S_{\mathrm{low}} = \{q, \dots, q^a\}$ has $\operatorname{rank}_{\mathbb{F}_2}(M_{S_{\mathrm{low}}}) = a$, then **every** crossing prime $p \in P_{\mathrm{cross}}(S_{\mathrm{low}})$ must be a $q$-Wieferich prime ($w(p) \ge 2$).
   - For any small odd prime $p \le n$ ($p \neq q$) with $p^e \le n < p^{e+1}$ and leading band $m = \lfloor n / p^e \rfloor$, let $S_p := \{j \in \{1, \dots, 2a\} : p \mid R_{q^j}(q^{2a})\}$. Then
     $$\sum_{j \in S_p} B(p)\, q^{\max(0,\, j - w(p))} \le m - 1.$$

### Proof
1. Since $n = q^{2a}$, $v_q(L_n) = 2a$ and $k = q^{2a}$ is the unique index in $\{1, \dots, n\}$ with $v_q(k) = 2a$. Hence $q \mid \frac{L_n}{k}$ for all $1 \le k < n$ and $q \mid L_n$, so
   $$A_n(X) \equiv u\, X^{q^{2a}} \pmod{q}, \qquad u := \frac{L_n}{q^{2a}} \not\equiv 0 \pmod{q}.$$
   Since $\Phi_{q^j}(X) \mid (X^{q^{2a}} - 1)$ and $\deg(\Phi_{q^j}) = \phi(q^j)$ is even,
   $$R_{q^j}(q^{2a}) = \operatorname{Res}(\Phi_{q^j}, A_n) \equiv u^{\phi(q^j)} \operatorname{Res}(\Phi_{q^j}, X^{q^{2a}}) = u^{\phi(q^j)} \not\equiv 0 \pmod{q},$$
   which proves $v_q(R_{q^j}) = 0$ and $(R_{q^j}/q) = +1$. Every $R_{q^j}$ is odd, so $p = 2$ never appears. For any odd $p \neq q$, the residue degree of $p$ in $\mathbb{Q}(\zeta_{q^j})$ is $f = \operatorname{ord}_{q^j}(p)$, which is divisible by $B(p) = \operatorname{ord}_q(p)$. Since $v_p(R_{q^j}) = f \sum_{\mathfrak{P} \mid p} v_{\mathfrak{P}}(A_n(\zeta_{q^j}))$, any prime $p$ with even $B(p)$ (in particular $(p/q) = -1$) has even $v_p(R_{q^j})$ for all $j$.
2. For $d = q^j$ and odd $p \neq q$, $\operatorname{rad}(d) = q$, $c = \gcd(q^j, p^{B(p)} - 1) = q^{\min(j, w(p))}$, and the lifting defect is $J_j(p) = d / c = q^{\max(0, j - w(p))}$. By PR #253 equation (1),
   $$p \mid R_{q^j}(q^{2a}) \implies J_j(p)(J_j(p) + 1) B(p) \le q^{2a}.$$
   Since $B(p) \ge 1$ and $q^a(q^a + 1) > q^{2a}$, this forces $J_j(p) < q^a$. Because $J_j(p)$ is a power of $q$, $J_j(p) \le q^{a-1}$, i.e. $\max(0, j - w(p)) \le a - 1$, which is equivalent to $j \le w(p) + a - 1$. The remaining assertions follow immediately (noting $p^{B(p)} - 1$ is even and divisible by $q^{w(p)}$, so $p^{B(p)} \ge 2 q^{w(p)} + 1$).
3. Any completely split prime $p \equiv 1 \pmod{q^{2a}}$ is odd, so $p \ge 2q^{2a} + 1 = 2n + 1$, and a single row of $M(q^{2a})$ has rank $\le 1$. If $\operatorname{rank}_{\mathbb{F}_2}(M_{S_{\mathrm{low}}}) = a$, Theorem 1 forces $P_{\mathrm{cross}}(S_{\mathrm{low}}) \neq \emptyset$, and every $p \in P_{\mathrm{cross}}(S_{\mathrm{low}})$ divides some $R_{q^{a+t}}$ ($t \ge 1$), hence has $w(p) \ge 2$ by part 2. Finally, for $p \le n$ ($p \neq q$) with $p^e \le n < p^{e+1}$ and $m = \lfloor n / p^e \rfloor$, over $\mathbb{F}_p$ we have $A_n(X) \equiv (L_n/p^e)\, H_m(X)^{p^e} \pmod{p}$, where $H_m(X)/X$ has degree $m - 1$. Since $p \neq q$, the cyclotomic polynomials $\Phi_{q^j}(X)$ ($1 \le j \le 2a$) are pairwise coprime over $\mathbb{F}_p$, and each $\Phi_{q^j}(X)$ splits into irreducible factors of degree $\operatorname{ord}_{q^j}(p) = B(p) q^{\max(0, j - w(p))}$. Every $j \in S_p$ requires $\gcd(\Phi_{q^j}, H_m/X) \neq 1$ over $\mathbb{F}_p$, contributing at least one distinct irreducible factor of degree $B(p) q^{\max(0, j - w(p))}$ to $H_m(X)/X$, hence $\sum_{j \in S_p} B(p) q^{\max(0, j - w(p))} \le m - 1$. $\square$

---

## 4. Theorem 3: Four-Quadrant Character-Block Decomposition and an Unconditional Positive-Density Infinite $b = 6$ Family

We now turn to odd composite squares with at least two distinct prime factors.

### Theorem 3A (Four-Quadrant Character-Block Decomposition)
Let $n = q_1^{2a_1} q_2^{2a_2}$ ($q_1 < q_2$ odd primes, $a_1, a_2 \ge 1$). Partition $D(n) = T_{q_2} \sqcup T_{q_1} \sqcup M_{12}$ where
$$T_{q_2} = \{q_1^i : 1 \le i \le 2a_1\}, \qquad T_{q_1} = \{q_2^j : 1 \le j \le 2a_2\}, \qquad M_{12} = \{q_1^i q_2^j : i, j \ge 1\}.$$
Partition all odd primes $p \notin \{q_1, q_2\}$ into four quadrants $Q_{\varepsilon_1, \varepsilon_2} := \{p : (p/q_1) = \varepsilon_1,\; (p/q_2) = \varepsilon_2\}$ for $(\varepsilon_1, \varepsilon_2) \in \{\pm 1\}^2$. Then the valuation matrix $M(n)$ has the exact block-zero pattern:
- $Q_{-1, -1}$: identically zero on all of $D(n)$;
- $Q_{+1, -1}$: supported exclusively on $T_{q_2}$ (identically zero on $T_{q_1} \cup M_{12}$);
- $Q_{-1, +1}$: supported exclusively on $T_{q_1}$ (identically zero on $T_{q_2} \cup M_{12}$);
- $Q_{+1, +1}$: the unique quadrant that can touch $M_{12}$ or bridge between $T_{q_2}$ and $T_{q_1}$.

Consequently, writing $R_{T_{q_r}} := \prod_{d \in T_{q_r}} R_d(n)$ and $\chi_q(t) := (U_q(t)/q)$ where $U_q(t) = t / q^{v_q(t)}$:
$$(\star) \implies \chi_{q_2}(R_{T_{q_2}}) = +1 \quad \text{and} \quad \chi_{q_1}(R_{T_{q_1}}) = +1.$$
In particular, **no collection of completely split primes ($p \equiv 1 \pmod n$) or $(+1,+1)$-primes can ever cancel a negative character $\chi_{q_2}(R_{T_{q_2}}) = -1$ or $\chi_{q_1}(R_{T_{q_1}}) = -1$**.

### Proof
By the residue-degree parity lemma (PR #260 Lemma 1), for distinct odd primes $p, q$ with $(p/q) = -1$ and $q \mid d$, $\operatorname{ord}_q(p)$ is even and divides the residue degree $f = \operatorname{ord}_{d'}(p)$ (where $d = p^r d'$, $p \nmid d'$), so $v_p(R_d(n))$ is even. Applying this to $q_1$ and $q_2$ yields the exact four-quadrant zero pattern. Under $(\star)$, for every $p \in Q_{+1,-1} \cup Q_{-1,-1}$ (i.e., every $p$ with $(p/q_2) = -1$), $M_{p, d} = 0$ for all $d \notin T_{q_2}$, so $v_p(R_{T_{q_2}}) = \sum_{d \in T_{q_2}} v_p(R_d) \equiv \sum_{d \in D(n)} v_p(R_d) \equiv 0 \pmod 2$. Since $U_{q_2}(R_{T_{q_2}}) > 0$ is coprime to $q_2$ and every prime $p$ with $(p/q_2) = -1$ divides it to an even power, $\chi_{q_2}(R_{T_{q_2}}) = \prod_{p \neq q_2} (p/q_2)^{v_p(R_{T_{q_2}})} = +1$. By symmetry, $\chi_{q_1}(R_{T_{q_1}}) = +1$. $\square$

*(More generally, the same proof shows that for **any** odd square $n$ and **any** prime divisor $q \mid n$ with $T_q = \{d \in D(n) : q \nmid d\}$, $(\star) \implies \chi_q(R_{T_q}) = +1$ unconditionally, with no nonsingularity assumption at $q$.)*

### Lemma 3.1 (Self-Contained 2-Adic Dyadic Quarter Law for $C(M)$)
For any odd integer $M \ge 9$, let $Q_M(X) := \frac{X^M - 1}{X - 1}$ and define the harmonic-resultant constant
$$C(M) := \operatorname{Res}(Q_M(X),\, L_M H_M(X)) \in \mathbb{Z}.$$
Then $C(M)$ is a strictly positive odd integer satisfying
$$C(M) \equiv P_M \equiv \begin{cases} 3 \pmod 8 & \text{if } b(M) = 4, \\ 7 \pmod 8 & \text{if } b(M) = 5, \\ 1 \pmod 8 & \text{if } b(M) = 6, \\ 5 \pmod 8 & \text{if } b(M) = 7. \end{cases}$$
In particular, for every odd $M \ge 9$ with $b(M) \in \{4, 5, 7\}$, $C(M)$ is **unconditionally non-square** ($C(M) \notin \mathbb{Z}^2$).

### Proof
Since $M \ge 9$, $8 \mid L_M$, so $L_M H_M(X) = L_M F_M(X) - L_M \equiv L_M F_M(X) \pmod 8$. Because the resultant is a polynomial over $\mathbb{Z}$ in the coefficients of its inputs, $C(M) \equiv \operatorname{Res}(Q_M, L_M F_M) = P_M \pmod 8$.

Let $2^k \le M < 2^{k+1}$ ($k \ge 3$) and $b = b(M) = \lfloor M / 2^{k-2} \rfloor \in \{4, 5, 6, 7\}$. Write $L_M = 2^k u$ with $u$ odd. The only terms $\frac{L_M}{j} X^j$ in $L_M H_M(X)$ not divisible by $8$ are $j = r \cdot 2^{k-2}$ for $1 \le r \le b$, with coefficients $\frac{4u}{r}$. Since $M$ is odd, $\gcd(M, 2^{k-2}) = 1$, so $\zeta \mapsto \zeta^{2^{k-2}}$ permutes the roots of $Q_M$. Moreover $\deg(Q_M) = M - 1$ is even, so $u^{M-1} \equiv 1 \pmod 8$. Hence
$$C(M) \equiv \operatorname{Res}(Q_M(Y),\, g_b(Y)) \pmod 8, \qquad g_b(Y) := \sum_{r=1}^{b} \frac{4}{r} Y^r \pmod 8.$$
Explicitly mod $8$, the coefficients of $Y^1, \dots, Y^7$ in $g_b(Y)$ are $4, 2, 4, 1, 4, 6, 4$. Since $\operatorname{Res}(Q_M(Y), Y^4) = 1$, dividing by $Y^4$ gives
$$C(M) \equiv \prod_{\zeta} \bigl(1 + 2 A_b(\zeta) + 4 B_b(\zeta)\bigr) \equiv 1 + 2 \sum_{\zeta} A_b(\zeta) + 4 \sum_{\zeta} B_b(\zeta) + 4 \sum_{\{\zeta_1, \zeta_2\}} A_b(\zeta_1) A_b(\zeta_2) \pmod 8,$$
where the product and sums run over the $M - 1$ roots $\zeta$ of $Q_M(Y)$, with
$$A_b(\zeta) = \zeta^{-2} + \mathbf{1}_{b \ge 6}\, 3 \zeta^2, \qquad B_b(\zeta) = \zeta^{-3} + \zeta^{-1} + \mathbf{1}_{b \ge 5}\, \zeta + \mathbf{1}_{b \ge 7}\, \zeta^3.$$
Because $M \ge 9$, $M \nmid t$ for every nonzero $t \in [-4, 4]$, so $\sum_{\zeta} \zeta^t = -1$ for all $1 \le |t| \le 4$.
- For $b \in \{4, 5\}$: $\sum_{\zeta} A_b(\zeta) = -1$ and $2 \sum_{\{\zeta_1, \zeta_2\}} A_b(\zeta_1) A_b(\zeta_2) = (\sum \zeta^{-2})^2 - \sum \zeta^{-4} = 1 - (-1) = 2$, so $\sum_{\{\zeta_1, \zeta_2\}} A_b(\zeta_1) A_b(\zeta_2) = 1$. Since $\sum B_4 = -2 \equiv 0 \pmod 2$ and $\sum B_5 = -3 \equiv 1 \pmod 2$, we obtain $C(M) \equiv 1 - 2 + 0 + 4 = 3 \pmod 8$ for $b = 4$ and $C(M) \equiv 1 - 2 + 4 + 4 \equiv 7 \pmod 8$ for $b = 5$.
- For $b \in \{6, 7\}$: $\sum_{\zeta} A_b(\zeta) = -1 - 3 = -4 \equiv 0 \pmod 4$, so $2 \sum A_b \equiv 0 \pmod 8$. Modulo $2$, $A_b(\zeta) \equiv \zeta^{-2} + \zeta^2$, so
  $$2 \sum_{\{\zeta_1, \zeta_2\}} (\zeta_1^{-2} + \zeta_1^2)(\zeta_2^{-2} + \zeta_2^2) = (-2)^2 - \sum_{\zeta} (\zeta^{-4} + 2 + \zeta^4) = 4 - (-1 + 2(M-1) - 1) = 8 - 2M,$$
  giving $\sum_{\{\zeta_1, \zeta_2\}} A_b(\zeta_1) A_b(\zeta_2) \equiv 4 - M \equiv 1 \pmod 2$ (as $M$ is odd). Since $\sum B_6 = -3 \equiv 1 \pmod 2$ and $\sum B_7 = -4 \equiv 0 \pmod 2$, we obtain $C(M) \equiv 1 + 0 + 4 + 4 \equiv 1 \pmod 8$ for $b = 6$ and $C(M) \equiv 1 + 0 + 0 + 4 = 5 \pmod 8$ for $b = 7$.

In all four cases $C(M)$ is odd, hence $C(M) \neq 0$. Since the roots of $Q_M$ come in complex conjugate pairs and $L_M H_M \in \mathbb{R}[X]$, $C(M) = \prod_{\text{pairs}} |L_M H_M(\zeta)|^2 \ge 0$, so $C(M) > 0$. Because every odd integer square is $\equiv 1 \pmod 8$, $C(M) \notin \mathbb{Z}^2$ whenever $b(M) \in \{4, 5, 7\}$. $\square$

### Theorem 3B (Unconditional Positive-Density Two-Parameter Infinite $b = 6$ Resolution)
Let $m \ge 3$ be any odd integer such that $C(m^2) \notin \mathbb{Z}^2$—which by Lemma 3.1 holds **unconditionally for every odd $m \ge 3$ with $b(m^2) \in \{4, 5, 7\}$** (and also for verified $b(m^2) = 6$ bases including $m = 5, 7$). Let $M = m^2$. Then:
1. The set of primes $q > M$ satisfying
   $$\left(\frac{C(M)}{q}\right) = -1$$
   has **exact natural density $1/2$** among all primes.
2. For **every** such prime $q > M$ and **every** integer $a \ge 1$, the odd composite square degree $n = m^2 q^{2a}$ satisfies
   $$\operatorname{disc}(F_{m^2 q^{2a}}) \notin (\mathbb{Q}^\times)^2 \qquad \text{(unconditionally)}.$$
   More specifically, there exists an actual odd prime $p \neq q$ with $(p/q) = -1$ and $v_p(P_n)$ odd (in fact $v_p(R_{T_q}(n))$ odd).
3. For **every** such pair $(m, q)$, the set of exponents $a \ge 1$ for which $n = m^2 q^{2a}$ lies in the **3rd binary quartile ($b(n) = 6$)** has **exact natural density $\log_2(7/6) \approx 0.22239$** (hence is infinite for every single pair $(m, q)$).

### Proof
1. By Lemma 3.1, $C(M) > 0$ is odd and non-square, so its squarefree part $D_M > 1$ is an odd integer $> 1$. By quadratic reciprocity, $\left(\frac{C(M)}{q}\right) = \left(\frac{D_M}{q}\right)$ is a non-principal quadratic Dirichlet character of conductor dividing $4 D_M$ on primes $q \nmid 2 D_M$. By Dirichlet's theorem on primes in arithmetic progressions, the set of primes $q > M$ with $(C(M)/q) = -1$ has exact natural density $1/2$.
2. Fix $n = M q^{2a}$ with $q > M$ and $(C(M)/q) = -1$. Since $M < q$, we have $q^{2a} \le n < q^{2a+1}$, so $v_q(L_n) = 2a$ and the terms in $A_n(X)$ not divisible by $q$ are precisely $j = i q^{2a}$ for $1 \le i \le M$. Thus over $\mathbb{F}_q$,
   $$A_n(X) \equiv \frac{L_n}{q^{2a}}\, H_M(X)^{q^{2a}} = \frac{L_n}{q^{2a} L_M} \cdot \bigl(L_M H_M(X)\bigr)^{q^{2a}} \pmod{q},$$
   where $q \nmid \frac{L_n}{q^{2a} L_M}$ (since $q > M \implies q \nmid L_M$). Here $T_q = \{d \in D(n) : q \nmid d\} = \{d \mid M : d > 1\}$, so $\prod_{d \in T_q} \Phi_d(X) = Q_M(X)$ has even degree $M - 1$. Therefore,
   $$R_{T_q}(n) = \operatorname{Res}(Q_M, A_n) \equiv \left(\frac{L_n}{q^{2a} L_M}\right)^{M-1} C(M)^{q^{2a}} \pmod{q}.$$
   Because $M - 1$ is even, $q^{2a}$ is odd, and $(C(M)/q) = -1 \neq 0$, we obtain $q \nmid R_{T_q}(n)$ (so $v_q(R_{T_q}(n)) = 0$ and $U_q(R_{T_q}(n)) = R_{T_q}(n)$) and
   $$\chi_q(R_{T_q}(n)) = \left(\frac{R_{T_q}(n)}{q}\right) = \left(\frac{C(M)}{q}\right) = -1.$$
   By Theorem 3A (applied to $q \mid n$), $(\star)$ forces $\chi_q(R_{T_q}(n)) = +1$, a contradiction. Moreover, since $R_{T_q}(n) > 0$ and $(R_{T_q}(n)/q) = -1$, some prime $p \neq q$ with $(p/q) = -1$ has odd $v_p(R_{T_q}(n))$; by the residue-degree parity lemma, $v_p(R_d(n))$ is even for all $q \mid d$, so $v_p(P_n)$ is odd.
3. For any fixed odd prime $q$, $\log_2 q \notin \mathbb{Q}$, so by Weyl's equidistribution theorem the fractional parts $\{2a \log_2 q + \log_2 M\}$ are equidistributed in $[0, 1)$. The condition $b(M q^{2a}) = 6$ is equivalent to $\{2a \log_2 q + \log_2 M\} \in [\log_2(3/2), \log_2(7/4))$, an interval of length $\log_2(7/4) - \log_2(3/2) = \log_2(7/6) \approx 0.22239$. $\square$

### Distinct Mathematical Delta vs. PR #231 and PR #260
- **vs. PR #231**: PR #231 established unconditional unit projection and exhibited 6 finite singular pairs $(m, p)$ where $H_m(1) \equiv 0 \pmod p$ and the tame resultant is a nonresidue. Theorem 3B requires **no** singularity at $q$, **no** case-by-case resultant factorization, and proves $C(m^2) \notin \mathbb{Z}^2$ uniformly for **every** odd $m \ge 3$ with $b(m^2) \in \{4, 5, 7\}$ (plus verified $b = 6$ bases $m = 5, 7$), yielding a positive-density two-parameter infinite family $(m, q, a)$ in $b = 6$.
- **vs. PR #260**: PR #260 established the character-filtered cut on partitions $T_q = I \sqcup J$ and analyzed $n = 9 q^{2a}$ factor-by-factor ($R_3, R_9$), leaving the case where both Legendre symbols are $-1$ dependent on an unproved $\gcd(R_3, R_9)$ condition. By taking the **total** $T_q$-product $R_{T_q}$ and proving the uniform 2-adic quarter law for $C(m^2) = \operatorname{Res}(Q_{m^2}, L_{m^2} H_{m^2})$, Theorem 3B bypasses all $\gcd$ conditions and unconditionally resolves density $1/2$ of primes $q > m^2$ for every non-square base $m^2$ and every $a \ge 1$.

---

## 5. Synthesis of the Six Research Axes and Strict Epistemic Boundaries

1. **Cancellation required by PR #284's low prime-power rank**: Theorem 1 proves $\ge |S|$ collision primes (none in unramified Band 1/2), $|P_{\mathrm{cross}}(S)| \ge |S| - \rho_{\mathrm{int}}(S) \ge 1$, $P_{\mathrm{odd}}(S) \neq \emptyset$, and $\ge 2|S|$ bipartite edges, while its Sharpness construction proves rank alone cannot force $|P_{\mathrm{cross}}| \ge 2$ when internal cancellations (as in PR #256) fill $W_{\mathrm{even}}$.
2. **Upper bounds from PR #253's support budget**: Theorem 2 combines PR #253's $J(J+1)B \le n$ with $J_j(p) = q^{\max(0, j - w(p))}$ to prove the exact Wieferich-depth staircase $j \le w(p) + a - 1$ on $n = q^{2a}$, plus the small-prime simultaneous-collision degree budget $\sum_{j \in S_p} B(p) q^{\max(0, j - w(p))} \le m - 1$.
3. **Rank/support/valuation constraints on higher factors**: On $n = q^{2a}$, every prime touching the upper half $R_{q^{a+t}}$ ($t \ge 1$) must be $q$-Wieferich of depth $w(p) \ge t + 1$ ($p^{B(p)} \ge 2q^{t+1} + 1$), and non-Wieferich primes vanish identically on $\{q^{a+1}, \dots, q^{2a}\}$.
4. **Can completely split ($p > n$) or lifting primes cancel all low factors simultaneously?**: No single split prime ($p \ge 2n + 1$, rank $\le 1$) or lifting prime can cancel a low block of rank $\ge 2$. More decisively, by Theorem 3A, **no set of completely split primes (nor any $(+1,+1)$-primes) can ever cancel a negative character $\chi_q(R_{T_q}) = -1$**, giving an arithmetic obstruction that completely escapes PR #255's abstract split-prime CRT model.
5. **Induction via prime factors, divisor lattice, and cyclotomic tower**: Theorem 3B exploits the largest prime-power factor $q^{2a}$ ($q > m^2$) to project the entire divisor lattice onto the base $M = m^2$, reducing arbitrary heights $a \ge 1$ uniformly to the single base invariant $C(m^2)$.
6. **Global contradiction from simultaneous local constraints**: Theorem 3B combines the 2-adic mod-8 constraint on $C(m^2)$ with the $q$-adic Frobenius reduction $A_n \equiv (L_n/q^{2a}) H_M^{q^{2a}} \pmod q$ and the global residue-degree parity constraint across all primes $p$ with $(p/q) = -1$ to obtain an unconditional global contradiction.

### Remaining Open Obligations (Strict Boundary)
This work does **not** prove Yamamura's conjecture for all odd composite squares in $b = 6$. Specifically, the following families remain open:
- **Prime-power squares $n = q^{2a}$ ($a \ge 2$)**: Here $T_q = \emptyset$, so Theorem 3A/3B does not apply. Closing $n = q^{2a}$ via Theorem 2 requires ruling out $q$-Wieferich crossing primes $p$ ($w(p) \ge 2$) bridging the lower and upper halves of $M(q^{2a})$.
- **Composite squares $n = m^2 q^{2a}$ ($q > m^2$) with $\left(\frac{C(m^2)}{q}\right) = +1$**: The density-$1/2$ complementary residue class at $q$, where $\chi_q(R_{T_q}) = +1$ passes the total-$T_q$ character test (and finer sub-cuts as in PR #260 or higher-character probes are needed).
- **Composite squares $n = s^2$ whose largest prime factor $q$ satisfies $q < n / q^{2v_q(s)}$**: Here the leading band $m_{\mathrm{lead}} = \lfloor n / q^e \rfloor$ is smaller than $n / q^{2v_q(s)}$, so $H_{m_{\mathrm{lead}}}$ no longer matches the full base $M = n / q^{2v_q(s)}$ and requires a separate multi-band analysis.

---

## 6. Verification and Handoff

- **Companion exact verifier**: `Yamamura/Research/check_valuation_matrix_cancellation.py`
  - Command: `python3 Yamamura/Research/check_valuation_matrix_cancellation.py`
  - Result: **ALL CHECKS PASSED** in `39.88s`, peak Python memory `3.04 MiB`.
  - Verified:
    - Theorem 1 sharpness extremal matrices ($|S| = 2 \dots 6$) and cut-rank/incidence bounds on 200 synthetic zero-sum $\mathbb{F}_2$ matrices;
    - Theorem 2 exact non-ramification $v_q(R_d) = 0$, Wieferich-depth filter $j \le w(p) + a - 1$, and small-prime simultaneous-collision degree budget for all odd $p \le n$ at $n = 81, 625, 729$ (0 multi-index small-prime collisions found);
    - Theorem 3A four-quadrant parity pattern on actual $R_3, R_9, R_5, R_{25}$ at $n = 225$;
    - Lemma 3.1 exact mod-8 dyadic quarter law $C(m^2) \equiv 3, 7, 1, 5 \pmod 8$ for all odd $m \in [3, 21]$; exact integer non-squareness of $C(9)$ (88 bits, $\equiv 3 \pmod 8$), $C(25)$ (829 bits, $\equiv 1 \pmod 8$, $b = 6$), $C(49)$ (3424 bits, $\equiv 1 \pmod 8$, $b = 6$);
    - Theorem 3B explicit unconditional $b = 6$ infinite-tower witnesses for $m = 3, 5, 7, 9, 11$ (e.g., $(m, q) = (3, 11), (5, 31), (7, 53), (9, 97), (11, 131)$), plus direct end-to-end polynomial resultant cross-check at $n = 9 \cdot 53^2 = 25281$ ($b = 6$, $R_{T_{53}}(25281) \equiv 19 \pmod{53}$, $\chi_{53}(R_{T_{53}}) = -1 = (C(9)/53)$).
- **Repository unit tests**: `python3 -m unittest discover -s tests` passed (8 tests).
- **Lean / `scripts/verify.py` status**: Lean 4.36.0 now contains `Yamamura.Research.ValuationMatrixCancellation`, with kernel-reduced executable Boolean-vector sharp matrices, even-weight controls, exact `2|S|` incidence counts, crossing-row counts, terminal projection weights, and mod-8 dyadic residues. The verifier was also made compatible with Python 3.9 by replacing `int.bit_count` with an equivalent population-count expression. Full general `F_2` cut-rank linear algebra, residue-degree parity, cyclotomic resultants, quadratic-character blocks, and the 2-adic quarter law remain unformalized. `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit).
- **First Lean 4 formalization target**:
  1. Formalize the $\mathbb{F}_2$ valuation-matrix cut-rank theorem (Theorem 1) over `ZMod 2` using `LinearMap.rank` / `Matrix.rank`;
  2. Formalize the residue-degree parity lemma (PR #260) and Lemma 3.1's 2-adic congruence $C(M) \equiv 3, 7, 1, 5 \pmod 8$, then derive Theorem 3B for $n = m^2 q^{2a}$.
- **Next commands on checkout**:
  ```bash
  python3 Yamamura/Research/check_valuation_matrix_cancellation.py
  python3 -m unittest discover -s tests
  lake exe cache get && python3 scripts/verify.py
  ```

## Lean cut-rank input

`Yamamura.Research.ValuationMatrixCancellation` compiled and kernel-replayed clean (sharpness certificates). Additionally `Yamamura.Research.CutRankInput` kernel-checks the first formalization target inputs: odd residues modulo 8 are exactly `1,3,5,7` (the mod-8 quarter-law classification), every `ZMod 2` element is self-inverse (`x+x = 0`, the `𝔽₂` matrix algebra input) and idempotent (`x² = x`), and bipartite double counting `∑ᵢ∑ⱼ = ∑ⱼ∑ᵢ` (the cancellation-graph incidence counting input). The cut-rank theorem itself, the Wieferich-depth filtration, and the character-block decomposition remain unformalized.
