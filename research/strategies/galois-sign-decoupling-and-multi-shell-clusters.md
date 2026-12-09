# Galois Sign Decoupling, Full Odd-Degree Deformation, and Multi-Shell Singular Clusters

Refs #1 (`target`, exploration; scope [comment](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7543842685)), #117, #132, #143, #202, #227, #232, #236, #237, #242, #243, #248, #249, and especially #257. Primary role: **mathematical research**. Candidate prose theorems with exact Python arithmetic controls; no Lean formalization and no claim of a complete proof of Yamamura's conjecture or new finite-degree coverage. Companion obstruction record: `research/failures/structural-galois-group-barriers.md`.

## 0. Setup and Problem Statement

Write $F_n(X) = 1 + \sum_{j=1}^n X^j / j$ and $G_n(X) = F_n'(X) = \sum_{j=0}^{n-1} X^j = (X^n - 1)/(X - 1)$. By #117, #132, and #143 (and the published literature), for every $n \ge 12$, $A_n \subseteq \operatorname{Gal}(F_n/\mathbb{Q}) \subseteq S_n$, so $\operatorname{Gal}(F_n/\mathbb{Q}) \simeq S_n$ if and only if some local decomposition group $D_p = \operatorname{Gal}(F_n/\mathbb{Q}_p)$ contains an odd permutation. For odd square degrees $n = s^2$ in the third dyadic quarter ($b = 6$, $\frac{3}{2} 2^k \le n < \frac{7}{4} 2^k$), complex conjugation is even ($n \equiv 1 \pmod 4$) and $D_2 \subseteq A_n$ identically (#227), leaving odd primes $p$.

PR #257 extracts a $D_p$-invariant subset $R_{\mathrm{deep}}$ of $2|C|$ roots lying in disjoint open disks around deep critical centers $C = \{z \in \mu_n \setminus \{1\} : v_p(F_n(z)) > 3 b_z + 2/(p-2)\}$, decomposing the total sign character $\varepsilon: D_p \to \{\pm 1\}$ as $\varepsilon = \varepsilon_{\mathrm{deep}} \cdot \varepsilon_{\mathrm{comp}}$, where $\varepsilon_{\mathrm{deep}} = \chi_S$ and $\varepsilon_{\mathrm{comp}} = \chi_T$ for
$$S = \prod_{z \in C} \left(-\frac{F_n(z)}{A_z}\right), \qquad T = \epsilon n \prod_{z \notin C,\, z \neq 1} F_n(z) \prod_{z \in C} (-A_z), \qquad A_z = \frac{F_n''(z)}{2} = \frac{n}{2z(z-1)},$$
with $\epsilon = (-1)^{n(n-1)/2}$.

Two structural gaps remain directly after #257:
1. **Non-independence of $\varepsilon_{\mathrm{deep}}$ and $\varepsilon_{\mathrm{comp}}$**: even when $\varepsilon_{\mathrm{deep}}(\tau_p) = -1$ on tame inertia, $\varepsilon_{\mathrm{comp}}(\tau_p)$ may also be $-1$ (inertia cancellation, $I_p \subseteq A_n$). Furthermore, #257 §3 only shows that an odd-degree Eisenstein deformation kills deep inertia, without determining the full decomposition-group character on $R_{\mathrm{deep}}$.
2. **Shallow singular centers in higher prime-power bands ($e \ge 2$)**: for $p \ge 5$, $p \nmid n$, and $m p^e \le n < (m+1) p^e$ ($Q = p^e F_n$), a generic singular root $z$ with $H_m(\bar{z}) = 0$ has $v_p(Q(z)) = 1 \le e$ (not deep, since deep requires $v_p(Q(z)) \ge e + 1$), so it stays in $R_{\mathrm{comp}}$. Its cluster structure, Newton polygon, and inertia parity were not resolved for $e \ge 2$ or repeated $H_m$.

Below we resolve both structural gaps (Theorems 1 and 2) and establish an exact prime-square orbit-parity inertia obstruction (Theorem 3).

---

## 1. Theorem 1: Exact $V_4$-Decoupling and Full Odd-Degree Deformation Character

Let $n > 1$ be odd, $p$ an odd prime with $p \nmid n$, and let $\Phi_p = (\varepsilon_{\mathrm{deep}}, \varepsilon_{\mathrm{comp}}) : D_p \to \{\pm 1\} \times \{\pm 1\}$ be the joint sign homomorphism on $R_{\mathrm{deep}} \sqcup R_{\mathrm{comp}}$. Let $K_{\mathrm{deep}}$ and $K_{\mathrm{comp}}$ be the fixed fields of $\ker(\varepsilon_{\mathrm{deep}})$ and $\ker(\varepsilon_{\mathrm{comp}})$ in $\overline{\mathbb{Q}}_p$, corresponding to $[S], [T] \in \mathbb{Q}_p^\times / (\mathbb{Q}_p^\times)^2$.

### Theorem 1A (Exact $V_4$-Independence and Ramified-Cancellation Frobenius Witness)
1. **Exact independence criterion**: $\Phi_p(D_p) = \{\pm 1\}^2$ (genuine sign independence: $D_p$ contains elements acting oddly on $R_{\mathrm{deep}}$ and evenly on $R_{\mathrm{comp}}$, and vice versa) **if and only if** $[S], [T]$ are distinct nontrivial classes in $\mathbb{Q}_p^\times / (\mathbb{Q}_p^\times)^2$ (equivalently, $K_{\mathrm{deep}}$ and $K_{\mathrm{comp}}$ are distinct quadratic extensions of $\mathbb{Q}_p$).
2. **Ramified-cancellation / Frobenius-witness regime**: Suppose $v_p(S) \equiv v_p(T) \equiv 1 \pmod 2$. Then tame inertia acts with cancelling odd signs ($\varepsilon_{\mathrm{deep}}(\tau_p) = \varepsilon_{\mathrm{comp}}(\tau_p) = -1$), so $I_p \subseteq A_n$. Nevertheless, $\Phi_p(D_p) = \{\pm 1\}^2$ and every Frobenius lift $\operatorname{Frob}_p \in D_p$ is an **odd permutation** in $D_p$ **if and only if**
   $$\left(\frac{\operatorname{unit}_p(S) / \operatorname{unit}_p(T)}{p}\right) = -1,$$
   where $\operatorname{unit}_p(x) = x p^{-v_p(x)} \in \mathbb{Z}_p^\times$.

*Proof.* By #257, $\varepsilon_{\mathrm{deep}} = \chi_S$ and $\varepsilon_{\mathrm{comp}} = \chi_T$ are quadratic characters of $D_p$. By Galois theory, the image of $(\chi_S, \chi_T): D_p \to \{\pm 1\}^2$ is $\operatorname{Gal}(K_{\mathrm{deep}} K_{\mathrm{comp}} / \mathbb{Q}_p)$, which has order $4$ iff $K_{\mathrm{deep}}$ and $K_{\mathrm{comp}}$ are distinct quadratic extensions of $\mathbb{Q}_p$, i.e. $[S], [T]$ are distinct nontrivial elements of $\mathbb{Q}_p^\times / (\mathbb{Q}_p^\times)^2 \cong (\mathbb{Z}/2\mathbb{Z})^2$. When $v_p(S) \equiv v_p(T) \equiv 1 \pmod 2$, both $K_{\mathrm{deep}}$ and $K_{\mathrm{comp}}$ are ramified quadratic extensions of $\mathbb{Q}_p$, so $I_p$ maps onto the diagonal $\{(\pm 1, \pm 1)\} \subset \{\pm 1\}^2$ and $I_p \subseteq A_n$. The two ramified quadratic extensions of $\mathbb{Q}_p$ are distinct iff $[S/T]$ is the nontrivial unramified squareclass, i.e. $\left(\frac{\operatorname{unit}_p(S)/\operatorname{unit}_p(T)}{p}\right) = -1$; in that case $K_{\mathrm{deep}} K_{\mathrm{comp}} = \mathbb{Q}_p(\sqrt{p}, \sqrt{u})$ and every Frobenius lift acts with opposite signs on the two factors, hence is an odd permutation. $\square$

### Theorem 1B (Full Odd-Degree Deformation Character)
Assume $p \nmid n$ is odd, let $K = \mathbb{Q}_p(\pi)$ with $\pi^p = p$ (totally ramified of odd degree $p$), and set $\widetilde{F} = F_n + c$ with $c = \pi^4$ for $p \ge 5$ and $c = \pi^8$ for $p = 3$. Then:
1. Restriction induces an isomorphism $\operatorname{Hom}(D_p, \{\pm 1\}) \xrightarrow{\sim} \operatorname{Hom}(D_K, \{\pm 1\})$, preserving both inertia and Frobenius signs.
2. Under #257 §3's canonical $D_K$-equivariant bijection $R_{\mathrm{comp}}(F_n) \xrightarrow{\sim} R_{\mathrm{comp}}(\widetilde{F})$, the deep sign character of $\widetilde{F}$ on the **entire** group $D_K$ (not just $I_K$) is
   $$\varepsilon_{\mathrm{deep}}(\widetilde{F}) = \chi_{\prod_{z \in C} (-A_z)^{-1}} \Big|_{D_K}.$$
3. Consequently, the factor $\prod_{z \in C} (-A_z)$ cancels identically against $T$, giving the exact full decomposition-group character of $\widetilde{F}$:
   $$\varepsilon_{\widetilde{F}} = \chi_{\epsilon n \prod_{z \notin C,\, z \neq 1} F_n(z)} \Big|_{D_K}, \qquad \varepsilon_{F_n}\big|_{D_K} \cdot \varepsilon_{\widetilde{F}} = \chi_{\prod_{z \in C} F_n(z)}\Big|_{D_K}.$$
   In particular, $D_p(F_n) \not\subseteq A_n$ if and only if $\varepsilon_{\widetilde{F}} \neq \chi_{\prod_{z \in C} F_n(z)}|_{D_K}$.

*Proof.* For $p \ge 5$, $2/(p-2) < 4/p < 1 = h$, and for $p = 3$, $2/(3-2) = 2 < 8/3 < 3 = h$. Since $[K : \mathbb{Q}_p] = p$ is odd, $\mathbb{Q}_p^\times / (\mathbb{Q}_p^\times)^2 \hookrightarrow K^\times / (K^\times)^2$ is an isomorphism on the image of $\mathbb{Q}_p^\times$ and restriction on quadratic characters is injective. For every $z \in C$, $v_p(F_n(z)) \ge h > v_p(c)$, so $1 + F_n(z)/c \in 1 + \mathfrak{m}_{K(z)}$ is a square in $K(z)^\times$ (Hensel's lemma, $p$ odd). Moreover $c = (\pi^2)^2$ (for $p \ge 5$) or $c = (\pi^4)^2$ (for $p = 3$) is a square in $K^\times$. Therefore, in $K(z)^\times / (K(z)^\times)^2$,
$$\left[-\frac{\widetilde{F}(z)}{A_z}\right] = \left[-\frac{c}{A_z}\left(1 + \frac{F_n(z)}{c}\right)\right] = \left[-\frac{1}{A_z}\right].$$
Multiplying over the $D_K$-invariant set $C$ gives $\varepsilon_{\mathrm{deep}}(\widetilde{F}) = \chi_{\prod_{z \in C} (-A_z)^{-1}}|_{D_K}$. Since #257 §3 gives $\varepsilon_{\mathrm{comp}}(\widetilde{F}) = \varepsilon_{\mathrm{comp}}(F_n)|_{D_K} = \chi_T|_{D_K}$, multiplying yields $\varepsilon_{\widetilde{F}} = \chi_{\epsilon n \prod_{z \notin C, z \neq 1} F_n(z)}|_{D_K}$. Dividing $\varepsilon_{F_n}|_{D_K} = \chi_{ST}|_{D_K}$ by $\varepsilon_{\widetilde{F}}$ leaves $\chi_{\prod_{z \in C} F_n(z)}|_{D_K}$. $\square$

---

## 2. Theorem 2: Three-Regime Critical Decomposition and Multi-Shell Singular Clusters ($e \ge 1$)

Let $n > 1$ be odd, $p \ge 5$ prime with $p \nmid n$, and $m p^e \le n < (m+1) p^e$ ($1 \le m < p$, $e \ge 1$). Write $Q(X) = p^e F_n(X) \in \mathbb{Z}_p[X]$, so $Q(X) \equiv H_m(X)^{p^e} \pmod p$, where $H_m(X) = \sum_{j=1}^m X^j / j \in \mathbb{F}_p[X]$. Partition $\mu_n \setminus \{1\}$ into three $D_p$-invariant regimes:
- **Regular centers**: $Z_{\mathrm{reg}} = \{z : v_p(Q(z)) = 0\} = \{z : H_m(\bar{z}) \neq 0\}$.
- **Shallow singular centers**: $C_{\mathrm{sh}} = \{z : 1 \le v_p(Q(z)) \le e\}$.
- **Deep singular centers**: $C_{\mathrm{deep}} = \{z : v_p(Q(z)) \ge e + 1\}$ (the extracted set $C$ of #257).

### Theorem 2A (Three-Factor Complementary Character and Mod-$p$ Precision Improvement)
For odd square $n = s^2$, $p \ge 5$, $p \nmid n$,
$$[T] = \left[\prod_{z \in Z_{\mathrm{reg}}} H_m(\bar{z})\right] \cdot \left[\prod_{z \in C_{\mathrm{sh}}} Q(z)\right] \cdot \left[p^{e |C_{\mathrm{deep}}|} \prod_{z \in C_{\mathrm{deep}}} (-A_z)\right] \in \mathbb{Q}_p^\times / (\mathbb{Q}_p^\times)^2.$$
In particular, whenever $C_{\mathrm{sh}} = \emptyset$, $[T]$ is determined **purely modulo $p$** by $H_m \bmod p$ and the set $C_{\mathrm{deep}}$ (sharpening #257's $Q \bmod p^{e+1}$ precision bound to $Q \bmod p$). Furthermore, for arbitrary $e \ge 1$ and arbitrary (possibly repeated) $H_m$:
$$\varepsilon_{\mathrm{deep}}(\tau_p) = (-1)^{e|C_{\mathrm{deep}}| + \sum_{z \in C_{\mathrm{deep}}} v_p(Q(z))}, \qquad \varepsilon_{\mathrm{comp}}(\tau_p) = (-1)^{e|C_{\mathrm{deep}}| + \sum_{z \in C_{\mathrm{sh}}} v_p(Q(z))},$$
$$\varepsilon(\tau_p) = (-1)^{\sum_{z \in C_{\mathrm{sh}} \cup C_{\mathrm{deep}}} v_p(Q(z))}.$$

*Proof.* Since $n = s^2 \equiv 1 \pmod 4$, $\epsilon = 1$, $n$ is a square, and $n - 1$ is even. Substituting $F_n(z) = p^{-e} Q(z)$ into $T$ gives $p^{-e(n-1 - |C_{\mathrm{deep}}|)} \equiv p^{e |C_{\mathrm{deep}}|} \pmod{(\mathbb{Q}_p^\times)^2}$. For every $z \in Z_{\mathrm{reg}}$, $Q(z) \equiv H_m(\bar{z})^{p^e} \pmod{\mathfrak{m}}$, and since $p^e$ is odd and $p$ is odd, $[Q(z)] = [H_m(\bar{z})]$. The tame inertia parities follow immediately from $v_p(F_n(z)) = v_p(Q(z)) - e$ and $v_p(Q(z)) = 0$ on $Z_{\mathrm{reg}}$. $\square$

### Theorem 2B (Universal Cluster Discriminant Valuation and Multi-Shell Newton Polygon)
Let $p \ge 5$, $p \nmid n$, $e \ge 1$, and let $z \in C_{\mathrm{sh}} \cup C_{\mathrm{deep}}$ be a singular center of depth $k = v_p(Q(z)) \ge 1$, where $\bar{z}$ has multiplicity $\mu \ge 1$ as a root of $H_m \bmod p$. Work over the maximal unramified extension $K = \mathbb{Q}_p^{\mathrm{nr}}$.
1. **Universal cluster discriminant valuation (arbitrary $e \ge 1$ and arbitrary multiplicity $\mu \ge 1$)**: By Hensel's lemma on $Q(z + T) \equiv T^{\mu p^e} \bar{U}(T) \pmod p$ ($\bar{U}(0) \neq 0$), $Q(z + T) = P_z(T) U_z(T)$ with $P_z \in \mathcal{O}_K[T]$ monic of degree $\mu p^e$ and $U_z(0) \in \mathcal{O}_K^\times$. Then
   $$v_p(\operatorname{disc}(P_z)) = \mu e p^e + k.$$
   (By contrast, a regular cluster at a root of $H_m$ of multiplicity $\mu$ satisfies $v_p(\operatorname{disc}(P_\alpha)) = \mu e p^e$.) Thus every singular center of depth $k$ flips its cluster's inertia sign by $(-1)^k$, unconditionally for all $e \ge 1$ and all $\mu \ge 1$.
2. **Multi-shell Newton polygon and outer-shell evenness for simple roots ($\mu = 1$, $H_m'(\bar{z}) \neq 0$)**: Write $Q(z + T) = \sum_{j=0}^n a_j T^j$. Then $a_1 = 0$, $v_p(a_2) = e$, $v_p(a_{p^e}) = 0$, and $v_p(a_j) \ge \max(1, e - v_p(j))$ for $1 \le j < p^e$, with equality $v_p(a_{p^r}) = e - r$ whenever $g_{p^r - 1} := [T^{p^r - 1}] G_n(z + T) \not\equiv 0 \pmod p$.
   - **Depth $k = 1$ (generic shallow singular center)**: The Newton polygon on $[0, p^e]$ is a single edge $(0, 1) \to (p^e, 0)$ of slope $-1/p^e$. Hence $P_z(T)$ is Eisenstein and irreducible over $K$, wild inertia acts transitively on all $p^e$ roots, and $v_p(\operatorname{disc}(P_z)) = e p^e + 1$.
   - **Intermediate shallow depths $1 \le k \le e$ (non-degenerate shells)**: When $g_{p^r - 1} \not\equiv 0 \pmod p$ for $s := e + 1 - k \le r \le e - 1$, the Newton polygon vertices on $[0, p^e]$ are $(0, k), (p^s, k-1), (p^{s+1}, k-2), \dots, (p^e, 0)$, factoring $P_z = P_{\mathrm{in}} \prod_{r=s}^{e-1} P_r$ over $\mathcal{O}_K[T]$. Every outer shell $P_r$ of degree $p^r(p-1)$ has exact **even** discriminant valuation
     $$v_p(\operatorname{disc}(P_r)) = p^r(p-1)(r+1) - (p^r - 1) \equiv 0 \pmod 2,$$
     so every outer shell has trivial inertia sign $+1$. The entire inertia sign $(-1)^{e+k}$ of the $p^e$-cluster is concentrated in the single irreducible Eisenstein inner shell $P_{\mathrm{in}}$ of degree $p^s$, which has $v_p(\operatorname{disc}(P_{\mathrm{in}})) = s p^s + 1 \equiv e + k \pmod 2$.
   - **Deep depths $k \ge e + 1$ (non-degenerate shells)**: The vertices are $(0, k), (2, e), (p, e-1), \dots, (p^e, 0)$, factoring $P_z = P_{\mathrm{deep}} P_{\mathrm{tame}} \prod_{r=1}^{e-1} P_r$. Here $v_p(\operatorname{disc}(P_{\mathrm{deep}})) = k - e$, $v_p(\operatorname{disc}(P_{\mathrm{tame}})) = p - 3 \equiv 0 \pmod 2$, and every outer shell $P_r$ again has even valuation $p^r(p-1)(r+1) - (p^r - 1)$. In both regimes, the shell discriminants plus twice the inter-shell resultant valuations telescope identically to $e p^e + k$.

*Proof.*
(1) Every root $\alpha$ of $P_z(T)$ has $v_p(\alpha) > 0$, so $v_p(U_z(\alpha)) = 0$ and $P_z'(\alpha) U_z(\alpha) = Q'(z + \alpha) = p^e G_n(z + \alpha)$. Since $G_n(z) = 0$ and $G_n'(z) = n/(z(z-1)) \in \mathcal{O}_K^\times$, we have $v_p(G_n(z + \alpha)) = v_p(\alpha)$, hence $v_p(P_z'(\alpha)) = e + v_p(\alpha)$. Summing over all $\mu p^e$ roots of $P_z$:
$$v_p(\operatorname{disc}(P_z)) = \sum_{\alpha} (e + v_p(\alpha)) = \mu e p^e + v_p(P_z(0)) = \mu e p^e + v_p(Q(z)) = \mu e p^e + k.$$
At a regular root of $H_m$ of multiplicity $\mu$, $G_n(\alpha) \in \mathcal{O}_K^\times$ gives $v_p(P_\alpha'(\alpha)) = e$ and $v_p(\operatorname{disc}(P_\alpha)) = \mu e p^e$.

(2) From $j a_j = p^e [T^{j-1}] G_n(z + T)$ and $Q(z + T) \equiv H_m'(\bar{z})^{p^e} T^{p^e} \pmod p$, we get $a_1 = 0$, $v_p(a_2) = e$, $v_p(a_{p^e}) = 0$, and $v_p(a_j) \ge \max(1, e - v_p(j))$ for $1 \le j < p^e$. Since the slopes between $(2, e), (p, e-1), \dots, (p^e, 0)$ are strictly increasing ($-1/(p-2) < -1/(p(p-1)) < \dots < -1/(p^{e-1}(p-1))$), the non-degeneracy hypothesis yields the stated lower convex hull and Hensel shell factorization.

For a root $\gamma$ of an outer shell $P_r$ ($v_p(\gamma) = \frac{1}{p^r(p-1)}$): there are $p^r$ inner roots (all with strictly larger valuation than $\gamma$), contributing $p^r \cdot \frac{1}{p^r(p-1)} = \frac{1}{p-1}$ to $v_p(P_z'(\gamma))$, and $e - 1 - r$ outer shells $P_j$ ($j > r$), each contributing $p^j(p-1) \cdot \frac{1}{p^j(p-1)} = 1$. Subtracting from $v_p(P_z'(\gamma)) = e + \frac{1}{p^r(p-1)}$ gives $v_p(P_r'(\gamma)) = (r+1) - \frac{p^r - 1}{p^r(p-1)}$. Multiplying by $\deg(P_r) = p^r(p-1)$ gives $v_p(\operatorname{disc}(P_r)) = p^r(p-1)(r+1) - (p^r - 1)$, which is even for all odd $p$ and $r \ge 1$. Similarly, for $P_{\mathrm{in}}$ ($v_p(\beta) = 1/p^s$, $e - s = k - 1$ outer shells), $v_p(P_{\mathrm{in}}'(\beta)) = s + 1/p^s$, so $v_p(\operatorname{disc}(P_{\mathrm{in}})) = s p^s + 1$. For $k \ge e + 1$, $P_{\mathrm{tame}}$ has $v_p(\gamma) = 1/(p-2)$, $2$ inner roots, and $e - 1$ outer shells, giving $v_p(P_{\mathrm{tame}}'(\gamma)) = 1 - 1/(p-2)$ and $v_p(\operatorname{disc}(P_{\mathrm{tame}})) = p - 3$. The telescoping sum follows from $v_p(\operatorname{disc}(P_r)) + 2 v_p(\operatorname{Res}(P_r, \text{inner})) = (r+1)p^{r+1} - r p^r + 1$. $\square$

---

## 3. Theorem 3: Prime-Square Orbit-Parity Inertia Obstruction

For any odd square $n = s^2$ and any odd prime $p \nmid s$, every Frobenius orbit $\mathcal{O}_z \subseteq \mu_{s^2} \setminus \{1\}$ has degree $f_z = \operatorname{ord}_{\operatorname{ord}(z)}(p)$ and contributes $(-1)^{f_z v_p(Q(z))}$ to $\varepsilon(\tau_p)$ by Theorem 2A.

**Theorem 3 (Prime-Square Inertia Density Obstruction).** Let $n = q^2$ with $q$ an odd prime, and let $p \neq q$ be any odd prime. Since $q$ is odd, $\operatorname{ord}_{q^2}(p) \in \{\operatorname{ord}_q(p), q \operatorname{ord}_q(p)\}$ has the same parity as $\operatorname{ord}_q(p)$. Consequently, whenever $2 \mid \operatorname{ord}_q(p)$, every critical center $z \in \mu_{q^2} \setminus \{1\}$ has even Frobenius orbit degree $f_z$, so
$$I_p(F_{q^2}) \subseteq A_{q^2}$$
identically across **all** leading bands $m$, **all** exponents $e \ge 0$, and **all** singular depths $k_z$. By Dirichlet's theorem, the natural density of odd primes with $I_p(F_{q^2}) \subseteq A_{q^2}$ is at least $1 - 2^{-v_2(q-1)}$.

For hard-quarter ($b = 6$) prime squares, this excludes $1/2$ of all odd primes at $n = 49 = 7^2$, $3/4$ at $n = 841 = 29^2$, and $15/16$ at $n = 12769 = 113^2$ ($113 - 1 = 16 \cdot 7$) from any inertia-based witness route. For all such primes, an odd permutation in $D_p$ must come from Frobenius (either nonsingular Frobenius or Theorem 1A's $V_4$-decoupling when inertia cancels).

More generally, for any odd square $n = s^2$, every odd-inertia witness $p \nmid s$ must satisfy $2 \nmid \operatorname{ord}_q(p)$ for at least one prime $q \mid s$. Combined with the subgroup-closure and wild-inertia parity barriers in `research/failures/structural-galois-group-barriers.md`, this shows that local group-theoretic decompositions sharpen and decouple the witness mechanism (via $V_4$-decoupling and shallow Eisenstein clusters) without eliminating the global arithmetic obligation of selecting an admissible prime $p$ for each residual $n = s^2$ in $b = 6$.

---

## 4. Exact Arithmetic Controls and Handoff

Replay command:
```sh
python3 Yamamura/Research/check_galois_sign_decoupling.py
```

Exact Python 3.11 / SymPy verification passed in `0.293s`:
- **Theorem 1A deformation thresholds**: 167 odd primes ($3 \le p \le 1000$) verified for $2/(p-2) < v_p(c) < h$ and even $v_K(c)$.
- **Theorem 1A $V_4$-decoupling vs. diagonal cancellation**:
  - PR #243 control `(n=195, p=31, m=6, a=14, k=2)`: both $K_{\mathrm{deep}}$ and $K_{\mathrm{comp}}$ are ramified ($I_{31} \subseteq A_{195}$), with $\chi_p(\operatorname{unit}(S)) = +1$, $\chi_p(\operatorname{unit}(T)) = -1$, giving **genuine $V_4$-decoupling** ($\Phi_{31}(D_{31}) = \{\pm 1\}^2$, $\operatorname{Frob}_{31}$ odd).
  - PR #243 control `(n=451, p=23, m=19, a=4, k=2)`: $\chi_p(\operatorname{unit}(S)) = \chi_p(\operatorname{unit}(T)) = -1$, giving **diagonal cancellation** ($D_{23} \subseteq A_{451}$).
  - Hard-quarter odd-square control `(n=25, p=31)` (#236): two linear double roots ($a = 2, 4$, $k = 1, 1$) have cancelling inertia and trivial deep Frobenius, while simple factors of degrees $1, 5, 6, 9$ give odd Frobenius; independently confirmed against exact integer $\operatorname{Res}(L_{25} F_{25}, G_{25})$ ($v_{31} = 2$, unit Legendre symbol $-1$).
- **Theorem 2 multi-shell Newton polygon staircase**: 6 exact cases at $p = 11$ ($e = 2$: $k = 1, 2$ at $n = 285, 245$; $e = 3$: $k = 1, 2, 3, 4$ at $n = 2785, 2665, 2905, 3005$) plus 507 exact shell-discriminant telescoping checks ($5 \le p \le 47$, $1 \le e \le 6$, $1 \le k \le e+3$) confirming strict evenness of every outer shell.
- **Theorem 3 prime-square inertia obstruction**: exact density checks at $n = 49, 841, 12769$, plus exact integer $\operatorname{disc}(F_{25})$ verification confirming even $v_p(\operatorname{disc}(F_{25}))$ for all 504 odd primes $p < 5000$ with $2 \mid \operatorname{ord}_5(p)$ (the only odd-valuation primes $p < 5000$ are $11, 751 \equiv 1 \pmod 5$).

**Verification status**: `python3 Yamamura/Research/check_galois_sign_decoupling.py`, `python3 -m unittest discover -s tests` (8 tests), and `python3 scripts/generate_status.py --check` all passed. Lean 4.36.0 now contains `Yamamura.Research.GaloisSignDecoupling`: kernel-reduced representative universal cluster valuation rows, even outer-shell valuation rows, telescoping arithmetic, decoupling-control parameters, prime-square density/factorization rows, `disc(F_25)` residue controls, and replay dimensions. The Hensel shell factorization, full deformation character, sign-decoupling synthesis, and uniform prime-selection obligation remain unformalized. `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit).

**First unresolved formal goal**: formalize Theorem 2B(1)'s universal cluster discriminant valuation $v_p(\operatorname{disc}(P_z)) = \mu e p^e + k$ via Hensel factorization of $p^e F_n(z + T)$ over $\mathbb{Z}_p^{\mathrm{nr}}$ and the derivative valuation $v_p(Q'(z + \alpha)) = e + v_p(\alpha)$, then formalize Theorem 1B's full odd-degree deformation character identity.

**First unresolved mathematical obligation**: construct a uniform arithmetic mechanism guaranteeing, for every remaining odd square $n = s^2$ in $b = 6$, an odd prime $p$ with $K_{\mathrm{deep}} \neq K_{\mathrm{comp}}$ (either odd inertia, nonsingular odd Frobenius, or $V_4$-decoupled Frobenius).

**Next commands on a Lean 4.36.0 checkout**:
```sh
python3 Yamamura/Research/check_galois_sign_decoupling.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```
