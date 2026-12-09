# Mod-8 Dyadic Discriminant Formalization and Remaining Obstructions

## 1. Kernel-Verified Result (`Yamamura/Research/DyadicDiscriminantMod8.lean`)

We formalized a self-contained, quotient-free, zero-`sorry` proof of the **Mod-8 Dyadic Discriminant Theorem** in Lean 4 (`v4.36.0` / Mathlib `v4.36.0`):

1. **Sylvester-to-Circulant Reduction (`resultant_X_pow_sub_one_eq_det_circulant`)**:
   Over any commutative ring `R` and any `n > 0`,
   $$\operatorname{Res}(X^n - 1, g, n, n) = \det(\operatorname{circulantMat}_n(g)).$$
   The proof reindexes Mathlib's `Polynomial.sylvester` into $2 \times 2$ blocks $\begin{pmatrix} G_{\text{low}} & -I \\ G_{\text{high}} & I \end{pmatrix}$ and applies a single unit-determinant block row operation $\begin{pmatrix} I & I \\ 0 & I \end{pmatrix}$ without quotient rings or sign-tracking.

2. **Mod-8 Determinant Formula (`det_one_add_two_mul_add_four_mul_zmod8`)**:
   For zero-diagonal matrices $U, V \in M_n(\mathbb{Z}/8\mathbb{Z})$,
   $$\det(I + 2U + 4V) = 1 + 4 \sum_{i < j} U_{ij} U_{ji} \pmod 8.$$

3. **Mod-8 Resultant Congruence (`res_G_Q_mod_eight`)**:
   For every odd $n \ge 9$, let $e = \lfloor \log_2 n \rfloor \ge 3$, $m = 2^{e-2}$, and $b = \lfloor n / m \rfloor \in \{4, 5, 6, 7\}$. With $L_n = \operatorname{lcm}(1, \dots, n)$, $G_n(X) = L_n F_n(X) \in \mathbb{Z}[X]$, and $Q_n(X) = \sum_{k=0}^{n-1} X^k$,
   $$P_n := \operatorname{Res}(G_n, Q_n, n, n-1) \equiv r_b \pmod 8, \qquad (r_4, r_5, r_6, r_7) = (3, 7, 1, 5).$$

4. **Discriminant Non-Squareness Corollaries**:
   - `not_isSquare_discr_of_dyadic_mod_eight`: For all $n \ge 9$ with $n \equiv 1 \pmod 4$ and $n \cdot r_b \not\equiv 1 \pmod 8$ (three of the four dyadic quarters in each congruence class mod 8), $\operatorname{disc}(F_n) \notin (\mathbb{Q}^\times)^2$.
   - `not_isSquare_discr_of_odd_square_three_quarters`: For all odd $s \ge 3$ with $n = s^2$ and $b = \lfloor s^2 / 2^{e-2} \rfloor \ne 6$ (all odd squares outside the third dyadic quarter), $\operatorname{disc}(F_{s^2}) \notin (\mathbb{Q}^\times)^2$.

## 2. Why $p = 2$ Is Sharp and What Remains Open

The remaining open core of Yamamura's Conjecture (combining with $A_n \le \operatorname{Gal}(F_n/\mathbb{Q})$ and $n \not\equiv 1 \pmod 4$ results) is proving $\operatorname{disc}(F_n) \notin (\mathbb{Q}^\times)^2$ for **odd squares $n = s^2$ in the third dyadic quarter** $b = 6$, i.e., $n = s^2 \in [\frac{3}{2} 2^e, \frac{7}{4} 2^e)$ (e.g., $n = 25, 49, 441, 841, 1681, \dots$).

Key obstructions in this remaining $b = 6$ case:
- **Sharpness at $p = 2$ and $\infty$**: For every $b = 6$ odd square $n = s^2$, $\operatorname{disc}(F_n) > 0$ (square in $\mathbb{R}$) and $n \cdot P_n \equiv 1 \pmod 8$ (square in $\mathbb{Q}_2$ by Hensel's lemma). Higher 2-adic moduli (mod 16, 32, ...) cannot rule out 2-adic squares.
- **Fixed-prime CRT barrier**: Proof candidates in separate PRs (e.g., Draft PR #87) propose that for any finite set of primes $S$, there exist infinitely many $b = 6$ odd squares $n = s^2$ for which $\operatorname{disc}(F_n)$ is a square in $\mathbb{Q}_p$ for all $p \in S \cup \{2, \infty\}$. Independently verified at $n = 49$: $P_{49}$ is a nonzero square modulo every odd prime $p \le 17$ (and $49 P_{49} \equiv 1 \pmod 8$), while $P_{49} \equiv 3 \pmod{19}$ is a quadratic non-residue mod $19$.
- **Fixed-band prime-search barrier**: Searching for a non-square witness prime in a prescribed band such as $(n/3, n/2]$ succeeds empirically for most small odd squares (aside from singular cases such as $n = 25, p = 11$), but a bound on the least quadratic non-residue does not ensure a witness prime in that interval.

## 3. Most Promising Next Directions

1. **Variable ($n$-dependent) prime witnesses**: Identify a prime $p = p(n)$ constructed directly from $n$ (such as a prime factor of $G_n(1) = L_n (1 + H_n)$, $n \pm c$, or a cyclotomic factor of $\Phi_d(X) \mid X^n - 1$) where $v_p(P_n)$ is odd or $\left(\frac{P_n}{p}\right) = -1$ can be proved without invoking least non-residue bounds.
2. **Cyclotomic factorization of $\operatorname{Res}(X^n - 1, G_n)$**: Since $X^n - 1 = \prod_{d \mid n} \Phi_d(X)$ and $P_n = \prod_{1 < d \mid n} \operatorname{Res}(\Phi_d, G_n) = \prod_{1 < d \mid n} N_{\mathbb{Q}(\zeta_d)/\mathbb{Q}}(G_n(\zeta_d))$, for composite $s$ the norm factors $N_{\mathbb{Q}(\zeta_d)/\mathbb{Q}}(G_n(\zeta_d))$ separate cleanly by divisor $d \mid s^2$; studying their 2-adic and odd-$p$-adic norms may yield obstructions when $s$ has multiple prime factors or $n = p^{2k}$.
3. **Direct Galois-group / inertia obstruction**: Bypassing local squareness of $\operatorname{disc}(F_n)$ by analyzing wild/tame inertia groups in $\operatorname{Gal}(F_n/\mathbb{Q})$ at primes dividing $P_n$ (seeking an odd permutation directly, e.g., a transposition from a single simple double root mod $p$, which is equivalent to an odd valuation $v_p(P_n)$ at some prime $p \nmid n L_n$).
