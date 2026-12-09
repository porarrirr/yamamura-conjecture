# 2-Adic Mod-8 Discriminant Theorem & Structural Obstructions for Yamamura's Conjecture

## 1. Kernel-Verified Formal Progress (`Yamamura/Research/TwoAdicDiscriminant.lean`)

We formalized and kernel-verified (`leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`, replayed via `leanchecker` in `scripts/verify.py`) the full **2-adic mod-8 discriminant theorem** for the truncated logarithmic polynomial $F_n(X) = 1 + \sum_{k=1}^n X^k/k$:

1. **`discr_truncatedLog_eq`**:
   $$L_n^{n-1} \operatorname{disc}(F_n) = (-1)^{n(n-1)/2} \cdot n \cdot \operatorname{Res}(G_n, L_n F_n),$$
   where $L_n = \operatorname{lcm}(1, \dots, n)$ and $G_n(X) = \sum_{k=0}^{n-1} X^k$.
2. **`resultant_X_pow_sub_one_eq_det_circulant`**:
   For any commutative ring $R$ and $g \in R[X]$ with $\deg g \le d < n$, $\operatorname{Res}(X^n - 1, g; n, d) = \det(\operatorname{circ}_n(g))$, proved via Schur complement (`Matrix.det_fromBlocks_one₂₂`) on the Sylvester matrix.
3. **`det_one_add_two_add_four_zmod8`**:
   Over $\mathbb{Z}/8\mathbb{Z}$, for zero-diagonal matrices $A, B$, $\det(I + 2A + 4B) = 1 + 4 \sum_{i < j} A_{ij} A_{ji}$, proved directly from the Leibniz expansion.
4. **`intCriticalProduct_mod_eight`**:
   For all odd $n \ge 9$ with $Q = 2^{\lfloor \log_2 n \rfloor}$,
   $$P_n := \operatorname{Res}(G_n, L_n F_n) \equiv \begin{cases} 3 \pmod 8 & Q \le n < \tfrac{5}{4}Q, \\ 7 \pmod 8 & \tfrac{5}{4}Q \le n < \tfrac{3}{2}Q, \\ 1 \pmod 8 & \tfrac{3}{2}Q \le n < \tfrac{7}{4}Q, \\ 5 \pmod 8 & \tfrac{7}{4}Q \le n < 2Q. \end{cases}$$
5. **Unconditional nonsquareness corollaries**:
   - `not_isSquare_discr_of_two_adic_one_mod_eight`: $\operatorname{disc}(F_n) \notin (\mathbb{Q}^\times)^2$ for all $n \ge 9$ with $n \equiv 1 \pmod 8$ outside $[3Q/2, 7Q/4)$.
   - `not_isSquare_discr_of_two_adic_five_mod_eight`: $\operatorname{disc}(F_n) \notin (\mathbb{Q}^\times)^2$ for all $n \ge 9$ with $n \equiv 5 \pmod 8$ outside $[7Q/4, 2Q)$.
   - `not_isSquare_discr_of_odd_square_outside_hard_quarter`: $\operatorname{disc}(F_{s^2}) \notin (\mathbb{Q}^\times)^2$ for every odd integer $s \ge 3$ whose square $n = s^2$ lies outside $[3Q/2, 7Q/4)$.

This closes the 2-adic square-class formalization obligation that previously remained open in prose-only drafts.

## 2. Core Mathematical Obstructions to Full Resolution

Shokri–Shaffaf–Taleb (2019) prove irreducibility and alternating-group containment, as summarized in [Cullinan and Gajek-Leonard (2025), pp. 1–2](https://math.colgate.edu/~integers/z39/z39.pdf#page=2). In the class $n \equiv 1 \pmod 4$ for $n \ge 9$, the new test leaves degrees $n \equiv 1 \pmod 8$ in the third dyadic quarter $[3Q/2, 7Q/4)$ and degrees $n \equiv 5 \pmod 8$ in the fourth quarter $[7Q/4, 2Q)$. The odd square degrees that this test leaves lie in the third quarter.

- **Higher powers of 2.** For these surviving degrees, $L_n^{n-1}$ is a rational square and the identity gives the same square class as the odd integer $n P_n \equiv 1 \pmod 8$. Every such 2-adic unit is a square in $\mathbb{Q}_2$.
- **Fixed prime sets.** [Draft PR #87](https://github.com/porarrirr/yamamura-conjecture/pull/87) proposes a construction of arbitrarily large odd square degrees with discriminant locally square at every prime in any given finite set.
- **Band-2 witnesses.** For odd square degrees, the Band-2 criterion in [PR #124](https://github.com/porarrirr/yamamura-conjecture/pull/124) yields a witness when an eligible prime $p \in (n/3,n/2)$ has $\left(\frac{(2^n+1)/3}{p}\right)=-1$. A bound on the least quadratic nonresidue does not locate a prime in this interval.
- **Cyclotomic factors.** [PR #73](https://github.com/porarrirr/yamamura-conjecture/pull/73) reports a prime dividing two factors $R_d = \operatorname{Res}(\Phi_d,L_n F_n)$ to odd order at $n=7^6$, so the parity can cancel in their product.

## 3. Most Promising Next Directions

1. **Global/analytic nonsquareness of $P_n$ (non-local methods)**:
   - Exploit the identity $P_n = \prod_{\zeta^n = 1, \zeta \neq 1} (L_n F_n(\zeta))$ via Mahler measure, cyclotomic unit / Stickelberger structure, or global height/Diophantine constraints (Runge's method / Thue–Siegel–Roth / Baker's method / modular curves on $y^2 = P_n$ for structured families like $n = q^2$).
2. **Large-sieve / character-sum bounds across multiple bands simultaneously**:
   - Investigate whether character-sum bounds using several bands can jointly exclude degrees for which each individual band gives no witness.
3. **Formalization milestones**:
   - Formalize the remaining pieces of the Galois reduction in Lean 4: (a) general irreducibility of $F_n(X)$ via Newton polygons, (b) $A_n \le \operatorname{Gal}(F_n/\mathbb{Q})$, and (c) connect with the discriminant-to-Galois bridge so every nonsquareness theorem directly yields $\operatorname{Gal}(F_n/\mathbb{Q}) \simeq S_n$.
