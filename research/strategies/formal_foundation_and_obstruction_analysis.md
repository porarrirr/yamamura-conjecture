# Formal Foundation and Obstruction Analysis for Yamamura's Conjecture

## 1. Lean 4 results

The two modules under `Yamamura/Research/` use Lean and Mathlib v4.36.0. The proof graph records the checked declarations.

1. **`Yamamura.Research.ComplexConjugation`**:
   - **Basic invariants**: `truncatedLog_natDegree`, `truncatedLog_ne_zero`, `truncatedLog_leadingCoeff`, and `truncatedLog_derivative` ($F_n'(X) = \sum_{k=0}^{n-1} X^k$).
   - **Bounds on real roots for $n \ge 1$**:
     - `truncatedLog_eval_pos_of_even`, `truncatedLog_no_real_roots_of_even`, `truncatedLog_card_real_roots_eq_zero_of_even`: for every even $n = 2m > 0$, $F_n(x) \ge F_n(-1) > 0$ for all $x \in \mathbb{R}$ (zero real roots).
     - `truncatedLog_strictMono_of_odd`, `truncatedLog_card_real_roots_le_one_of_odd`: for every odd $n = 2m + 1$, $F_n$ is strictly increasing on $\mathbb{R}$ (at most one real root).
   - **Direct complex-conjugation odd permutation (no discriminant computation required)**:
     - `sign_of_sq_eq_one`: any involution $\sigma$ satisfies $\operatorname{sign}(\sigma) = (-1)^{|\operatorname{support}(\sigma)|/2}$.
     - `exists_odd_gal_of_mod_four`: for all $n \equiv 2, 3 \pmod 4$, if $F_n$ is separable, complex conjugation defines an odd permutation in $\operatorname{Gal}_{\mathbb{Q}}(F_n)$.
     - `gal_equiv_perm_of_alternating_le_and_odd` and `yamamura_of_mod_four_of_alternating`: conditional reduction showing that separability and $A_n \le \operatorname{Gal}_{\mathbb{Q}}(F_n)$ imply $\operatorname{Gal}_{\mathbb{Q}}(F_n) \simeq S_n$ for all $n \equiv 2, 3 \pmod 4$.
   - **Unconditional base cases**: `yamamura_one`, `yamamura_two`, and `yamamura_three` (using $p=3$ Eisenstein irreducibility of $6 F_3(X) = 2X^3 + 3X^2 + 6X + 6$ and `galActionHom_bijective_of_prime_degree'`).

2. **`Yamamura.Research.PAdicBandReduction`**:
   - Defines `lcmRange n` ($L_n = \operatorname{lcm}\{1, \dots, n\}$), `clearedTruncatedLog n` ($\widetilde{F}_n(X) = L_n F_n(X) \in \mathbb{Z}[X]$), and `harmonicBandPoly p m` ($H_m(Y) = \sum_{j=1}^m j^{-1} Y^{j-1} \in \mathbb{F}_p[Y]$).
   - Proves `clearedTruncatedLog_map_rat`, `prime_pow_dvd_lcmRange`, `prime_not_dvd_lcmRange_div_pow`, and the general $p$-adic band congruence `clearedTruncatedLog_mod_p`: for any prime $p$, $e \ge 1$, and $p^e \le n < p^{e+1}$ with $m = \lfloor n / p^e \rfloor$,
     $$\widetilde{F}_n(X) \bmod p = (L_n / p^e \bmod p) \cdot X^{p^e} H_m(X^{p^e}) \in \mathbb{F}_p[X].$$
   - Corollaries `clearedTruncatedLog_mod_p_band_one` ($m = 1$) and `clearedTruncatedLog_mod_p_band_two` ($m = 2$, $p \ge 3$), providing a shared polynomial congruence for prime-band local discriminant arguments, including PR #2.

## 2. Identification of the Core Mathematical Obstructions

Because $F_n$ is irreducible over $\mathbb{Q}$ with $\operatorname{Gal}_{\mathbb{Q}}(F_n) \supseteq A_n$ (Shokri–Shaffaf–Taleb 2019), Yamamura's conjecture for $n > 1$ is equivalent to $\operatorname{disc}(F_n) \notin (\mathbb{Q}^\times)^2$, i.e. $\exists v \in \{\infty, 2, 3, 5, \dots\}$ with $\operatorname{disc}(F_n) \notin (\mathbb{Q}_v^\times)^2$. The stated equivalence uses the published irreducibility and alternating-group containment results. The Lean modules formalize the results listed in Section 1. [Cullinan and Gajek-Leonard (2025), pp. 1–2](https://math.colgate.edu/~integers/z39/z39.pdf#page=2)

The discussion here focuses on $n \equiv 1 \pmod 4$, especially **odd square degrees $n = s^2$** and nonsquare degrees with large squarefree part.

1. **Fixed-prime obstruction (small $p \le B$)**: No finite set of primes covers all odd square degrees; [Draft PR #23](https://github.com/porarrirr/yamamura-conjecture/pull/23) proposes a construction of arbitrarily large odd squares $n$ that are local squares at every $p \le c\sqrt{\log n \log\log n}$.
2. **Large-prime band obstruction ($p \in (n/(m+1), n/m)$)**:
   - For $m = 1$ ($p \in (n/2, n]$), the $p$-adic square class of $\operatorname{disc}(F_n)$ is $[n]$, which is trivial whenever $n = s^2$.
   - For $m = 2$ ($p \in (n/3, n/2)$ and $p>3$), the normalized resultant modulo $p$ is $(2^n + 1)/(3 \cdot 2^{n-1}) \equiv (2^{r+2} + 1)/(3 \cdot 2^{n-1}) \pmod p$ where $r = n - 2p$. The integer $2^n+1$ has size $\exp(\Theta(n))$ while the interval $(n/3, n/2)$ contains only $O(n / \log n)$ primes. A bound on the least quadratic nonresidue alone does not ensure a prime witness in this interval.
3. **Primes $p > n$**: For $p = n + c$ with small $c$, $F_n(X) \bmod p$ differs from $1 + L_p(X) = 1 + \frac{1 - X^p - (1-X)^p}{p} \bmod p$ by $c - 1$ high-degree terms. The supplied research notes report roughly balanced Legendre symbols in tests for $c \in \{2, 4, 6\}$ and $p < 600$. The code and data for this observation are absent from the supplied material.

## 3. Most Promising Next Steps

1. **Formalization track (immediately actionable)**:
   - Connect `PAdicBandReduction.clearedTruncatedLog_mod_p_band_one` to `Polynomial.resultant` to formalize the $n \equiv 0 \pmod 4$ case of Cullinan–Gajek-Leonard's Proposition 1 and the odd prime power case of their Theorem 1 in Lean 4.
   - Formalize the Newton-polygon irreducibility and $A_n$-containment theorem of Shokri–Shaffaf–Taleb (2019), which will immediately combine with `ComplexConjugation.yamamura_of_mod_four_of_alternating` to yield a complete Lean 4 proof of Yamamura's conjecture for all $n \equiv 2, 3 \pmod 4$.
2. **Mathematical track (toward full resolution)**:
   - For nonsquare $n = d t^2 \equiv 1 \pmod 4$, investigate whether combining multiple bands $m = 1, 2, \dots$ or prime-power bands $q = p^e \le n$ can remove GRH in the large-kernel regime $d > n^\delta$.
   - For odd square $n = s^2$, any complete proof must either exploit global arithmetic constraints on $P_n = \prod_{d \mid n, d > 1} N_{\mathbb{Q}(\zeta_d)/\mathbb{Q}}(\widetilde{F}_n(\zeta_d)) = Y^2$ (beyond single-prime local square tests) or find a degree-adaptive family of primes $p(n)$ where the effective conductor of $\operatorname{Res}(G_n, H_m) \bmod p$ collapses below $p^{O(1)}$ (e.g., via $n \bmod \operatorname{ord}_p(\alpha)$ simultaneously across all roots $\alpha$ of $H_m$).
