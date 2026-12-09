# Discriminant–Resultant Obstructions, Verified Reductions, and Core Barriers

## 1. Kernel-Verified Lean 4 Modules

Two Lean 4.36.0 modules have been added and verified with zero `sorry`, `-DwarningAsError=true`, full `leanchecker` kernel replay, and standard-axiom audit via `python3 scripts/verify.py`:

### `Yamamura/Research/DiscriminantObstructions.lean`
- **`discr_truncatedLog_eq`**: Exact discriminant–resultant identity for every $n \ge 1$:
  $$L_n^{n-1} \operatorname{disc}(F_n) = (-1)^{\binom{n}{2}} n \cdot P_n, \qquad P_n := \operatorname{Res}_{\mathbb{Z}}(L_n F_n, G_n) \in \mathbb{Z}.$$
- **`intCriticalProduct_mod_band1`** & **`not_dvd_intCriticalProduct_band1`**: For every $n \ge 2$ and every prime $p$ in Band 1 ($n/2 < p \le n$, including $p = n$),
  $$P_n \equiv (-1)^{(n-1)(n-p)} (L_n / p)^{n-1} \not\equiv 0 \pmod{p}.$$
  Unlike Cullinan–Gajek-Leonard (2025, Proposition 1), this avoids eliminating $X^{n-1}$ and works directly for all $p \in (n/2, n]$ (including $p = n - 1$).
- **`not_isSquare_discr_of_mod_four_zero`**: Unconditional proof of $\operatorname{disc}(F_n) \notin \mathbb{Q}^{\times 2}$ for **all** $n \ge 4$ with $n \equiv 0 \pmod 4$ (direct Band-1 check at $p=3$ for $n=4$, and Bertrand's postulate $p \in (n/2, n)$ giving odd $v_p(\operatorname{disc}(F_n)) = -(n-1)$ for $n \ge 8$).
- **`not_dvd_intCriticalProduct_prime_pow`** & **`not_isSquare_discr_of_odd_prime_pow`**: Unconditional proof of Cullinan–Gajek-Leonard Theorem 4 & Corollary 1: for every odd prime $p$ and odd $e \ge 1$, $p \nmid P_{p^e}$ and $\operatorname{disc}(F_{p^e}) \notin \mathbb{Q}^{\times 2}$.
- **`not_isSquare_discr_of_band1_nonsquare`**: For every $n \equiv 1 \pmod 4$ and prime $p \in (n/2, n]$, if $n$ is not a square in $\mathbb{Z}/p\mathbb{Z}$, then $\operatorname{disc}(F_n) \notin \mathbb{Q}^{\times 2}$.
- **`three_mul_intCriticalProduct_mod_band2`** & **`not_isSquare_discr_of_band2_nonsquare`**: Purely algebraic Frobenius proof in $(\mathbb{Z}/p\mathbb{Z})[X]$ (using $(X + 2)^p = X^p + 2$) that for odd $n$ and prime $p \ge 5$ with $2p < n < 3p$ and $n < p^2$,
  $$3 P_n \equiv (L_n / (2p))^{n-1} (2^n + 1) \pmod{p},$$
  hence if $3n(2^n + 1)$ is not a square in $\mathbb{Z}/p\mathbb{Z}$ (for $n \equiv 1 \pmod 4$), then $\operatorname{disc}(F_n) \notin \mathbb{Q}^{\times 2}$.
- **`not_isSquare_discr_49`** & **`not_isSquare_discr_81`**: Kernel-verified odd-square certificates via Band 2 ($p = 19$ for $n = 49$ in the hard dyadic quarter; $p = 37$ for $n = 81$).

### `Yamamura/Research/SignAndPositivity.lean`
- **`intCriticalProduct_ne_zero`**: $P_n \ne 0$ for all $n \ge 1$ (via Bertrand + Band 1).
- **`intCriticalProduct_pos`**: Cullinan–Gajek-Leonard Lemma 1 ($P_n > 0$ for all $n \ge 1$), proved via explicit factorization of $G_n(X)$ over $\mathbb{C}$ into $\prod_{k=1}^{n-1}(X - e^{2\pi i k/n})$, conjugate pairing $k \leftrightarrow n - k$, and strict positivity $F_{2m}(-1) \ge \frac{1}{2m} > 0$.
- **`discr_neg_of_mod_four_two_or_three`** & **`not_isSquare_discr_of_mod_four_two_or_three`**: Unconditional proof that $\operatorname{disc}(F_n) < 0$ (hence not a square) for all $n \equiv 2, 3 \pmod 4$.
- **`not_isSquare_discr_of_mod_four_ne_one`**: Unified formalization of Cullinan–Gajek-Leonard Proposition 1: $\operatorname{disc}(F_n) \notin \mathbb{Q}^{\times 2}$ for **every** $n \ge 2$ with $n \not\equiv 1 \pmod 4$.

## 2. Structural Diagnosis of the Remaining Open Obstruction

Given the published result of Shokri–Shaffaf–Taleb (2019) ($\operatorname{Gal}_{\mathbb{Q}}(F_n) \supseteq A_n$), Yamamura's conjecture for $n \ge 2$ is strictly equivalent to $\operatorname{disc}(F_n) \notin \mathbb{Q}^{\times 2}$. The decomposition group at a place $v$ contains an odd permutation exactly when $\operatorname{disc}(F_n) \notin \mathbb{Q}_v^{\times 2}$.

The remaining class is $n \equiv 1 \pmod 4$. For odd squares, the proposed dyadic classification in [PR #4](https://github.com/porarrirr/yamamura-conjecture/pull/4) singles out the third quarter of each dyadic interval. Two families motivate the remaining investigation:
- **Odd squares** $n = s^2 \in [\frac{3}{2} 2^e, \frac{7}{4} 2^e)$ (where the proposed classification gives $\operatorname{disc}(F_n) \in \mathbb{Q}_2^{\times 2}$, and Band 1 gives $\left(\frac{n}{p}\right) = \left(\frac{s^2}{p}\right) = +1$).
- **Non-square** $n = d t^2 \equiv 1 \pmod 4$ with large squarefree kernel $d$ in the hard dyadic bands.

Why pointwise resolution of all odd squares $n = s^2$ remains open:
1. **Fixed finite prime sets.** For any fixed finite set $S$ of primes, proof candidates in PRs #4–#9, #52, and #87 use CRT and $p$-adic approximation to construct arbitrarily large odd squares $n = s^2$ with $\operatorname{disc}(F_n) \in \mathbb{Q}_p^{\times 2}$ for all $p \in S \cup \{2\}$.
2. **Band-2 witness primes.** For $p \in (n/3, n/2)$, the witness condition is $\left(\frac{3(2^n + 1)}{p}\right) = -1$. A bound on the least quadratic nonresidue does not locate a prime in this interval. PR #87 proposes an obstruction to confining the search to offsets $n - 2p$ of order $\log n$.
3. **Primes $p>n$ dividing $P_n$.** PR #73 reports a prime-power example where the proposed parity isolation fails ($n=7^6$, $p=1411789$). Finding an odd valuation at a prime that divides $P_n$ remains an open approach.

## 3. Next Highest-Priority Obligations

1. **Formalization (discharging known reductions)**:
   - Formalize the Galois–discriminant bridge: `A_n ≤ range (galActionHom (truncatedLog n) ℂ) → ¬ IsSquare (truncatedLog n).discr → Nonempty ((truncatedLog n).Gal ≃* Equiv.Perm (Fin n))`.
   - Formalize general irreducibility and $A_n \le \operatorname{Gal}_{\mathbb{Q}}(F_n)$ (Shokri–Shaffaf–Taleb 2019, via Newton polygons).
   - Formalize the 2-adic square-class theorem covering $n \equiv 1 \pmod 8$ in $[2^e, \frac{3}{2} 2^e)$.
2. **Mathematical research (open core)**:
   - Global (non-local) obstructions to $P_n = Y^2$ or simultaneous multi-band character-sum lower bounds over all bands $2 \le m \le \sqrt{n}$ combined.
   - Completing all non-square $n = d t^2 \equiv 1 \pmod 4$ beyond small-kernel Burgess/Siegel–Walfisz ranges.
