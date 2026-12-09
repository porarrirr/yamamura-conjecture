# Discriminant Obstruction Analysis and Lean 4 Formal Foundation

## 1. Kernel-Verified Lean 4 Progress (`Yamamura/Research/`)

All four modules below build cleanly under `lake build` (`warningAsError = true`) and pass `python3 scripts/verify.py` (including `leanchecker` kernel replay and forbidden-token checks), without touching `Yamamura/Target.lean`.

- **`Yamamura/Research/Basic.lean`**:
  - Coefficient formulas (`coeff_truncatedLog`, `coeff_truncatedLog_zero`, `coeff_truncatedLog_of_pos_le`, `coeff_truncatedLog_of_gt`), non-vanishing (`truncatedLog_ne_zero`), degree (`natDegree_truncatedLog`), leading coefficient (`leadingCoeff_truncatedLog`), constant term (`eval_zero_truncatedLog`).
  - Derivative identity `derivative_truncatedLog` ($F'_n(X) = \sum_{k=0}^{n-1} X^k$) and `mul_X_sub_one_derivative_truncatedLog` ($(X - 1) F'_n(X) = X^n - 1$).
- **`Yamamura/Research/Separable.lean`**:
  - `no_common_root_truncatedLog` and `separable_truncatedLog : ∀ {n : ℕ}, 0 < n → (truncatedLog n).Separable`.
  - Proved unconditionally via an elementary Bertrand-prime argument: for $n \ge 2$, choose a prime $p \in (n/2, n]$ (`Nat.exists_prime_lt_and_le_two_mul`), let $M = \prod_{1 \le k \le n, k \neq p} k$, and show that if $F_n$ and $F'_n$ shared a root $\alpha$ (necessarily an $n$-th root of unity, hence an algebraic integer), then $p \cdot M F_n(\alpha) = 0$ forces $p \mid M \alpha^p$ in $\mathbb{Z}[\alpha]$, contradicting $\gcd(p, M) = 1$ and $\alpha^n = 1$.
- **`Yamamura/Research/RealRoots.lean`**:
  - Purely algebraic (calculus-free) proofs of:
    - `aeval_derivative_truncatedLog_odd_pos`: $F'_{2m+1}(x) > 0$ for all $x \in \mathbb{R}$.
    - `aeval_truncatedLog_even_pos` and `aeval_truncatedLog_even_ne_zero`: $F_{2m}(x) > 0$ for all $m \ge 1, x \in \mathbb{R}$, using the per-pair inequality $(y^k - 1)/k < (y^{k+1} - 1)/(k+1)$ for $y > 1$ to show $F_{2m}(-y) > F_{2m}(-1) > 0$.
- **`Yamamura/Research/SmallCases.lean`**:
  - Explicit formulas for $F_1, F_2, F_3$, irreducibility of $F_2$ and $F_3$ over $\mathbb{Q}$ (`irreducible_truncatedLog_two`, `irreducible_truncatedLog_three`), and kernel-verified exact target instances:
    - `yamamura_one : Nonempty ((truncatedLog 1).Gal ≃* Equiv.Perm (Fin 1))`
    - `yamamura_two : Nonempty ((truncatedLog 2).Gal ≃* Equiv.Perm (Fin 2))`
    - `yamamura_three : Nonempty ((truncatedLog 3).Gal ≃* Equiv.Perm (Fin 3))` (proved algebraically via the cubic discriminant $\Delta(3 F_3) = -513/4 < 0$ and `IsGalois.fixedField_top`, ruling out $|\mathrm{Gal}(F_3)| = 3$).

---

## 2. Reduction Landscape of Yamamura's Conjecture

By Shokri–Shaffaf–Taleb (2019), $F_n(X)$ is irreducible over $\mathbb{Q}$ and $\mathrm{Gal}_{\mathbb{Q}}(F_n) \supseteq A_n$ for all $n \ge 1$. Thus, for $n>1$, the conjecture $\mathrm{Gal}_{\mathbb{Q}}(F_n) \cong S_n$ is equivalent to showing $\mathrm{disc}(F_n) \notin (\mathbb{Q}^\times)^2$.

By Cullinan & Gajek-Leonard (2025, *INTEGERS* 25, #A39, arXiv:2401.14138), writing $L_n = \mathrm{lcm}(1, \dots, n)$ and $G_n(X) = \sum_{k=0}^{n-1} X^k = F'_n(X)$:
$$\mathrm{disc}(F_n) = (-1)^{\binom{n}{2}} \frac{n}{L_n^{n-1}} P_n, \qquad P_n = \mathrm{Res}(G_n, L_n F_n) \in \mathbb{Z}_{>0}.$$

### Published cases and research candidates
1. **$n \equiv 2, 3 \pmod 4$**: $(-1)^{\binom{n}{2}} = -1$, so $\mathrm{disc}(F_n) < 0$, hence never a rational square. (Equivalently, complex conjugation acts as an odd permutation because $F_n$ has $0$ real roots for even $n$ and $1$ real root for odd $n$.)
2. **$n \equiv 0 \pmod 4$**: Resolved via $p$-adic valuation of $L_n^{n-1}$ and $P_n$ at a Bertrand prime $p \in (n/2, n)$ (Cullinan & Gajek-Leonard 2025).
3. **$n \equiv 1 \pmod 4$, dyadic candidates**: The mod-8 calculation in [draft PR #4](https://github.com/porarrirr/yamamura-conjecture/pull/4) leaves two classes inside $[Q, 2Q)$ ($Q = 2^{\lfloor \log_2 n \rfloor}$):
   - $n \equiv 1 \pmod 8$ in $[3Q/2, 7Q/4)$, and
   - $n \equiv 5 \pmod 8$ in $[7Q/4, 2Q)$.
4. **Non-square $n \equiv 1 \pmod 4$**:
   - In the first degree-dependent prime band $m = 1$ ($p \in (n/2, n)$), the Legendre symbol reduces to $\left(\frac{n P_n}{p}\right) = \left(\frac{n}{p}\right)$.
   - A bound on the least quadratic nonresidue modulo $n$ does not give a witness in $(n/2,n)$. The first-band criterion requires a prime in that interval with $\left(\frac{n}{p}\right)=-1$.
   - [Draft PR #34](https://github.com/porarrirr/yamamura-conjecture/pull/34) proposes a power-saving bound on the number of nonsquare degrees surviving this first-band test.

---

## 3. Core Open Obstruction: Odd Square Degrees in $[3Q/2, 7Q/4)$

The hardest remaining family consists of odd square degrees $n = M^2 \equiv 1 \pmod 8$ in the unresolved 2-adic quarter-band $[3Q/2, 7Q/4)$ ($Q = 2^{\lfloor \log_2 n \rfloor} \ge 16$).

Limits of the local tests for this family:
1. **Fixed prime tests.** For any finite set of primes $S$, the argument proposed in [draft PR #87](https://github.com/porarrirr/yamamura-conjecture/pull/87) constructs arbitrarily large odd squares $n = M^2 \in [3Q/2, 7Q/4)$ for which $n P_n$ is a local square at every $p \in S$.
2. **First degree-dependent band ($m=1$, $p \in (n/2, n)$) fails identically**: $\left(\frac{n P_n}{p}\right) = \left(\frac{M^2}{p}\right) = +1$ for every $p \in (n/2, n)$ with $p \nmid M$.
3. **Second degree-dependent band ($m=2$, $p \in (n/3, n/2)$)**: Writing $r = n - 2p$ (so $r \equiv 3 \pmod 4$ for $n \equiv 1 \pmod 8$), the resultant congruence reduces to:
   $$\left(\frac{n P_n}{p}\right) = \left(\frac{(2^n + 1)/3}{p}\right) = \left(\frac{(2^{r+2} + 1)/3}{p}\right).$$
   Proving unconditionally that every $n = M^2 \in [3Q/2, 7Q/4)$ has some prime $p \in (n/3, n/2)$ making this mixed exponential/Legendre symbol equal to $-1$ is a genuinely hard analytic-number-theory obstruction (even on GRH, the base $(2^{n-2p+2}+1)/3$ varies exponentially with $p$).

### Computational Verification
- Checked all **485** odd square degrees $n = M^2$ ($3 \le M \le 5001$) lying in $[3Q/2, 7Q/4)$:
  - Every $n \neq 25$ has a second-band ($p \in (n/3, n/2)$) witness with $\left(\frac{(2^n + 1)/3}{p}\right) = -1$ within **at most 12 primes** downward from $n/2$.
  - For $n = 25$, $p = 11$ is singular ($11 \mid (2^{25}+1)/3$) and $p = 7$ is a non-square witness.
- An independent sieve and modular-power calculation reproduced the 485 cases and the maximum rank of 12, attained at $n=3{,}352{,}561$ with witness $p=1{,}676{,}041$. An independent Sylvester determinant gave $25P_{25}\equiv 5\pmod 7$, confirming the separate witness. This calculation covers the specified odd-square quarter-band sample.

---

## 4. Most Promising Next Directions

### A. Lean 4 Formalization Milestones (Directly Achievable)
1. **Formalize $n \equiv 2, 3 \pmod 4$ in full**: Combine `aeval_truncatedLog_even_ne_zero` and `aeval_derivative_truncatedLog_odd_pos` (`RealRoots.lean`) with complex conjugation on `p.SplittingField` embedded in `ℂ` to show `Gal(truncatedLog n)` contains an odd permutation (a product of $n/2$ or $(n-1)/2$ disjoint transpositions) for all $n \equiv 2, 3 \pmod 4$, proving `¬ (Gal ≤ A_n)` unconditionally.
2. **Connect the discriminant calculation to the Galois group**: [PR #124](https://github.com/porarrirr/yamamura-conjecture/pull/124) formalizes the resultant identity and the $n \equiv 0 \pmod 4$ nonsquareness argument. The action on the Vandermonde product would connect nonsquareness to an odd Galois permutation.
3. **Formalize irreducibility / $\mathrm{Gal} \supseteq A_n$**: Port the Newton-polygon / Bertrand-prime $p$-cycle argument (Shokri–Shaffaf–Taleb 2019) to obtain full $S_n$ for $n \equiv 2, 3 \pmod 4$ and $n \equiv 0 \pmod 4$.

### B. Mathematical Attack Vectors on the Odd-Square Obstruction
1. **Non-discriminant odd-permutation witness**: Instead of proving $\mathrm{disc}(F_n) \notin \square$, find a prime $p$ (possibly $p \nmid L_n$, or $p \in (n/(m+1), n/m)$ for small $m$) whose Frobenius / inertia element in $\mathrm{Gal}(F_n)$ has an odd cycle type (e.g., an even-length cycle from a Newton polygon segment of even denominator, bypassing the need to evaluate the full Legendre symbol $\left(\frac{n P_n}{p}\right)$).
2. **Higher bands $m \ge 3$ and cyclotomic factorizations**: For $n = M^2$, $G_n(X) = \Phi_n(X) \cdots$ factors via cyclotomic polynomials $\Phi_d(X)$ ($d \mid M^2$, $d > 1$), splitting $P_n = \prod_{d \mid n, d > 1} \mathrm{Res}(\Phi_d, L_n F_n)$. A single factor $\mathrm{Res}(\Phi_d, L_n F_n)$ with odd $q$-adic valuation at a prime $q$ not dividing the other factors would prove $P_n \notin \square$ without needing a quadratic non-residue witness in $m = 2$.
3. **Analytic lower bounds for the $m=2$ character sum**: For fixed $n$, vary $r\equiv3\pmod4$ so that $p=(n-r)/2$ is prime and the quadratic character of $A_r=(2^{r+2}+1)/3$ at $p$ is negative. Quadratic reciprocity gives a congruence condition for each $r$, with the modulus varying with $r$. A uniform estimate over these coupled pairs is the remaining step.
