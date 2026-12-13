# Non-square degrees under explicit estimates (#252)

[Integration task #872](https://github.com/porarrirr/yamamura-conjecture/issues/872) uses
[EffectiveGrhNonsquare.lean](../../Yamamura/Research/EffectiveGrhNonsquare.lean).
Its conclusion is a first-band prime witness for composite nonsquares congruent to 1 modulo 4.
The input estimates `SchoenfeldPsiBound` and `GrenieMolteniQuadBound` remain explicit.
The full discriminant and Galois conclusions below also use the other degree cases and the Galois reduction.
The [alternative route](route-audit.md) has separate hypotheses.

## 1. Main Conditional Result

**Theorem (Effective GRH Theorem for all nonsquare degrees).**
Assume the Generalized Riemann Hypothesis (GRH) holds for the Dedekind zeta functions $\zeta_K(s)$ of all real quadratic fields $K = \mathbb{Q}(\sqrt{d})$ with squarefree $d > 1$, $d \equiv 1 \pmod 4$. Then for **every** nonsquare integer $n \ge 2$,
$$\operatorname{disc}(F_n) \notin (\mathbb{Q}^\times)^2.$$
Combined with the known irreducibility and alternating-group containment $A_n \subseteq \operatorname{Gal}(F_n/\mathbb{Q})$ for all $n \ge 1$ (and the trivial $n = 1$ case), Yamamura's conjecture holds under this GRH assumption for **every positive integer $n$ that is not an odd square**.

(Combining further with the unconditional dyadic mod-8 classification of PR #4–#9, the only remaining open degrees under GRH are odd squares $n = s^2$ lying in the third dyadic quarter $[3Q/2, 7Q/4)$ where $Q = 2^{\lfloor \log_2 n \rfloor}$.)

### Why this is new relative to #16, #28, #34
PR #16 noted qualitatively that Dirichlet GRH excludes all *sufficiently large* nonsquare $n \equiv 1 \pmod 4$ without an explicit threshold, while #28 and #34 gave unconditional exclusion for small kernels $d \le n^\delta$ without explicit constants. Here we apply the explicit Dedekind prime ideal theorem of Grenié–Molteni (2016) directly to $K = \mathbb{Q}(\sqrt{d})$, yielding the sharp explicit threshold $N_0 = 53{,}667$ and closing the entire finite remainder $n < 53{,}667$ with zero exceptions.

## 2. Complete Proof

1. **Reduction to composite nonsquare $n \equiv 1 \pmod 4$.**
   - If $n \not\equiv 1 \pmod 4$, then $\operatorname{disc}(F_n) \notin (\mathbb{Q}^\times)^2$ unconditionally (Cullinan–Gajek-Leonard 2025, Prop. 1; formalized in PR #151).
   - If $n \equiv 1 \pmod 4$ is prime (or an odd prime power), then $\operatorname{disc}(F_n) \notin (\mathbb{Q}^\times)^2$ unconditionally (Cullinan–Gajek-Leonard 2025, Thm. 1; formalized in PR #151).
   - Thus assume $n \equiv 1 \pmod 4$ is a composite nonsquare. Write $n = d t^2$ uniquely with squarefree odd $d > 1$ and odd $t \ge 1$. Since $t^2 \equiv 1 \pmod 4$, we have $d \equiv 1 \pmod 4$ and $d \le n$.

2. **Band $m = 1$ local witness criterion.**
   For any prime $p \in (n/2, n)$, since $n$ is composite and $p > n/2$, we automatically have $p \nmid n$ (hence $p \nmid d$). By the Band $m = 1$ resultant congruence (PR #16, formalized in PR #151), $v_p(\operatorname{disc}(F_n)) = -(n-1)$ is even and the $p$-adic unit square class equals $\left(\frac{n}{p}\right) = \left(\frac{d}{p}\right)$. Hence it suffices to show that there exists a prime $p \in (n/2, n)$ with $\left(\frac{d}{p}\right) = -1$.

3. **Explicit GRH contradiction for all $n \ge 53{,}667$.**
   Suppose for contradiction that $\left(\frac{d}{p}\right) = +1$ for every prime $p \in (n/2, n)$. Let $K = \mathbb{Q}(\sqrt{d})$. Because $d > 1$ is squarefree with $d \equiv 1 \pmod 4$, we have $n_K = 2$ and $\Delta_K = d \le n$. Every prime $p \in (n/2, n)$ splits completely in $K$, contributing $2 \log p$ to $\psi_K(n) - \psi_K(n/2)$. Since every term in $\psi_K$ is nonnegative,
   $$\psi_K(n) - \psi_K(n/2) \ge 2\big(\theta(n) - \theta(n/2)\big).$$
   By the elementary Chebyshev bound $\theta(x) < (\log 4)x$ (valid for all $x > 0$),
   $$\big(\psi(n) - \psi(n/2)\big) - \big(\theta(n) - \theta(n/2)\big) = \sum_{\substack{n/2 < p^k \le n \\ k \ge 2}} \log p \le \sum_{k=2}^{\lfloor \log_2 n \rfloor} \theta(n^{1/k}) < (\log 4)\big(\sqrt{n} + (\log_2 n) n^{1/3}\big).$$
   Assume $n \ge 500$ (so $n/2 \ge 250 > 100 > 73.2$). Since $\zeta_K(s) = \zeta(s) L(s, \chi_d)$ satisfies GRH, both $\zeta_K$ and $\zeta$ satisfy RH/GRH:
   - By Schoenfeld (1976, Thm. 10; cited as eq. (1.1) in Grenié–Molteni 2016), $|\psi(x) - x| \le \frac{1}{8\pi}\sqrt{x}\log^2 x$ for $x \ge 73.2$.
   - By Grenié–Molteni (2016, Cor. 1.2, eq. (1.5)), for all $x \ge 100$,
     $$|\psi_K(x) - x| \le \sqrt{x}\left[\left(\frac{\log x}{2\pi} + 2\right)\log \Delta_K + \left(\frac{\log^2 x}{8\pi} + 2\right)n_K\right].$$
   Combining the lower bound on $2(\theta(n) - \theta(n/2))$ and the upper bound on $\psi_K(n) - \psi_K(n/2)$ (using $\Delta_K = d \le n$ and $n_K = 2$) yields a contradiction whenever
   $$\frac{\sqrt{n}}{2} > E(n),$$
   where
   $$E(n) := \left(\frac{\log n}{2\pi}+2\right)\log n + \frac{\log^2 n}{4\pi} + 4 + \frac{1}{\sqrt{2}}\left[\left(\frac{\log(n/2)}{2\pi}+2\right)\log n + \frac{\log^2(n/2)}{4\pi} + 4\right] + \frac{\log^2 n}{4\pi} + \frac{\log^2(n/2)}{4\pi\sqrt{2}} + 2(\log 4)\left(1 + \frac{\log_2 n}{n^{1/6}}\right).$$
   Dividing by $\sqrt{n}/2$, every term of $E(n)/\sqrt{n}$ has the form $c(\log x)^k/\sqrt{n}$ ($k \in \{0,1,2\}$, $x \in \{n, n/2\}$) or $c (\log_2 n)/n^{2/3}$, all of which are strictly decreasing for $n \ge 500$ (since $\log(n/2) \ge \log 250 > 4$ and $\log n \ge \log 500 > 6$). Direct evaluation gives
   $$\frac{\sqrt{53667}}{2} \approx 115.830695 > 115.830276 \approx E(53667),$$
   so the contradiction holds for all $n \ge 53{,}667$.

4. **Exhaustive finite verification for $n < 53{,}667$.**
   The archived #178 script verifies that all $10{,}577$ composite nonsquare integers $n \equiv 1 \pmod 4$ with $n < 53{,}667$ have a prime $p \in (n/2, n)$ satisfying $\left(\frac{n}{p}\right) = -1$ (with zero exceptions; in fact $p - \lfloor n/2 \rfloor \le 141$ across the entire range).

## 3. Why Odd Squares $n = s^2$ Hit a Fundamental GRH Barrier

For odd squares $n = s^2$:
- Band $m = 1$ is identically $+1$ ($\left(\frac{s^2}{p}\right) = +1$).
- In Band $m = 2$ ($n/3 < p \le n/2$), the local square class is $\left(\frac{C_n}{p}\right)$ where $C_n = (2^n + 1)/3$ (shown nonsquare for odd $n = s^2 > 1$ in PR #141). However, its squarefree kernel $D_2 = \operatorname{sf}(C_n)$ typically has $\log D_2 \asymp n$. Even under GRH, the error term in $\psi_{\mathbb{Q}(\sqrt{D_2})}(n/2) - \psi_{\mathbb{Q}(\sqrt{D_2})}(n/3)$ scales as $\sqrt{n} \log n \log D_2 \asymp n^{3/2} \log n$, which overwhelms the main term $n/6$.
- More generally, for any $p \le n$ in Band $m = \lfloor n/p \rfloor$, the resultant $B_m(n) = \operatorname{Res}(G_n, H_m)$ has height $\log |B_m(n)| \asymp n$, so the available prime window $p \le n/m$ sits at the logarithmic scale $\log D_m$ rather than the GRH scale $(\log D_m)^2$.
- Combined with the fixed-prime/fixed-band obstruction of PR #142, a pointwise proof for all odd squares $n = s^2 \in [3Q/2, 7Q/4)$ requires either:
  1. a **global arithmetic/Diophantine argument** on $P_n = M^2$ that does not isolate a single prime witness via generic character-sum bounds, or
  2. an arithmetic mechanism exploiting the **joint structure** of the family $\{B_m(n)\}_{m \ge 2}$ (or the cyclotomic factorization $P_n = \prod_{d \mid n, d > 1} P_{n, d}$) rather than treating each $\chi_{D_m}$ as a generic quadratic character of conductor $\exp(\Theta(n))$.

## 4. Verification & Reproducibility

- The historical Python check is [in the #178 snapshot](https://github.com/porarrirr/yamamura-conjecture/blob/8dd5380f8b4faa18c53fd83826984ce7b4570a18/Yamamura/Research/check_effective_grh_nonsquare.py). For the current Lean proof run `lake build Yamamura.Research.EffectiveGrhNonsquare`.
- Independent exact SymPy resultant cross-check on 15 composite nonsquare degrees $n \in [21, 145]$ confirms $v_p(\operatorname{disc}(F_n)) = -(n-1)$ and unit Legendre symbol $-1$.
- Lean 4 formalization & kernel verification (**PASS**, Lean v4.36.0):
  - `Yamamura/Research/EffectiveGrhNonsquare.lean`: full formalization of the analytic proof (`effectiveGrhBandOneWitness_of_bounds`, `E_lt_sqrt_div_two`, `antitoneOn_E_div_sqrt`, `psi_sub_theta_le_log4_bound`, `two_mul_theta_sub_le_psiQuad_sub`, and `all_composite_nonsquare_band_one_witness_of_grh_bounds`) taking only `SchoenfeldPsiBound` and `GrenieMolteniQuadBound` as explicit `Prop` hypotheses.
  - `Yamamura/Research/EffectiveGrhNonsquareFinite.lean`: unconditional kernel-checked proof (`finite_range_band_one_witness`) covering all 13,301 nonsquare `n ≡ 1 (mod 4)` with `n < 53,667` using a 67-prime hitting set and a depth-11 binary-tree Euler-criterion reducer (zero `native_decide`, zero `sorry`, zero custom axioms).
  - Verified with `python3 scripts/verify.py` (including `leanchecker --verbose` replay of all project modules and `Audit.lean`) and `python3 -m unittest discover -s tests` (8/8 OK); `#print axioms` confirms dependence only on `[propext, Classical.choice, Quot.sound]`.

## References

- J. Cullinan and R. Gajek-Leonard, *On the Discriminants of Truncated Logarithmic Polynomials*, INTEGERS 25 (2025), #A39.
- L. Grenié and G. Molteni, *Explicit versions of the prime ideal theorem for Dedekind zeta functions under GRH*, Math. Comp. 85 (2016), no. 298, 889–906 (arXiv:1312.4463v4).
- L. Schoenfeld, *Sharper bounds for the Chebyshev functions $\theta(x)$ and $\psi(x)$. II*, Math. Comp. 30 (1976), 337–360.
