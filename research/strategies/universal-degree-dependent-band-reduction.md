# Universal degree-dependent band reduction for odd-square discriminants

Refs #1, #535, #536, #538, #539, #541, #542, #543. Mathematical exploration and barrier analysis; no `Yamamura/Target.lean`, `Yamamura/Result.lean`, `research/proof_graph.json`, `STATUS.md`, workflow, or verifier changes.

## Setup and notation

Let $n = s^2$ be an odd square ($s \ge 5$, so $n \ge 25$ and $n \equiv 1 \pmod 8$). Write $D_n = \operatorname{lcm}(1, \dots, n)$ and $A_n(X) = D_n F_n(X) \in \mathbb{Z}[X]$. From PR #539 (`TruncatedLogConductorProduct.conductorProduct_eq_actual_discriminant` and `discr_not_isSquare_of_odd_conductorProduct`), for odd square $n$:

$$P_n := \prod_{1 < d \mid n} R_d = D_n^{n-1} \frac{\operatorname{disc}(F_n)}{n}, \qquad R_d := \left|\operatorname{Res}(\Phi_d, A_n)\right| = \left|N_{\mathbb{Q}(\zeta_d)/\mathbb{Q}}(A_n(\zeta_d))\right| \in \mathbb{Z}_{>0},$$

and $\operatorname{disc}(F_n) \in (\mathbb{Q}_p^\times)^2$ for all primes $p$ if and only if $P_n$ is a square in $\mathbb{Z}_{>0}$ (since $\operatorname{disc}(F_n) > 0$ for $n \equiv 1 \pmod 4$, and both $D_n^{n-1}$ and $n = s^2$ are rational squares).

For any $m \ge 1$, define the truncated reciprocal polynomial

$$K_m(X) := \sum_{t=1}^{m} \frac{X^{t-1}}{t} \in \mathbb{Q}[X].$$

## Theorem 1: Unconditional elimination of $(n/2, n]$ and trivial fixed-prime classes

For every odd square $n = s^2 \ge 25$:

1. **Above-$n/2$ primes ($p \in (n/2, n]$, $p \nmid n$).** Since $n/2 < p \le n$, we have $v_p(D_n) = 1$ and $m_p = \lfloor n/p \rfloor = 1$. Hence $A_n(X) \equiv \frac{D_n}{p} X^p \pmod p$. For every $1 < d \mid n$, $\gcd(p, d) = 1$, so $R_d \equiv \left(\frac{D_n}{p}\right)^{\phi(d)} \not\equiv 0 \pmod p$. Since $\phi(d)$ is even, $v_p(P_n) = 0$ and $P_n$ is a square modulo $p$. Thus **no prime $p \in (n/2, n]$ with $p \nmid n$ can be a witness**.
2. **Prime-square degrees ($n = q^2$ with $q$ prime, $n \in Q_3$).**
   - At $p = 2$: $P_n \equiv 1 \pmod 8$, so $\operatorname{disc}(F_n) \in (\mathbb{Q}_2^\times)^2$.
   - At $p = q$: $v_q(D_n) = 2$ and $A_n(X) \equiv \frac{D_n}{q^2} X^{q^2} \pmod q$, so $R_q \equiv 1 \pmod q$ and $R_{q^2} \equiv 1 \pmod{q^2}$ (by PR #535/#536), hence $v_q(P_n) = 0$ and $P_n \equiv 1 \pmod q$, so $\operatorname{disc}(F_n) \in (\mathbb{Q}_q^\times)^2$.
   - At $p = 3$ (note $q \ne 3$ since $9 \in Q_1$): either $m_3 = 1$ (giving $P_n \equiv 1 \pmod 3$ by the same leading-layer reduction) or $m_3 = 2$ (giving $P_n \equiv \frac{2^n+1}{3} \equiv n = q^2 \equiv 1 \pmod 3$). Thus $3$ is never a witness when $3 \nmid n$.
   - At $p = 5$ in Band 2 ($2 \cdot 5^e \le n < 3 \cdot 5^e$, $5 \nmid n$): since $n \equiv 1 \pmod 4$, $2^n \equiv 2 \pmod 5$, so $\frac{2^n+1}{3} \equiv 1 \pmod 5$.

Consequently, for any prime square $n = q^2 \in Q_3$, every witness prime $p$ must satisfy either $7 \le p \le n/2$ (with $m_p \ge 2$) or $p > n$.

## Theorem 2: Universal degree-dependent Band-2 criterion on $(n/3, n/2]$

For every odd square $n = s^2 \ge 25$, define

$$\mathcal{P}_2(n) := \{p \text{ prime} : n/3 < p \le n/2\}.$$

1. **Automatic coprimality and nonemptiness.** Since $n \ge 25 > 9$, every $p \in \mathcal{P}_2(n)$ satisfies $p > n/3 > \sqrt{n} = s$, so $p \nmid n$ holds automatically. Moreover, $\mathcal{P}_2(25) = \{11\}$, $\mathcal{P}_2(49) = \{17, 19, 23\}$, and for $n \ge 75$ ($n/3 \ge 25$), Nagura's theorem guarantees primes in $(n/3, \frac{2}{5}n)$ and $(\frac{2}{5}n, \frac{12}{25}n) \subset (n/3, n/2]$, so $\mathcal{P}_2(n) \ne \emptyset$ for **every** odd square $n \ge 25$.
2. **Exact Band-2 congruence.** For every $p \in \mathcal{P}_2(n)$, we have $v_p(D_n) = 1$, $m_p = 2$, and $A_n(X) \equiv u_p X^p (1 + \frac{1}{2} X^p) \pmod p$ where $u_p = D_n / p \not\equiv 0 \pmod p$. Since $\gcd(p, d) = 1$ for all $d \mid n$, Frobenius $X \mapsto X^p$ permutes the primitive $d$-th roots of unity, and $\prod_{\zeta \in \mu_d^*} \zeta = 1$ ($d > 2$). Multiplying over all $1 < d \mid n$ (where $\sum_{1<d\mid n} \phi(d) = n - 1$ is even) gives:

   $$P_n \equiv \left(\frac{u_p}{2}\right)^{n-1} \prod_{1 < d \mid n} \Phi_d(-2) = \left(\frac{u_p}{2}\right)^{n-1} \frac{2^n + 1}{3} \pmod p.$$

   - **Non-divisible case ($p \nmid \frac{2^n+1}{3}$):** $v_p(P_n) = 0$, and $\operatorname{disc}(F_n) \notin (\mathbb{Q}_p^\times)^2$ if and only if $\left(\frac{(2^n+1)/3}{p}\right) = -1$. Whenever this holds, PR #536/#541 additionally yields an odd-valuation rational prime $r > p$ with $(r/p) = -1$ and $v_r(P_n)$ odd.
   - **Divisible case ($p \mid \frac{2^n+1}{3}$):** Let $d = \operatorname{ord}_p(-2)$. Then $1 < d \mid n$, $p \equiv 1 \pmod d$, and $\Phi_\delta(-2) \not\equiv 0 \pmod p$ for every divisor $\delta \mid n$ with $\delta \ne d$ ($\delta > 1$). Hence $p \nmid R_\delta$ for all $\delta \ne d$, so $v_p(P_n) = v_p(R_d)$. Because $p \equiv 1 \pmod d$, $p$ splits completely in $\mathbb{Q}(\zeta_d)$, and the unique prime ideal $\mathfrak{p} \mid p$ with $A_n(\zeta_d) \equiv 0 \pmod{\mathfrak{p}}$ is determined by $\zeta_d \equiv -2 \pmod{\mathfrak{p}}$. Letting $\omega_p \in \mathbb{Z}_p$ be the unique Hensel lift of $-2 \pmod p$ satisfying $\omega_p^d = 1$, we have

     $$v_p(P_n) = v_p\big(A_n(\omega_p)\big).$$

     In particular, if $A_n(\omega_p) \not\equiv 0 \pmod{p^2}$, then $v_p(P_n) = 1$ (odd) and $\operatorname{disc}(F_n) \notin (\mathbb{Q}_p^\times)^2$. (This occurs e.g. at $n = 25, p = 11$ with $d = 5$ and $A_{25}(\omega_{11}) \equiv 44 \pmod{121}$, and at $n = 6889, p = 2657$ with $d = 83$ and $A_{6889}(\omega_{2657}) \equiv 868839 \pmod{2657^2}$.)

## Theorem 3: Universal Band-$m$ reduction ($2 \le m \le s - 2$)

For every odd square $n = s^2 \ge 25$, every integer $m$ with $2 \le m \le s - 2$, and every prime $p \in (n/(m+1), n/m]$:
1. $p > \frac{s^2}{m+1} \ge \frac{s^2}{s-1} > s$, so $p \nmid n$ automatically.
2. $v_p(D_n) = 1$, $m_p = m$, and $A_n(X) \equiv u_p X^p K_m(X^p) \pmod p$.
3. Taking the resultant against $\frac{X^n - 1}{X - 1} = \prod_{1 < d \mid n} \Phi_d(X)$ gives

   $$P_n \equiv u_p^{n-1} \operatorname{Res}\left(\frac{X^n - 1}{X - 1}, K_m(X)\right) \pmod p,$$

   where $u_p^{n-1}$ is a nonzero square modulo $p$.

## Theorem 4: Unconditional nonsquareness of $M_n = \frac{2^n+1}{3}$ and global consequence

For every odd $n \ge 3$, $2^n + 1 \equiv 1 \pmod 8$ (for $n \ge 3$), so $3 M_n \equiv 1 \pmod 8 \implies M_n \equiv 3 \pmod 8$. Hence $M_n$ is unconditionally nonsquare. By Theorem 2, assuming $\operatorname{disc}(F_n) \in (\mathbb{Q}_p^\times)^2$ for all primes $p$ forces

$$\forall p \in \mathcal{P}_2(n), \qquad \left(\frac{M_n}{p}\right) \in \{0, +1\}.$$

## Remaining obstruction

See `research/failures/band-two-least-nonresidue-barrier.md` for why forcing $\left(\frac{M_n}{p}\right) = -1$ on $\mathcal{P}_2(n)$ using generic modulus bounds hits the least quadratic nonresidue wall ($\max \mathcal{P}_2(n) \le n/2 = O(\log M_n)$, below even the GRH bound $O((\log M_n)^2) = O(n^2)$).

## Verification

Exact Python/SymPy checks (`Yamamura/Research/check_universal_band_reduction.py`) pass for:
- All primes $p \le n$ ($p \nmid n$) at $n = 25, 49$ against the full integer resultant product $P_n$.
- Single-conductor valuation $A_n(\omega_p) \pmod{p^2}$ at $(n, p) = (25, 11)$ and $(6889, 2657)$.
- Nonemptiness and automatic coprimality of $\mathcal{P}_2(n)$ for all $Q_3$ odd squares up to $s = 199$.
- $M_n \equiv 3 \pmod 8$ and $P_n \pmod 8$ across $Q_1, Q_2, Q_3, Q_4$.
- Lean verification: Lean 4.36.0 now compiles `Yamamura.Research.UniversalBandReduction` with no `sorry`: kernel-checked controlling-quotient arithmetic, divisible Band-2 root-order certificates, binary/Band-2 dimensions, and exact replay dimensions. The full resultant-product comparison, Hensel refinement, universal band reduction, analytic least-nonresidue barrier, and actual discriminant bridge remain unformalized. PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully.

## Lean verification status

`Yamamura.Research.UniversalBandReduction` compiles under Lean 4.36 and is kernel-checked: the universal residue input `2^n ≡ 8 mod 24` for odd `n = 3 + 2k`, the unconditional Theorem-4 input — the controlling quotient `M_n = (2^n+1)/3` is `3 mod 8` at every odd `n ≥ 3`, the Band-2 coprimality input `band_two_prime_not_dvd` (primes above `s²/3` cannot divide `s²`), plus the exact controlling quotient and divisible Band-2 order certificates. Registered as graph node `universal-band-reduction-input`. The full resultant-product comparison, Hensel refinement, and analytic least-nonresidue barrier remain unformalized.
