# Structural Barriers to Purely Group-Theoretic Proofs for Third-Dyadic-Quarter Odd Squares ($n = s^2$, $b = 6$)

- **Affected proof-graph node**: `target` (Issue #1)
- **Role**: Refutation / obstruction analysis accompanying `research/strategies/galois-sign-decoupling-and-multi-shell-clusters.md`
- **Related records**: #117, #132, #143, #227, #232, #236, #237, #242, #243, #248, #249, #257; complements `research/failures/hard-quarter-odd-square-barriers.md` (#248).

## Barrier 1: Subgroup-Closure Barrier (No Multi-Prime Group Synthesis from Even Local Groups)
- **Claim ruled out**: Combining local Galois actions $D_{p_1}, D_{p_2}, \dots, D_{p_k}$ from distinct primes can yield a global group-theoretic contradiction to $\operatorname{Gal}(F_n/\mathbb{Q}) = A_n$ even when each $D_{p_i} \subseteq A_n$.
- **Exact reason**: $A_n$ is a subgroup of $S_n$. If $D_p \subseteq A_n$ for every $p \in S$, then the subgroup $\langle D_p : p \in S \rangle$ they generate is automatically contained in $A_n$. Multiplying permutations from different primes can never synthesize an odd permutation.
- **Consequence**: Any global argument combining multiple primes must invoke a global *arithmetic* relation (such as Minkowski's discriminant bound or Hilbert/quadratic reciprocity) that forbids $\operatorname{disc}(F_n) \in (\mathbb{Q}_p^\times)^2$ from holding simultaneously at all primes.

## Barrier 2: Wild-Inertia and Higher-Ramification Parity Barrier
- **Claim ruled out**: Higher ramification groups $G_{p, i}$ ($i \ge 1$) at odd primes $p$ can directly supply an odd permutation or break parity cancellation between root clusters.
- **Exact reason**: For every odd prime $p$, the wild inertia group $G_{p, 1}$ is a pro-$p$ group of odd order, so every homomorphism $G_{p, 1} \to \{\pm 1\}$ is trivial. Hence $G_{p, i}$ ($i \ge 1$) acts by even permutations on every $D_p$-invariant subset of roots (deep, shallow, regular, or outer). At the unique even prime $p = 2$, the mod-8 dyadic theorem (#227) already proves $D_2 \subseteq A_n$ globally for every odd square $n = s^2$ in $b = 6$.
- **Consequence**: All odd local permutations at odd primes must arise from the tame quotient $D_p / G_{p, 1}$ (tame inertia $\tau_p$ or Frobenius $\operatorname{Frob}_p$).

## Barrier 3: Prime-Square Orbit-Parity Inertia Density Barrier
- **Claim ruled out**: Arbitrary-band singular inertia arguments can operate on a positive-density or prime-independent pool of primes for all hard-quarter odd squares $n = s^2$, or avoid Frobenius-based witnesses.
- **Exact reason**: By Theorem 2A and Theorem 3 of `research/strategies/galois-sign-decoupling-and-multi-shell-clusters.md`, for any odd prime square $n = q^2$ and any odd prime $p \neq q$, every critical center $z \in \mu_{q^2} \setminus \{1\}$ has Frobenius orbit degree $f_z \equiv \operatorname{ord}_q(p) \pmod 2$. Whenever $2 \mid \operatorname{ord}_q(p)$, every orbit contributes $(-1)^{f_z k_z} = +1$ to the tame inertia sign, forcing $I_p(F_{q^2}) \subseteq A_{q^2}$ identically across all bands $m$, all exponents $e \ge 0$, and all singular depths $k_z$.
- **Reproducible evidence**: `python3 Yamamura/Research/check_galois_sign_decoupling.py` (`0.293s`, PASS) verifies hard-quarter prime squares $n = 49 = 7^2$ ($1/2$ of odd primes inertia-even), $n = 841 = 29^2$ ($3/4$ inertia-even), and $n = 12769 = 113^2$ ($15/16$ inertia-even), and verifies against the exact integer resultant $\operatorname{Res}(L_{25} F_{25}, G_{25})$ that all 504 odd primes $p < 5000$ with $2 \mid \operatorname{ord}_5(p)$ have even valuation in $\operatorname{disc}(F_{25})$.
- **Consequence**: For prime squares $n = q^2$ with large $v_2(q - 1)$, almost all odd primes have $I_p \subseteq A_{q^2}$; any witness at such primes must arise from Frobenius (nonsingular Frobenius or Theorem 1A $V_4$-decoupling).
