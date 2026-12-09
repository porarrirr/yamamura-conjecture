# Obstructions to Pointwise Local Witness Existence for Third-Dyadic-Quarter Odd Squares ($n = s^2$, $b = 6$)

- **Affected proof-graph node**: `target` (Issue #1)
- **Role**: Refutation / obstruction analysis accompanying `research/strategies/arbitrary-band-singular-valuation-and-pointwise-bridge.md`
- **Status**: Four distinct obstructions verified (two consolidating prior PRs #4–#9, #142, #168, #178, #182, #227; two sharpened/new).

---

## Obstruction 1: 2-adic Refinement Barrier (Confirmed, #168/#227)
- **Claim ruled out**: Refining 2-adic congruences ($\bmod 16, 32, \dots$) can resolve odd squares $n = s^2$ in the third dyadic quarter $b = 6$ ($\frac{3}{2} 2^e \le n < \frac{7}{4} 2^e$).
- **Mechanism**: By the Mod-8 dyadic discriminant theorem (#168, #227), every odd square $n = s^2 \equiv 1 \pmod 8$ in $b = 6$ has 2-adic unit part $\equiv 1 \pmod 8$. By Hensel's lemma, $1 + 8\mathbb{Z}_2 \subseteq (\mathbb{Z}_2^\times)^2$, so $\operatorname{disc}(F_n) \in (\mathbb{Q}_2^\times)^2$ identically. No higher 2-adic precision can ever detect nonsquareness.

## Obstruction 2: Fixed Finite Prime-Set CRT / Kronecker Barrier (Confirmed, #5–#9, #142)
- **Claim ruled out**: A fixed finite set of primes $S$ can witness all odd squares $n = s^2$ in $b = 6$.
- **Mechanism**: By unique factorization, $\{\log_2 p : p \in S\}$ are $\mathbb{Q}$-linearly independent. By Kronecker's theorem (or explicit simultaneous approximation / CRT), there exist infinitely many odd $s$ such that $n = s^2$ simultaneously lies in $b = 6$ (third dyadic quarter) and in Band $m = 1$ ($p^{e_p} \le s^2 < 2p^{e_p}$) with $p \nmid s$ for every $p \in S$. In Band $m = 1$, $[\operatorname{disc}(F_n)]_p = [n]_p = [s^2]_p = 1$, so $\operatorname{disc}(F_n) \in (\mathbb{Q}_p^\times)^2$ for every $p \in S \cup \{2\}$.

## Obstruction 3: Black-Box Least-Quadratic-Nonresidue Barrier (Sharpened beyond GRH, #178/#182)
- **Claim ruled out**: Any black-box upper bound on the least quadratic nonresidue $n_2(D)$ as a function of $|D|$ alone — even assuming the sharpest conjectured bounds, strictly stronger than GRH — can prove that a fixed Band $m \ge 2$ resultant $D_m(n) = \operatorname{sf}(\operatorname{Res}(P_m, G_n))$ has a quadratic nonresidue $p \le n/m$.
- **Mechanism**:
  - For every fixed band $m \ge 2$, the resultant $R_{m,n} = \operatorname{Res}(P_m, G_n)$ satisfies $\log |R_{m,n}| \asymp n$ (for $m = 2$, $R_{2,n} = (2^n+1)/3$ has $\log R_{2,n} = (\log 2 + o(1)) n$).
  - By Montgomery (1971) and Graham–Ringrose (1990), there exist infinitely many fundamental discriminants $D$ whose least quadratic nonresidue satisfies $n_2(D) = \Omega(\log |D| \cdot \log\log |D|)$ (even unconditionally for $\Omega(\log |D| \log\log\log |D|)$ and under GRH for $\Omega(\log |D| \log\log |D|)$).
  - For $|D| \approx C_m^n$, this worst-case threshold is $\Omega(n \log n) \gg n/m$, and simultaneously eliminates all higher prime-power exponents $e \ge 2$ in Band $m$ since $(n/m)^{1/e} \le n/m < n_2(D)$.
- **Consequence**: Any pointwise proof via Band $m \ge 2$ MUST exploit the specific algebraic/cyclotomic/recurrence structure of $R_{m,n}$ (not merely its conductor size), or else use a global non-local argument.

## Obstruction 4: Singular-Prime-Only & Ramified-Prime-Only Barrier (Refuted by $n = 49$ and Prime Squares)
- **Claim ruled out**: (a) Ramified primes $p \mid s$ can witness all odd squares $n = s^2 \in b = 6$; (b) Unramified singular primes $p \le n$ with odd valuation $v_p(\operatorname{disc}(F_n))$ exist for every odd square $n = s^2 \in b = 6$.
- **Counterexamples & Mechanism**:
  - **(a) Prime squares $n = q^2$**: Infinitely many prime squares lie in $b = 6$ (whenever $q \in [\sqrt{3/2}\cdot 2^k, \sqrt{7/4}\cdot 2^k)$ or $[\sqrt{3}\cdot 2^k, \sqrt{7/2}\cdot 2^k)$). The unique ramified prime is $q$ itself, which lies in Band $m = 1$ ($e = 2$) where $q^2 F_{q^2}(X) \equiv X^{q^2} \pmod q$ and $\operatorname{Res}(X^{q^2}, G_{q^2}) = G_{q^2}(0)^{q^2} = 1$, giving $\operatorname{disc}(F_{q^2}) \in (\mathbb{Q}_q^\times)^2$.
  - **(b) Exact counterexample $n = 49 = 7^2$ ($b = 6$)**: Exact PARI/GP 2.15.2 factorization of $R_{49} = \operatorname{Res}(L_{49} F_{49}, G_{49})$ confirms **zero** odd-valuation primes $p \le 245$ (and zero singular primes $p \le 49$). In particular, $2^{49} + 1 = 3 \cdot 43 \cdot 563 \cdot 4432676798593$ has no prime factor in Band $m = 2$ ($16 < p \le 24$). The only witnesses $p \le 49$ for $n = 49$ are the nonsingular Band-2 primes $p = 19, 23$.
  - **(c) Cyclotomic norm parity constraint**: From $\operatorname{Res}(F_n, G_n) = \prod_{d \mid n,\, d > 1} N_{\mathbb{Q}(\zeta_d)/\mathbb{Q}}(F_n(\zeta_d))$, any prime $q \nmid n$ whose multiplicative order $\operatorname{ord}_p(q)$ is even for every prime $p \mid n$ automatically has even valuation $v_q(R_n)$.
- **Reproducible check**: `python3 Yamamura/Research/check_arbitrary_band_singular_valuation.py` (0.034 s, PASS).
