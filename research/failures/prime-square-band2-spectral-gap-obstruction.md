# Band-2 Smooth GRH Weights Cannot Close the $5.346\times$ Prime-Square Constant Gap via Triangle-Inequality Zero-Sum Bounds

- **Affected proof-graph node**: `target` (Issue #1)
- **Role**: Obstruction record accompanying `research/strategies/prime-square-wieferich-support-and-band2-obstruction.md` (Theorem 3)
- **Related records**: #182, #273, #274, #276 (`research/failures/generic-large-conductor-band-two.md`), #283 (`research/strategies/smooth-grh-cyclotomic-escape.md`)

## Rejected Auxiliary Claim
For prime squares $n = q^2$ in the third dyadic quarter, optimizing the smooth nonnegative Band-2 test function $w$ supported on $(q^2/3, q^2/2)$ in Weil's explicit formula for $L(s, \chi_q)$ ($\chi_q(p) = \left(\frac{(2^q+1)/3}{p}\right)$, $\log Q_q \sim (\log 2) q$) can overcome the $5.346\times$ constant gap of PR #283 and force a Band-2 prime witness $p \in (q^2/3, q^2/2)$ via a triangle-inequality bound $\sum_\rho |H_w(\rho)| < M$.

## Exact Mathematical Reason
1. **Positive-definite shifted kernels (exact supremum)**: For any nonzero even positive-definite kernel $\psi = h * \tilde{h}$ supported on $[-2a, 2a]$ ($a = \frac{1}{4}\log(3/2)$) shifted to $u_0 = \log(q^2/\sqrt{6})$, Cauchy–Schwarz gives $\widehat{\psi}(i/2) \le 2\sinh(a)\,\psi(0)$, capping the main-term constant at
   $$c_{\mathrm{opt}} = \frac{2\sinh(a)}{6^{1/4}} = 0.12975651\dots$$
   (only $0.086\%$ above PR #283's triangle constant $c_{\mathrm{main}} = 0.12964552\dots$). Thus an irreducible gap of $\frac{\log 2}{c_{\mathrm{opt}}} = 5.341907\dots$ remains whenever $\log Q_q \sim (\log 2) q$ (e.g., for Wagstaff primes or under $abc$).
2. **Arbitrary smooth nonnegative Band-2 weights (zero-prime-sum autocorrelation bound)**: For **any** nonzero nonnegative $w \in C_c^\infty((q^2/3, q^2/2))$, $g(u) = e^{u/2} w(e^u)$ has support width $\le \log(3/2) < \log 2$, so its autocorrelation $k(v) = \int g(u)g(u+v)\,du$ is supported strictly inside $(-\log 2, \log 2)$ and its **prime-power sum in Weil's explicit formula vanishes identically** (sharpening PR #276 §4 by removing the $4\sqrt{n}\log n$ error term). Combining Plancherel with the sharp Cauchy–Schwarz bound $M = \int_{\log(q^2/3)}^{\log(q^2/2)} g(u)e^{u/2}\,du \le \frac{q}{\sqrt{6}}\|g\|_2$ (sharpening PR #276 §4 by $\sqrt{3}$) gives under GRH:
   $$\frac{\sum_\rho |H_w(\rho)|}{M} \ge \frac{\sqrt{6}}{\sqrt{\log(3/2)}} \cdot \frac{\log Q_q - C_0}{q} \xrightarrow[\log Q_q \sim (\log 2) q]{} \frac{\sqrt{6}\log 2}{\sqrt{\log(3/2)}} = 2.66639\dots > 1,$$
   with $C_0 = \log\pi - \psi_\Gamma(1/4) = 5.37218\dots < 5.38$.

## Reproducible Evidence and Scope
- Replay: `python3 Yamamura/Research/check_prime_square_wieferich_support.py` (section `[3/5]`, PASS).
- This does **not** refute Yamamura's conjecture or rule out signed zero-sum cancellation in $L(s, \chi_q)$, a square-factor conductor drop $\log Q_q < 0.1297 q$, or non-Band-2 / Wieferich-support mechanisms (Theorems 1–2 of the companion strategy).
- Lean v4.36.0 / `lake` / `scripts/verify.py` not run (toolchain absent). No changes to `Yamamura/Target.lean`, `research/proof_graph.json`, or `STATUS.md`.
