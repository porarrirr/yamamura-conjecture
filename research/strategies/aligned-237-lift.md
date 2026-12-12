# Cut high-conductor overlaps by a prescribed lower-root fibre

Refs #1, #711 and #725. The actual polynomial and all conductors stay fixed. This addresses the exceptional fully lifted overlap, not the lower nonlifted sectors already removed by #711.

Let \(n=237^2\), \(q=79\), \(L=\operatorname{lcm}(1,\ldots,n)\), \(A=LF_n\). With \(W_{79}=N(A(\zeta_{79}))\), remove the known anchors at \(1423\) and \(1324158817\) as in #711, and call the quotient \(S\). Every rational prime \(p\mid S\) is split at 79, and there is a unique residue \(R\) at which the conductor-79 contact occurs. Specifically the cofactor numerators \(J,J_X\) from the additive pencil give \(R=J_X/J\) in \(\mathbb Z/S\mathbb Z\), verified by the exact unit/gcd, order and evaluation checks. No factoring of \(S\) is used. This access to one root for **every** \(p\mid S\), including unknown factors, allows a different gcd from the absolute high-conductor norm.

For a tame order \(t\in\{1,3,9\}\), any primitive \(q^2t\)-th root decomposes uniquely as \(x\eta\), where \(x\) has order \(q^2\) and \(\eta\) has order \(t\). Its wild projection to \(q\)-torsion is \(x^q\). For each chosen \(k\in(\mathbb Z/q)^\times\), form over \(\mathbb Z/S\)
\[
B_y(X)=\prod_{\eta\in\mu_t^{\mathrm{prim}}} A(X\eta)\pmod{X^q-y},\qquad
y=R^k .
\]
The root criterion is the single scalar
\[
C_{t,k} = \prod_{j=0}^{q-1} B_y(XR^j) \pmod{X^q-y}.
\]
Indeed in every residue field over \(p\mid S\), \(R\) has order \(q\), and every root of \(X^q-y\) in an algebraic closure is \(x R^j\) for any chosen root \(x\). The tame product includes precisely the primitive tame coordinates. Thus \(p\mid C_{t,k}\) if and only if there is a high-conductor contact whose wild projection is \(R^k\). This equivalence also holds geometrically in nonsplit residue fields; one does not assume \(x\) lies in \(\mathbb F_p\). Since \(R^j-1\) is a unit modulo \(S\) for \(0<j<q\), the invariant norm product is a scalar modulo \(S\), not merely a scalar modulo each prime. This is how \(\gcd(S,C_{t,k})\) is certified without factoring and without constructing the large upper absolute norm.

For evaluating a fibre coefficient, first group the denominators \(j\) by their residue modulo \(q\) and their tame exponent modulo \(t\). They form a short progression modulo \(qt\). Write \(\ell\) for its least common multiple; compute the powers-of-\(y\) dot product with the small weights \(\ell/j\), then multiply once by the common factor \(L/\ell\). The constant coefficient is incorporated by adding \(\ell\) before that last multiplication. This reproduces the full global-\(L\) fold but avoids one nearly full-\(L\) multiplication per denominator. The nine independent little controls compare the two formulations, and the full-size benchmark compares their elapsed evaluation times. Here \(L\) has 81,012 bits; the largest progression denominator has only 5,197, 2,306 or 892 bits in tame orders 1, 3 or 9.

The modulus \(2S\) is an implementation choice: represent \(y,R\) by their odd lifts. The resulting equations reduce to the same ones modulo \(S\); the test checks that every positive-degree norm coefficient vanishes modulo \(S\). The large modular multiplication is implemented as an exact centered integer polynomial convolution followed by reduction of its low and high coefficients using \(X^q=y\). This avoids the much slower generic modular-polynomial path in the large-composite-modulus benchmark. Over this monic quotient, multiplication never divides. The tame-3 norm is the short quadratic formula \(u^2-uv+v^2\) for an element \(u+v\eta\); the tame-9 norm first uses the cubic product from adjoining a cube root to the tame-3 ring and then the same quadratic step. The powers of the wild rotation are accumulated by doubling \(P_{2j}=P_j\,\sigma^j(P_j)\) and \(P_{2j+1}=P_{2j}\,\sigma^{2j}(P_1)\), leaving only a degree-\((q-1)\) polynomial at any one step. At fixed \(k\) this is logarithmically many ring multiplications in \(q\). No inverse modulo a potentially zero-divisor-bearing integer is required in this upper norm.

## Why square gcds are sufficient

For each \(p\mid S\) the order-\(q\) root \(R\) and its distinct powers modulo \(p\) lift uniquely to roots in \(\mathbb Z_p\), since \(p\ne q\); the verified residue modulo \(p^{v_p(S)}\) agrees with this lift by uniqueness. The upper cyclotomic contribution decomposes locally into all wild fibres \(X^q-R^k\), \(1\le k<q\), with the primitive tame factors. If \(v_p(S)\) is odd, then to cancel at least one actual upper fibre valuation must be odd, provided the lower cross-conductor exclusions of #711 and #725 apply. For such a fibre the valuation of the computed gcd equals
\[
\min\{v_p(S),v_p(C_{t,k})\},
\]
which is odd if both arguments are odd. Therefore a *square* gcd is sufficient to forbid odd cancellation via that fibre at any prime occurring oddly in \(S\); being 1 is stronger but not necessary. A grouped fibre uses the product \(C_{1,k}C_{3,k}C_{9,k}\) instead. The argument applies to the *sum* of the upper depths before truncating, so its gcd being a square suffices even if some individual gcds are nonsquare. The script's combined mode (order 0) forms the norm across **all** ninth roots first (the product of the three tame norms) using their common order-9 denominator table, then runs the costly wild norm only once. Thus **78 grouped square gcds** suffice to get a full odd valuation from the already verified nonsquare \(S\) without identifying a rational prime. This is a precise arithmetic endpoint, not established by a partial set of fibre checks.

## Batch many phases before the expensive wild norm

A single integer gcd can in principle certify all phases. Set the base variable \(X\) by \(X^q=R\). The map from the \(k\)-th fibre \(Y^q=R^k\) to this common quotient is \(Y\mapsto X^k\): explicitly,
\[
Y^r\longmapsto R^{\lfloor kr/q\rfloor}X^{kr\bmod q}.
\]
It is well-defined modulo the full composite \(S\); since \((k,q)=1\) it bijects the geometric \(q\)-point fibres in every good reduction. Transport each tame product in this manner, multiply the selected products in the common quotient, and take the wild norm **once**. In practice the transport is fused into the factored coefficient sums: the base power for the monomial with coefficient index r and quotient index j is indexed by k*j+floor(k*r/q) modulo q, so the same base-power table serves every phase without a large multiplication per coefficient afterwards. By multiplicativity the answer is exactly the product of their original scalars. If the selected phases are all \(1,\ldots,78\) and the tame order is 0, a square gcd for the bundle alone suffices. Several independent bundles may instead be certified separately. This replaces up to 234 expensive wild norm chains with one per bundle, not the cost of forming each tame product. The finite controls test independent and batched results in two CRT factors. A separate control with the actual degree-56,169 polynomial compares independent direct products over 1,422 roots in \(\mathbf F_{112339}\) (where every required torsion root is split) to the transported two-phase tame bundle. This all-phase bundle is not yet computed at the actual degree. For a long live run, the checkpoint option stores the exact coefficients of the processed prefix with the coordinate, phase order and payload hashes; the stop-after option checkpoints a chosen number of new phases before the final norm if there are phases left. Use the same parameters to resume. Omit all caches and checkpoints for a fresh independent replay.

## Actual computed fibres

The exact residual has 6,318,822 bits. At \(t=1,k=1\) the gcd is **1**: no prime of the residual conductor-79 norm can also have a conductor-6241 contact projecting back to that same lower residue root. The original lower coordinate reconstruction took 131.07 s. A complete centered-integer fibre calculation took 332.18 s on the cached residual, including 29.98 s for its denominator-factored evaluation. The observed full-\(L\) evaluation of that fibre took 128.50 s in the initial run; these timings are not controlled parallel-performance comparisons. The reciprocal \(t=1,k=78\) slice also has gcd **1** (323.95 s, including 26.53 s for evaluation), so neither the aligned nor the inverted lower phase occurs in conductor 6241. At \(t=3,k=1\) the exact gcd is also **1** (413.34 s, including 59.10 s for coefficient evaluation), excluding this aligned phase at conductor 18723. The reciprocal \(t=3,k=78\) slice has gcd **1** too (408.25 s including 47.88 s to evaluate). The transported \(t=1\) bundle of \(k=2,77\) gives a **single gcd 1** as well, which excludes either phase in conductor 6241. Thus the completed slices exclude \(k=1,2,77,78\) in conductor 6241 and \(k=1,78\) in conductor 18723. They do not exclude the other phases or claim a further full odd witness. The largest tame-9 job exited 137 when run alongside other full-size jobs; it yielded no certificate. Its replay and the resumable prefix are being run serially rather than treating that resource failure as a mathematical result.

## Replay

Use Python 3.12 and python-flint 0.9.0. The script checks the SHA-256 of the immutable lower-cofactor dependency before loading it. A fresh replay is
```sh
git show 7ea557ca0e4df9ea33953886ed28fd0fa9f89db6:Yamamura/Research/check_forced_companion_isolation.py >/tmp/lower237.py
python3 Yamamura/Research/check_aligned_237_lift.py --dependency /tmp/lower237.py --rotation 1 78 --tame 1 3 9
python3 scripts/verify.py
# Optional full bundled certificate (substantial compute):
# python3 Yamamura/Research/check_aligned_237_lift.py --dependency /tmp/lower237.py --tame 0 --bundle --rotation $(seq 1 78) --expect-square
```
If the old draft head is not present in the local clone, fetch that exact commit or download its single file from its immutable GitHub URL; the hash in the script validates bytes. The default without a dependency only runs the independent finite-field and CRT controls. Passing `--cache` lets later experiments reuse the lower coordinate; omit it for an independent check.
