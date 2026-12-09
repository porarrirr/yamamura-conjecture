# Parity-free upper bound for the first-band triangle

Refs #1, #117/#124/#132/#143/#147/#151/#178/#192/#223/#250/#252/#258/#295/#298/#303, #291/#293/#309/#310. Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544886597. Primary role: formalization (candidate). Base main 00c744462ecc6345bdaab4d24841d3acf07b9029. All listed research PRs were open, not merged into main; active route is null. Latest inspected PRs #309–311 concern ramified layers, multiband obstructions, and prime-square relative norms.

## Unconditional arithmetic delta

Use exactly #303's weight
`w_n(k)=max(0,1/3-|log k-(log n-1/3)|)`
and mass
`P(d,n)=2 sum_{1<=k<=n} (1-jacobiSym(k,d)) Lambda(k) w_n(k)/sqrt(k)`.
Suppose n>=1 and every prime in the open first band (n/2,n) has Jacobi value +1. No assumption on d is needed for this implication. Then

**P(d,n) <= log n.**

Proof: if w_n(k)>0, log n-2/3 < log k < log n, so n/2<k<n by log 2>2/3. All prime terms therefore vanish. A nonzero remaining term has k=p^a with p prime and a>=2 by von Mangoldt support. For each p there is at most one such k in (n/2,n): if a<b, then p^b>=2p^a>n. Also p<=sqrt n. Thus there are at most floor(sqrt n) possible nonzero terms. For each,
`0<=1-chi(k)<=2, 0<=w_n(k)<=1/3, Lambda(k)=log p<=log n/2.`
Since k>n/2, 2 sqrt n <=3 sqrt k (indeed 4n<8k<9k). Hence
`2(1-chi(k)) Lambda(k) w_n(k)/sqrt k <= (2/3)log n/sqrt k <= log n/sqrt n.`
Summation proves the claim, including n=1 (empty support).

This gives a simpler uniform coefficient 1 in place of the requested 5/3 in #303's SmoothUpperBound, without its separate ramified/odd-power bookkeeping. The more refined n-dependent upper estimate in #303 is numerically stronger at large n; this contribution simplifies the formalization, not that asymptotic estimate. The Lean candidate is independent of the unmerged #303 branch and defines the definitionally identical mass. After both files compile, the intended bridge is `change NonsquareSmoothUpper.mass d n <= _; linarith [NonsquareSmoothUpper.mass_le_log (d := d) (n := n) (by omega) hsplit, Real.log_nonneg ...]`. This is a recipe, not a compiled integration.

Together with #303's conditional SmoothLowerBound the no-witness hypothesis implies (5/27)sqrt n <= 47/3+(5/3)log n. The original cutoff 2^17 is sufficient. In fact if that lower bound is extended to n>=32768, the arithmetic contradiction already works at 2^15: log(32768)<10.41, sqrt(32768)>181, 47/3+(5/3)*10.41 < (5/27)*181. For x>=32768 use r=exp((log x-log 32768)/2)>=1 and log x-log 32768<=2(r-1); the right side increases by at most (10/3)(r-1), which is dominated by scaling the entire baseline by r. No change to finite cutoff is proposed, and the lower-bound extension is not supplied here.

## Explicit remaining analytic obligations

At #223 head 0b0da0b20e39172613108e07e35e0c6069467a98:
```lean
def RationalEstimate : Prop :=
  ∀ x : ℝ, 100 ≤ x → |ψ x - x| ≤ √x * (log x)^2 / 24
def QuadraticEstimate : Prop :=
  ∀ d : ℕ, Squarefree d → 1 < d → d % 4 = 1 →
    ∀ x : ℝ, 100 ≤ x →
      |quadPsi d x - x| ≤ √x * (((log x)/6 + 2) * log d + (log x)^2/12 + 4)
```
At #303 head 0f18bc0aef3fa6ee32493ceda0a8230cc768f9a2, the upper-bound hypothesis is exactly the statement above with 5/3*log n and additional squarefree/conductor/compositeness/size hypotheses. The lower bound remains:
```lean
def SmoothLowerBound : Prop :=
  ∀ d n : ℕ, Squarefree d → 1 < d → d % 4 = 1 → d ∣ n →
    131072 ≤ n →
    (5/27 : ℝ) * √(n : ℝ) - (47/3 + (2/3) * log (n : ℝ)) ≤ mass d n
```
The present submission does not prove this lower bound, nor the original pointwise estimates. On the conditional route the needed shifted-Weil identity, convergence of zero sums, base gamma/digamma estimate, and audited RH/Dirichlet GRH theorem types remain explicit. The usual zero-free regions alone do not give the required uniform interval at n comparable with d: a classical log-free zero-density/Linnik argument needs additional quantitative strength. The sign of an exceptional real zero favors inert primes, but does not control the remaining zeros. No claimed impossibility theorem here.

#258 reports Lean/Mathlib 4.36.0 kernel replay of a vendor RH/GRH artifact with standard axioms, but this session did not independently rebuild or audit the source. Do not either assume GRH in an unconditional endpoint or dismiss that evidence without inspecting it. #192 is coordination, #295/#298/#303 are audits/candidates. #252 still exposes bounds as parameters.

## Algebraic route: scoped sufficient condition and exact obstruction

For odd n=m p^a, p odd prime, p>m, a odd, let q=p^a and H_m(X)=sum_{j=1}^m X^(j-1)/j, Q_m=1+...+X^(m-1). If H_m(1) and Res(Q_m,H_m) are p-adic units, then disc(F_n) has odd p-valuation.

Indeed p^a is the largest p-power <=n, B=p^a F_n is integral over Z_(p), and mod p B=(X H_m)^q. Also Q_n=(X-1)^(q-1)Q_m^q by Frobenius. Consequently Res(Q_n,B) is a unit by resultant multiplicativity, and the rational discriminant identity gives v_p(disc F_n)=a-a(n-1), odd. This is a direct corollary of the known #124/#291 unit/inflation machinery, not a new universal theorem. For fixed m, only finitely many p fail the unit conditions: H_m(1)>0 and the harmonic norm is nonzero (for z^m=1, z!=1, real part of (1-z)H_m(z)=1-1/m-sum_{j=1}^{m-1} z^j/(j(j+1)) is strictly positive by the j=1 term). Thus for each fixed odd m, all sufficiently large odd primes p, and all odd a, the degree mp^a is certified. The cutoff depends on m and does not cover every nonsquare n.

**Counterexample to the stronger local shortcut:** n=21, p=3, v_3(n)=1. Put L=lcm(1,...,21)=232792560 and P=Res(L F_21,Q_21). Exact integer resultant gives P=972 mod 2187 and 21P=729 mod 2187. Thus v_3(21P)=6 and its unit residue is 1. As n=1 mod 4 and L^20 is a square, disc(F_21) is a square in Q_3 (its valuation is -34). This refutes the statement that *every* odd-valuation prime factor of a nonsquare degree is a local witness; it does not refute existence of some prime witness, nor Yamamura. Verified independently with SymPy 1.14.0 using exact resultant and the multiplication matrix determinant. Record restricted obstruction separately.

## Integration and verification

#117 connects actual rational discriminant to odd permutation and S_n given alternating containment. #132/#143 supply the pinned n>=12 connection. #250 reports verified degrees 8–131071, without estimates, in a temporary composition; #223 provides the finite nonsquare witness table. Degrees 5–7 remain separate small-degree formal obligations; 4 is square but is required for the full fixed target. #147's Frobenius profiles are mathematical/arithmetic certificates, not a checked generic Frobenius lift. Degrees 2–3 are discussed in #106/#303. Even after this candidate is verified, the analytic lower bound and small-degree formal links remain. Target and Result, proof graph, toolchain and verifier untouched.

Verification: Python 3.13.5 and SymPy 1.14.0 exact n=21 resultant calculation passed. Lean/Lake/Elan absent; git ls-remote failed DNS (Could not resolve host: github.com). No local checkout; cache, tests, verifier and Lean compilation NOT RUN. This candidate is not a kernel-checked theorem. First goal: compile the finite-support proof in NonsquareSmoothUpper.lean (particularly the prime-power monotonicity and finset filter/card casts); then check definitional equality to #303 mass and discharge its SmoothUpperBound. Next commands:
```sh
lake exe cache get
lake env lean Yamamura/Research/NonsquareSmoothUpper.lean
python3 Yamamura/Research/check_nonsquare_smooth_upper.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
```
No claim of an unconditional nonsquare-degree endpoint.

## Lean verification and proof graph integration

`Yamamura.Research.NonsquareSmoothUpper` compiled and kernel-replayed clean under Lean v4.36.0: the parity-free smoothed mass bound `mass(d,n) ≤ log n` when all open first-band primes have Jacobi value `+1`, with support injection of nonprime prime powers. Registered as graph node `nonsquare-smooth-upper-input`. The #303 `SmoothUpperBound`/`SmoothLowerBound` linkage and Weil explicit-formula inputs remain unformalized.
