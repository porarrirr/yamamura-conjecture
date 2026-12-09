# Elementary first-band upper bound and unconditional partial coverage

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7544827615)), #223, #250, #295, #298, #303, #291 and #309. Primary role: mathematical research; accompanying Lean candidate. Main's AGENTS, STATUS, literature, failure and strategy indexes and proof graph were read; main remains in exploration. All cited PRs were unmerged on inspection. No changes to the fixed Target, graph, active route, verifier or toolchain.

## New delta: eliminate the parity/ramification split in #303

Use exactly #303's mass M(d,n), with b=1/3, w(k)=max(0,b-|log k-(log n-b)|), chi(k)=Jacobi(k,d). Suppose every prime n/2<p<n has chi(p)=1. The following upper bound is unconditional, for any d and integer n>=1:
    
    M(d,n) = 2 sum_{1<=k<=n} (1-chi(k)) Lambda(k) w(k)/sqrt(k) <= log n.

Proof. If w(k)>0, n exp(-2/3)<k<n, hence n/2<k<n (log 2>2/3). Prime terms vanish by hypothesis; non-prime-power terms vanish by definition of Lambda. Remaining k=p^a, a>=2. Two distinct powers of the same prime have ratio at least 2, so at most one lies in the open band. The map k->p=minFac(k) injects the remaining set into [1,floor(sqrt n)], since p^2<=n. In particular there are at most sqrt n remaining terms. Each term is nonnegative and

    2(1-chi(k)) Lambda(k) w(k)/sqrt(k)
    <= 2*2*(log n/2)*(1/3)/sqrt(k)
    = (2/3)log n/sqrt(k)
    <= log n/sqrt(n).

The last inequality follows from n<2k<=(9/4)k. Summation proves the claim. No separation of odd/even powers, inert/ramified primes or estimate for the prime counting function is needed. The proof also works for any [-1,1]-valued weight which is 1 on primes in the band. It is stronger than #303's required (5/3)log n.

The independently usable Lean candidate SmoothPrimePowerUpper.lean proves this argument with an identically defined mass; the proposed endpoint is mass_le_log_of_no_negative_prime. Its sole premise about the character is precisely the no-witness contradiction assumption. After compilation and integrating pinned #303, the intended connection is:

    theorem smoothUpperBound : SmoothFirstBand.SmoothUpperBound := by
      intro d n hd hd1 hd4 hdn hn hnp hprime
      have h := SmoothPrimePowerUpper.mass_le_log_of_no_negative_prime
        (d := d) (n := n) (by omega) hprime
      change SmoothPrimePowerUpper.mass d n <= (5/3 : ℝ)*Real.log (n : ℝ)
      linarith [Real.log_nonneg (show (1 : ℝ) <= n by exact_mod_cast (show 1 <= n by omega))]

This attachment is illustrative and uncompiled, not a declaration on main. No new analytic premise has been introduced. With the original smoothed lower bound, the contradiction improves to (5/27)sqrt(n) <= 47/3+(5/3)log n, so #303's cutoff still applies.

## Exact analytic interfaces and their status

#223 (0b0da0b20e39172613108e07e35e0c6069467a98) contains:

    def RationalEstimate : Prop :=
      ∀ x : ℝ, 100 ≤ x → |ψ x - x| ≤ √x * (log x)^2 / 24
    def QuadraticEstimate : Prop :=
      ∀ d : ℕ, Squarefree d → 1 < d → d % 4 = 1 →
        ∀ x : ℝ, 100 ≤ x →
          |quadPsi d x - x| ≤ √x * (((log x)/6 + 2) * log d + (log x)^2/12 + 4)

exists_first_band_witness consumes both; neither is discharged here. #303 (0f18bc0aef3fa6ee32493ceda0a8230cc768f9a2) replaces both with the sufficient SmoothLowerBound and SmoothUpperBound. This submission supplies a paper proof and candidate for the latter, NOT the former. The remaining lower bound for squarefree d>1, d=1 mod 4, d|n and n>=131072 is

    (5/27 : ℝ)*sqrt(n) - (47/3 + (2/3)*log n) <= M(d,n).

The normalized shifted-Weil formula, centered zero sum, absolute convergence, gamma estimate, RH/GRH (or alternative unconditional control of the zero contribution) must still be linked. #258 reports a vendor kernel replay, not an independent clean source replay here; its theorems are not assumed to be established mathematical facts in this submission. See #295/#298/#303 for precise audit and source pins.

## Route A: unconditional small-conductor subrange

For every fixed A>0 there exists N_A such that, for all n>=N_A with squarefree kernel d>1, d=1 mod 4, d<=(log n)^A, a first-band negative prime exists. Apply the classical unconditional Siegel-Walfisz theorem (e.g. https://kskedlaya.org/ant/chapter-11.html) to a reduced residue class a modulo d with chi_d(a)=-1, which exists because the primitive quadratic character is nonprincipal. Apply at n and n/2 with exponent A+1. Subtraction of the prime-counting estimates gives a main term asymptotic to n/(2 phi(d) log n); the error is O_A(n exp(-c_A sqrt(log n))) and the main term dominates uniformly since phi(d)<=d<=(log n)^A. Endpoint primes cannot remove this growing count. Quadratic reciprocity and n=d*s^2 then give (n/p)=-1 for at least one p strictly in the band. This is a classical mathematical consequence, not a Lean result. In particular each fixed nonsquare squarefree kernel is covered eventually. The threshold is generally ineffective; this does not connect to the finite certificate at 2^17 or cover d comparable to n.

The standard zero-free region alone does not give a small enough error when d~n: exp(-c log n/log(dT)) is not uniformly o(1). A real exceptional zero contributes with favorable sign for negative prime selection, but discarding it alone supplies no control of all other zeros at conductor-scale x~d. This is a limitation of that argument, not an impossibility theorem for unconditional proof.

## Route B: elementary ramified unit criterion (specialization of #106/#124/#202/#291)

Let n=m p^a be odd, p>m, p odd prime, a>=1 odd. Define H_m(X)=sum_{j=1}^m X^j/j, L_m=lcm(1,...,m), B_m=Res(X^m-1,L_m H_m). If p does not divide B_m, the actual discriminant has odd valuation at p.

Indeed p^a<=n<p^(a+1), so p^a F_n has integral p-local coefficients and reduces to H_m(X^(p^a)) = H_m(X)^(p^a) in F_p[X]. The reduction of F_n'=G_n has its roots among the m-th roots of unity (since X^n-1=(X^m-1)^(p^a)). The condition p not dividing B_m, with p>m, makes the two reductions coprime. G_n is monic, so the scaled resultant is a unit. The exact identity disc(F_n)=(-1)^(n(n-1)/2)*n*Res(F_n,G_n) then gives v_p(disc)=a-a(n-1)=a(2-n), odd.

B_m is nonzero: for |z|=1 and H_m(z)=0, put Q=H_m/X. If m>=2, (1-z)Q(z)=1-sum_{j=1}^{m-1}(1/j-1/(j+1))z^j-(1/m)z^m. The positive coefficients on the right sum to 1; equality in the triangle inequality forces all z^j=1, including z=1, where Q(1)>0. For m=1 H_1=X. Consequently for each fixed odd m only finitely many p>m are excluded. An explicit sufficient bound is p>(L_m sum_{j=1}^m 1/j)^m by the resultant product formula. This covers arbitrary odd inflation exponents for fixed m and sufficiently large p. It does not give a prime with p>m in every nonsquare degree, or resolve the excluded singular resultants. This is a specialization of earlier band/inflation work, not a claim of priority. The new weighted ramified result #309 still leaves assembly of actual normalized polynomial and orbit resultants; no universal selection theorem follows.

## Integration, verification and handoff

#117/#124/#132/#143 provide the discriminant bridge, sign/valuation tests and alternating containment for n>=12. #250 pinned composition reports the unconditional interval 8..131071; #106 reports 1..3. #147 has arithmetic profiles for 4..7 (4 is square); the Frobenius lift is still not formalized by that PR. #285/#286 give a possible residue-action infrastructure, not the completed generic good-reduction lifting theorem. Main's graph has only target open; no unmerged source is treated as integrated. A complete nonsquare endpoint still requires the analytic lower bound or unconditional replacement, small degrees 5..7, and checked composition. Degree 4 is needed for the full fixed Target but not the nonsquare theorem.

Local container: no lean/lake/elan; git ls-remote failed with 'Could not resolve host: github.com'. No checkout, cache, repo tests, candidate compilation or verifier run. Candidate only, no formal graph promotion. Exact support/injection controls and numerical worst-case mass checks passed locally for 10493 degrees with 186 powers <=500000 using Python 3; the floating point observations are not proofs. The proof is the inequalities above. Submitted checker mirrors that run.

First unresolved formal goal: compile SmoothPrimePowerUpper.lean, fix the support/cardinality elaboration if necessary, and independently replay its declaration. Then connect to #303 and attack the actual normalized Weil lower bound. Next commands:
    
    python3 Yamamura/Research/check_smooth_prime_power_upper.py
    lake exe cache get
    lake env lean Yamamura/Research/SmoothPrimePowerUpper.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

No unconditional general nonsquare theorem or verified conditional Galois endpoint claimed.

## Lean verification and proof graph integration

`Yamamura.Research.SmoothPrimePowerUpper` compiled and kernel-replayed clean under Lean v4.36.0: `mass_le_log_of_no_negative_prime` (the elementary mass bound `M(d,n) ≤ log n` when every first-band prime has `χ(p) = 1`, using minFac injection of proper prime powers into `[1, ⌊√n⌋]`). Registered as graph node `smooth-prime-power-upper-input`. The #303 `SmoothUpperBound` linkage, normalized Weil lower bound with audited RH/GRH, and small-degree Frobenius lifts remain unformalized.
