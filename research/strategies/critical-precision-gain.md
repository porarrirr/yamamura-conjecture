# Critical evaluation gains two, three and four digits of root precision

Refs #1 (exploration, [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7562074999)), #372/#388/#391/#396 (ramified and tame valuation methods), #455/#462 (Newton faces), #468 (first stationary angular remainder), #469 (weighted carry). Paper candidate. This is a local precision reduction for the *actual* harmonic polynomial, distinct from changing the degree in a ramified tower or proving that a prime is a witness.

## Exact statement

Let p be odd, n>=2, v=v_p(n), and e=floor(log_p n) (zero if p>n). Write A=p^e F_n and R=G_n=(X^n−1)/(X−1), so A'=p^e R. Work over the valuation ring of any finite extension of Q_p, with v_p(p)=1. Let xi^n=1 and xi−1 a unit. Thus xi has a **nonidentity tame part**, but it may have an arbitrary wild part. Suppose z is an arbitrary integral approximation with v_p(z−xi)>=a, a an integer >=1. Define the integral quantities
~~~
B = (z^n−1)/p^v,
D = (n/p^v) z^(n−1)(z−1) − B,
E = (binom(n,2)/p^v) z^(n−2)(z−1)² − (n/p^v) z^(n−1)(z−1) + B .
~~~
Then B lies in p^a, and D is a unit. Setting epsilon=1 for p=3 and zero otherwise, one has
~~~
A(xi) = A(z)                                         mod p^(e+v+2a),
A(xi) = A(z) − p^(e+v) B²/(2D)                        mod p^(e+v+3a−epsilon),
A(xi) = A(z) − p^(e+v) B²/(2D) − p^(e+v) E B³/(3D³)   mod p^(e+v+4a−epsilon).
~~~
The terms at 3 are integral: B³ is divisible by 3^(3a). At p=3 the loss in the **quadratic-only** formula is necessary in general, including actual ramified harmonic evaluations. These congruences measure how accurately the *root* must be known; operations and harmonic coefficients still need the declared working precision.

## Proof

For unit X in the disk of xi, the numerator (X+T)^n−1 has constant coefficient X^n−1 in p^(v+a). At xi this coefficient vanishes; at z the bound follows from the binomial formula and v_p(binomial(n,j))>=v−v_p(j). Divide formally by the unit X−1+T. For k>=1 the coefficient R_k(X) of T^k in the local expansion of R satisfies
~~~
v_p(R_k(X)) >= v−floor(log_p k).
~~~
An exact bound for the linear coefficient at z is v_p(R'(z))=v, since
~~~
R(z) = p^v B/(z−1),    R'(z)=p^v D/(z−1)².
~~~
Let delta=xi−z and delta_1=−R(z)/R'(z)=−B(z−1)/D. Since R(xi)=0, the coefficient bounds in degrees k>=2 give v_p(delta−delta_1)>=2a: k a−floor(log_p k)>=2a for odd p. At xi, integrate the Taylor coefficients using A'=p^e R. The constant derivative term vanishes, and the term in degree m>=2 has valuation at least e+v+m a−L_m, with L_m=floor(log_p(m−1))+v_p(m). Since L_m<=m−2, this gives the first congruence. Here one may use v_p(j)<=(j−1)/2 and floor(log_p(m−1))<=(m−2)/2, then round down.

At z, the first two integrated terms complete the square:
~~~
R(z) delta + R'(z) delta²/2
  = −R(z)²/(2R'(z)) + R'(z)(delta−delta_1)²/2.
~~~
The error contributes at precision e+v+4a. In degree m=3, L_3=epsilon. For m>=4, L_m<=m−3 for all odd p, and L_m<=m−4 for p>=5. For the former use floor(log_3(m−1))<=(m−1)/3 and v_3(m)<=m/3 for m>=8, then check m=4,5,6,7; for the latter use the corresponding bounds with denominator 5 for m>=7 and check 4,5,6. These inequalities give the quadratic precision and the cubic precision for the remaining degrees. Replacing delta³ by delta_1³ changes the cubic term by an element of p^(e+v+4a−epsilon), since their difference has valuation at least 4a. Finally R_2(z)=p^v E/(z−1)^3, so its contribution at delta_1 equals −p^(e+v) E B³/(3D³).

## Use in the quotient and the gain from ramification

In a tame etale quotient A_0=Z_p[X]/S_0, it is enough to lift a monic divisor of the tame-root polynomial modulo p^a. The coordinate x of A_0 then satisfies x^u=1 mod p^a, where u=n/p^v, so the exact tame root x_* congruent to x modulo p^a exists by [Hensel’s lemma](https://stacks.math.columbia.edu/tag/04GM) (u is a unit). For each wild shell keep its primitive p^j root zeta exactly in its cyclotomic quotient, and take z=x zeta, xi=x_* zeta. If Sbar is supported away from X=1, xi−1 is a unit in every resulting component; apply the formulas componentwise. This identifies residue labels through the identity modulo p; it does not require choosing an unramified geometric root separately for each label. The identity tame fiber is excluded and can be evaluated at the actual wild root without approximating the tame coordinate.

With a single arbitrary mod-p representative (a=1), the one-evaluation method reaches p^(e+v+2) without lifting that tame coordinate at all. For example at n=441,p=7 one has e=3,v=2: it reaches mod 7^7, and the cubic correction reaches mod 7^9, even at primitive order 21. An initial depth h is decidable with its angular residue once the working congruence precision is >h; otherwise only a lower bound on depth is certified. The methods of #391/#388 assemble exact norms once those local residues are known. No assertion about the sign or uniform existence of witnesses is being made.

## Exact controls and formal status

Hosted V8 tests use the actual normalized harmonic coefficients and exact quotient rings Z/(p^K)[X]/Phi_d(X), with d|n. At each exact xi=X compare two different approximate representatives at a=1,2 and evaluate both directly. All 40 second-, 40 third-, and 40 fourth-order comparisons pass and hit the stated precision exactly (fourth order measured after clearing 6 at 3). These include n=25,p=31 and p=11; n=441,p=7 with orders 3 and 21; n=225,p=3 with orders 5 and 15, including eight sharp quadratic-correction losses at 3; other ramified mixed cases at p=5. For n=225,p=3, order 15, a=1, the valuation of the error is 8 for both zero and quadratic correction, and 9 after the cubic one. All tested identities concern the actual F_n, not synthetic perturbations of its coefficients.

Replay `node Yamamura/Research/check_critical_precision_gain.js`. Node CLI, Lean 4.36/Mathlib, cache, fresh checkout, repository tests and verifier NOT RUN. First formal goals: the Taylor coefficient lower bounds for the divided geometric derivative and the square completion; then the finite etale quotient bridge. Universal pointwise selection and angular noncancellation remain open. No Target, Result, graph, route or CI changes.

## Lean verification status

`Yamamura.Research.CriticalPrecisionGain` compiles under Lean 4.36 and is kernel-checked: the exact quadratic Taylor correction with explicit witness `f(a+h) = f(a) + f'(a)h + h²·(divX²(taylor a f))(h)` — the second-order critical precision core. Registered as graph node `critical-precision-gain-input`. Higher-order corrections, coefficient valuations of the divided geometric derivative, and the étale quotient bridge remain unformalized.
