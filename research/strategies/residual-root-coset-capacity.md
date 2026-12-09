# Residual-root obstruction to saturation of actual large-prime coset capacity

Refs #1 (target, exploration; [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7550510092)), #253/#254/#315/#395/#396/#397/#413/#414/#415/#420/#421. Primary role: mathematical research. Base 00c744462ecc6345bdaab4d24841d3acf07b9029. Main AGENTS.md, STATUS.md, proof graph, literature and failure index read; main contains only README files in strategies/failures. Relevant draft PRs, in particular #248 and #342's barriers, examined. Credit #253/#254 for full-coset differential compression and joint capacity; the delta is an additional fixed-degree arithmetic obstruction to *saturation*, not a replacement for their exact gcd algorithm. Latest PR metadata checked through #421. No new universal witness or new solved degree is claimed.

## Theorem (unconditional prose proof)

Fix odd n>1, odd divisor J of n, M=n/J>=3, and prime p>n. Write F_n=1+sum_{k=1}^n X^k/k, and let Y=X^J. Let B be the monic squarefree polynomial over F_p whose roots are any Frobenius-stable set of nonidentity M-th roots y for which **every** root x of X^J=y is a zero of the actual F_n modulo p. Put b=deg B and
    P(Y)=1+sum_{h=1}^M Y^h/(J binom(Jh,J)),
    K=J binom(n,J).
All denominators are p-units. Then B^(J+1) divides P modulo p (the compression in #253/#254). Assume M=(J+1)t+1. If b=t, there is a necessarily rational residual root alpha in F_p with
    P(alpha)=0,    alpha^M=(-K)^M.
In particular, with g=gcd(M,p-1),
    gcd(P mod p, Y^g-(-K)^g) != 1.
Thus if this gcd is 1, the bound on the number of actual full-coset roots improves from Jt to J(t-1). In the split-free case g=1, the additional necessary condition for saturation is P(-K)=0 mod p.

This is a fixed-degree restriction on the possible large witness/collision primes. Define D as any common denominator of the coefficients of P, with prime factors <=n, and
    N_{n,J,g}=|Res(D P, Y^g-(-K)^g)|,  g|M.
Then N_{n,J,g} is a nonzero integer, and a prime p>n saturating the capacity must divide N_{n,J,gcd(M,p-1)}. In particular the finite collection of nonzero integers indexed by g|M bounds the exceptional saturation primes without any moving-degree distribution claim.

### Proof

Write F_n(X)=sum_{r=1}^J X^r B_r(Y), where for 1<=r<J,
    B_r(Y)=sum_{h=0}^{M-1} Y^h/(Jh+r),
and
    B_J(Y)=Y^(-1)+sum_{h=0}^{M-1}Y^h/(Jh+J).
At a full fibre, all B_r(y)=0: the polynomial in X of degree <=J-1 obtained by replacing X^J by y vanishes at all J distinct roots of X^J=y. Also S(y)=0 for S(Y)=sum_{h=0}^{M-1}Y^h because y^M=1 and y!=1.

Set D0=JY d/dY. Then (D0+r)B_r=S, including r=J since the Laurent term cancels. Let C=sum_r (-1)^(r-1) binom(J-1,r-1) B_r. The elementary partial-fraction identity
    sum_{r=1}^J (-1)^(r-1) binom(J-1,r-1)/(z+r)
       =(J-1)!/product_{r=1}^J(z+r)
gives Y C=P (J odd). To see the multiplicity directly, iterate (D0+r)B_r=S:
    D0^k B_r=(-r)^k B_r+sum_{i=0}^{k-1}(-r)^(k-1-i) D0^i S.
The alternating binomial finite difference annihilates polynomials in r of degree <J-1. For k<=J the only possible surviving term has k=J, i=0, and contains S(y)=0. Thus D0^k C(y)=0 for every 0<=k<=J. Because p>n>=J and y!=0, ordinary derivatives through J also vanish (triangular conversion with diagonal (Jy)^k); hence P has multiplicity at least J+1 at every root of B. This rederives the existing capacity rather than assuming any formalization of #253.

If b=t, comparison of degrees and leading coefficient 1/K gives P=K^(-1)(Y-alpha)B^(J+1), with alpha in F_p. The constant term 1 gives
    1=K^(-1)(-alpha)B(0)^(J+1).
As every root of B is an M-th root of unity and M is odd, B(0)^M=(-1)^b. Since J+1 is even, raising the constant equation to M yields alpha^M=(-K)^M. Both alpha and K are nonzero modulo p. The ratio alpha/(-K) has order dividing both M and p-1, proving the asserted gcd condition. If the condition fails, b<=t-1.

To show the integer resultant is nonzero, the positive rational coefficients c_h of P have c_0=1, c_1=1/J and are decreasing for h>=1. For M>=3 every ratio c_h/c_(h+1) is strictly less than K=1/c_M: at h=0 use J<K; for h>=1 use c_h<=1 and c_(h+1)>=c_M, with strictness because equality c_h=1 is possible only J=h=1, and then h+1<M. Let R=max c_h/c_(h+1). The coefficients of P(RZ) are nondecreasing and positive, so every complex root has modulus <=1 in the variable Z (multiply by 1-Z and compare the leading term to the sum of the nonnegative coefficient differences at |Z|>1). Thus every root of P has modulus <=R<K, whereas all complex roots of Y^g-(-K)^g have modulus K. No common complex root exists. Clearing denominators by D preserves this; reduction mod p preserves both degrees because p>n, and a common mod-p root implies p divides the integer resultant. QED.

## Connection to actual conductor cancellations

For d|n, p>n, let f_d=ord_d(p), B_d=ord_rad(d)(p), and J_d=d/gcd(d,p^B_d-1). In an actual singular Frobenius orbit of order d, the standard LTE/order argument of #253 identifies the full J_d-root fibres; hence any J|J_d gives full J-root fibres. Distinct selected singular orbits or conductors are disjoint, and the projection of full J-fibres divides cardinality by J. If a_d is the number of actual singular orbits selected in conductor d, the degree b above is sum_d f_d a_d/J. This yields the following strictly sharper relaxation of #254 at every p>n satisfying M=(J+1)t+1:
    sum_d f_d a_d <= J(t-1)   if gcd(P,Y^g-(-K)^g)=1.
Otherwise the previous bound Jt applies. The refinement is simultaneous across the actual selected conductor block, not a new fixed-prime valuation formula. Combine with #395's even-clique row budgets under the hypothesis that the discriminant is a square. For n=s^2, disc(F_n) has the squareclass of the actual positive product of integral norms R_d; an odd total valuation would solve that degree. But the new inequality bounds root counts, not valuation depth, and cannot force the existence of a nonzero odd row. In particular it does not forbid every even cancellation configuration or the all-even case. No claim that this bound dominates the exact #254 polynomial gcd or the synchronized collision index.

## Strict arithmetic control and independent verification

Hard n=49 (k=5), p=67>n, J=1, M=49, t=24, gcd(49,66)=1. Both ord_7(67) and ord_49(67) equal 3 (and their lifting defects are 1). The old capacity allows 24 roots: e.g. one order-7 and seven order-49 orbits, an available orbit census with even total number of odd-sized orbits. The actual F_49(-49)=34 mod 67, so this saturation configuration is impossible; the new bound is 23 roots, or 21 after rounding to a multiple of the residue degree 3. The full actual gcd is trivial at this prime, so this is a strict improvement of the *support relaxation*, not an actual nonzero row, not an assertion that the old exact gcd admitted it, and not new degree coverage.

Independent local Python 3.13.5 / SymPy replay: 210 actual polynomial controls, 95 non-saturation filters, 3 nonempty fibre controls. The actual fibre gcd is computed from residue classes of the original harmonic coefficients, not from the compressed polynomial. Verified divisibility of P by B^(J+1), every tested non-saturation implication, and the exact hard control. The experiment does not prove the theorem and is not evidence of universal coverage.

Lean 4.36.0 now compiles `Yamamura.Research.ResidualRootCosetCapacity`: kernel-checked capacity inequalities, field residual-product identity, exact hard-degree/refined-capacity dimensions, and replay dimensions. Polynomial finite differences, multiplicity, cyclotomic-fibre/coset bridge, resultant primality restriction, and concrete root application remain unformalized. Local verification: PASS independent Python/SymPy checker (210 actual polynomial controls, 95 non-saturation filters, 3 nonempty fibre controls, strict `n=49,p=67` capacity 24 -> 21); PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. Draft per AGENTS.md. No formal promotion or change to Target, Result, graph, STATUS, route, workflows or verifier.

Replay:
    python3 Yamamura/Research/check_residual_root_coset_capacity.py
    lake exe cache get
    lake env lean Yamamura/Research/ResidualRootCosetCapacity.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

First formal goal: compile elementary candidate; then polynomial finite differences, multiplicity, residual factor and the arithmetic bridge. First mathematical gap: force failure of **all** even cancellation possibilities or prove a nonzero odd row/negative unit for every hard degree. The refined saturated-case restriction does not provide that existence or exclude a previously unresolved degree. In particular #396's exact local formula and #397/#402's compressed global squareclass do not resolve this gap.

## Lean verification status

`Yamamura.Research.ResidualRootCosetCapacity` now compiles under Lean 4.36 and is kernel-checked: saturated/strict coset capacity `b ≤ t` / `b ≤ t−1` under the `(J+1)` measure, and the residual linear-factor constant-term power identity `a^M = (−c⁻¹)^M` in a field. Registered as graph node `residual-root-coset-input`. Polynomial multiplicity, residual root bridges, and resultant nonvanishing remain unformalized.
