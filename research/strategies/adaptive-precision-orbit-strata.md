# Adaptive precision descent and factorization-free orbit strata

Refs #1 (target, exploration), #202, #214, #248, #283, #354, #368, #371, #372. Scope: https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7549168222.
Primary role: mathematical research. This is an unconditional algebraic reduction, not a universal prime existence theorem. No change to Target, Result, graph or selected route. Lean 4.36.0 not run.

## 1. Exact precision descent, including ramification

Let n=s² be an odd square >1, p an odd prime <=n, e=floor(log_p n), m=floor(n/p^e), A(X)=p^e F_n(X) in Z_p[X], G_N=(X^N-1)/(X-1). Fix k>=1, h=max(e-k+1,0), a=v_p(n), d=p^min(a,h), N=n/d. Define the actual sparse prefix
```
B(X)=p^e + sum_{j=1}^{floor(n/p^h)} (p^(e-h)/j) X^j.
```
All coefficients are p-integral. If h>0, each omitted index i has v_p(i)<=h-1 and therefore v_p(p^e/i)>=e-h+1=k. If h=0 there are no omitted indices. Thus A(X)=B(X^(p^h)) mod p^k, and deg B < p^k (also when h=0, since e+1<=k then).

Write C=Res(G_n,A). The power map mu_n -> mu_N, z -> z^(p^h), is surjective with d points in each fibre. Omitting z=1 removes one point from the identity fibre only. Evaluate the coefficient congruence in the ring of integers of a splitting field and multiply. Since both products are rational p-adic integers, the congruence descends:
```
C = B(1)^(d-1) Res(G_N,B)^d  (mod p^k).
```
This requires neither p∤n nor distinct reductions nor first-order nonvanishing. It is an exact congruence, not an equality of valuations for zero residues. For n odd square, disc(F_n)=n p^(-e(n-1)) C, whose prefactor is a nonzero rational square (F_n'=G_n, sign is positive as n=1 mod 8). Hence C carries the actual local square class.

Stronger transfer: if all B(w), w in mu_N, occurring in the product have valuation <k, then the corresponding actual evaluations A(z) have the same valuations, and their ratios to B(w) are units with residue 1. The product of the ratios is Galois invariant, hence in 1+p Z_p, a square. In particular C has exactly the valuation of the displayed compressed product and the same local square class. Since d is odd, that class equals [Res(G_N,B)]. This generalizes the fibre argument of #372 to an arbitrary exponent descent and gives a congruence even when the stronger transfer fails. When d=1 there is no identity-factor hypothesis.

## 2. Factorization-free tame orbit filtration

Suppose h>=a, so N=r=n/p^a is prime to p and d=p^a. In particular this includes every unramified p at every k. Put H(X)=sum_{j=1}^m X^j/j in F_p[X]. Since e>=1, reduction of B is H(X)^(p^(e-h)). (The field coefficient Frobenius is trivial.) Thus S_1=gcd(G_r,H) is monic squarefree and deg S_1<=m-1 (the X factor cannot occur). The complementary factor C_0=G_r/S_1 is coprime to H, and its unit product is U_0=Res(C_0,H) in F_p^*. If d>1, additionally require B(1) nonzero modulo p^k, and set v_0=v_p(B(1))<k. Otherwise set v_0=0.

The following procedure uses only polynomial gcd, modular powering and norms, no irreducible factorization or choice of p-adic roots. Given a nonconstant monic divisor S_j of S_1, take any monic integer lift S_j^* and work in R_j=(Z/p^k)[X]/(S_j^*). Let x be the image of X and choose u>=0 with p^(k-1)u=1 mod r. Set
```
t=x^(p^(k-1)u).
```
Since x^r=1 mod p, x^r is 1 plus a multiple of p. For any commutative ring, (1+p z)^(p^(k-1))=1 mod p^k by repeated binomial expansion. Hence t^r=1 in R_j and t=x mod p. The lift is canonical: the derivative of X^r-1 at x is a unit mod p, so any two such lifts coincide, inductively lifting modulo each power of p. Equivalently the finite free algebra R_j is a product of unramified rings modulo p^k, because S_j mod p is squarefree; in each component t is the unique lift of its residue root satisfying t^r=1. This argument also proves independence of the chosen monic lift, after the canonical identification of components.

At stage j (1<=j<k), all components of B(t) are divisible by p^j by induction. Since R_j is free in the power basis of x, divide each coefficient by p^j and reduce mod p to obtain L_j in F_p[X]/S_j; the result is well-defined since j<k. Define
```
S_(j+1)=gcd(S_j,L_j),   D_j=S_j/S_(j+1).
```
Then D_j is precisely the product of residue factors whose corresponding B evaluations have valuation exactly j. S_(j+1) records all remaining valuations >=j+1. This proves the induction (and is valid even if H has repeated roots). When S_j=1 use empty products, and stop. Require S_k=1 for a completed certificate. The normalized unit for the tame product is
```
U=Res(C_0,H) * product_{j=1}^{k-1} Res(D_j,L_j) mod p,
V=sum_{j=1}^{k-1} j deg D_j = sum_{j=1}^{k-1} deg S_j.
```
Every factor of U is nonzero. Each root evaluation with valuation j contributes a factor p^j; its normalized residue is L_j at that root. The complementary root product of B mod p is U_0 raised to p^(e-h), which equals U_0 in F_p. This proves both equalities without assuming simple roots of H. The last equality for V follows by telescoping. The stronger transfer above now applies to every relevant fibre. The actual discriminant has
```
v_p(disc)=a-e(n-1)+d V+(d-1)v_0,
Legendre(normalized disc unit,p)=Legendre(U,p).
```
The factors n/p^a and B(1)'s normalized unit to exponent d-1 are squares because n=s² and d is odd. The exponent d also does not change quadratic character. In particular
```
disc(F_n) not in Q_p^2  iff  V is odd OR Legendre(U,p)=-1
```
for a completed certificate. There is no global collision assumption.

At k=2 the test is especially simple: compute S_1, t, L_1 and gcd(S_1,L_1). If the last gcd is 1, the singular valuation parity is deg S_1 mod 2. A unique odd-degree Frobenius orbit with odd depth, with all other contributions even, forces odd valuation. For p∤n, a conductor-specific filtration is obtained by intersecting each D_j with Phi_c mod p for c|n, c>1. Distinct conductors are disjoint since p∤n. Then the exact actual cleared norm factor valuation is sum_j j deg gcd(D_j,Phi_c); the scalar LCM(n)/p^e is a p-unit. If this is odd for exactly one c, one obtains a genuine single-coordinate parity row. A single odd-degree orbit alone is not enough if another odd contribution occurs.

## 3. Explicit remaining universal selection theorem

Sufficient (unconditional, not proved): for every odd s in the third dyadic quarter, beyond any rigorously certified finite range, find an odd prime p<=s² and k>=1 with h>=a, with the identity test if d>1, S_k=1, and either sum_j deg S_j odd or U a quadratic nonresidue. The band and depth are allowed to depend on s. All singular computations use quotient degrees <=m-1, not n; the sparse B has degree <p^k. The complementary resultant can be computed modulo p via monic division and multiplicativity, or as a small resultant using the nonsingular part of H with multiplicities retained. No assertion that arbitrary precision always stays small: k may increase with n. For p∤n, if all actual critical values are nonzero, sufficiently large k completes this certificate: once h=0 B=A and finite valuations are exhausted. Thus for unramified p<=n this is an exact criterion, but the restriction p<=n itself is not established universally and no depth bound is proved. For p|n, the requirement h>=a can fail at deeper precision; the congruence in Section 1 still holds, but this tame filtration is then not applicable.

This changes the open obligation from a collection of fixed-p examples into a precise prime/depth selection problem with explicit algebraic predicates. It is not a proof of the selection theorem or an equivalent reformulation that guarantees a small prime. The all-positive patterns of #214, singular-only counterexample n=49 of #248, and fixed-prime barriers remain relevant. Neither GRH nor density-one estimates are used or claimed to settle it.

## 4. Reproduction and formalization status

`node Yamamura/Research/check_adaptive_precision_orbit_strata.js` uses exact BigInt arithmetic, modular polynomial division and independent full-size multiplication determinants (Bareiss with exact division). Executed the same function in hosted V8: 237 full-vs-compressed congruences, 204 completed certificates checked at valuation+1 precision, including 17 ramified cases, 4 singular certificates, 36 negative unit signs and 4 odd valuations (counts include repeated precisions and odd nonsquare controls; not distinct degree coverage). n=49, p=19 and 23 independently return valuation zero and negative unit sign at k=1. No depth>=2 in this replay. A separate Python 3/SymPy exact control at odd nonsquare n=195,p=31 gives gcd(H,G_n)=X-14, A(t)=18259=31²*19 mod 31³, complementary norm 14 and normalized product 18 mod 31, a square. This illustrates why failure at k=2 need not imply an odd valuation; it is not a hard-square witness.

Lean 4.36.0 now compiles `Yamamura.Research.AdaptivePrecisionOrbitStrata` with no `sorry`: kernel-checked torsion exponent lifting, periodic exponent reduction, odd-fibre square-factor arithmetic, exact hard-degree dimensions, and replay dimensions. Finite free quotient ring construction, p-adic filtration/descent congruence, repeated harmonic roots, nested gcd strata, local square-class transfer, normalized unit tests, resultant factorization, and the actual discriminant endpoint remain unformalized. Local verification: PASS hosted V8 checker (237 full-vs-compressed congruences, 204 completed certificate comparisons, 17 ramified and 4 singular checks, recovered n=49,p=19,23 unit witnesses); PASS independent Python/SymPy depth-two control; PASS 8 repository unit tests; PASS `python3 scripts/verify.py --report .lake/imports.json`: 18254 Lake jobs completed successfully, both module kernel replays passed, and the forbidden-construct/import audit exited successfully. First remaining formal goal: establish exponent lifting in finite free quotient rings and the valuation-stratum bridge. Next:
```sh
node Yamamura/Research/check_adaptive_precision_orbit_strata.js
lake exe cache get
lake env lean Yamamura/Research/AdaptivePrecisionOrbitStrata.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

## Lean verification status

`Yamamura.Research.AdaptivePrecisionOrbitStrata` now compiles under Lean 4.36 and is kernel-checked: the torsion-lift algebra `(x^(P·u))^r=1` from `(x^r)^P=1`, exponent-one-mod-period reduction, and odd-fibre square-factor decomposition `b^(2t)·c^(2t+1)=(b^t·c^t)^2·c`. Registered as graph node `adaptive-orbit-strata-input`. The finite quotient torsion-lift, valuation-stratum bridge, resultant descent congruence, and nested gcd strata remain unformalized.
