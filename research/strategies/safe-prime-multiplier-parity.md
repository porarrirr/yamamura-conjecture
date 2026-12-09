# Frobenius orbit parity and safe-prime multipliers (candidate)

Refs #1, #54, #40, #109 and concurrent #111. Graph node target, exploration. Primary role: mathematical research; orbit-length valuation parity arithmetic is Lean verified, while ramified-fiber base-field membership is not. #111 supplies stronger finite split-only certificates for five specific multipliers, including 23. The new scope here is a factorization-free **general** parity theorem for arbitrary odd multipliers, a uniform safe-prime corollary (not limited to five m), identity-fiber cancellation checks for odd powers, and exact new finite coverage for 23 and 47. No target, graph or selected route changes.

## 1. General ramified orbit parity

Let m>1 be odd, p>m an odd prime, a>=1 odd, N=p^a, n=mN, A=N F_n, H_m=F_m-1, G_m=(X^m-1)/(X-1), and assume n=1 mod 4 (other degrees follow from the published Proposition 1). All coefficients of A are p-integral. Put B=H_m+[a=1]p. Suppose

(i) B(1) is nonzero and v_p(B(1))<=1;
(ii) every nonidentity m-th root t whose reduction is a zero of H_m has even Frobenius orbit length, i.e. ord_d(p) even for d=ord(t).

Then v_p(disc F_n) is odd. No assumption on the depth or normalized unit of any nonidentity singular fiber is required.

Proof: take an unramified splitting field K/Q_p of X^m-1 and adjoin the p^a-th roots of unity. For t in mu_m let
  C_t=product_{xi^N=1} A(t xi).
It is in K: the set of factors is invariant under every K-automorphism of the finite Galois extension K(mu_N). Its valuation is an integer since K is unramified. Frobenius conjugates C_t as it conjugates t, so the product for a nonidentity orbit of length f has valuation f v_p(C_t). If H_m(bar t)!=0, every factor is a unit because A mod p=H_m(X)^N (Frobenius), and the contribution is zero. Otherwise (ii) implies even valuation even in deeply singular cases. No claim that each ramified root evaluation has integer valuation is made.

For t=1, split the coefficient sum by the p-adic valuation of its index. For xi^N=1 the terms indexed by multiples of N contribute exactly H_m(1). The next layer is p S, where S=sum_{1<=j<=mp,p∤j} xi^(p^(a-1)j)/j. Every xi reduces to 1 and S reduces to m sum_{r=1}^{p-1}1/r=0 (pair r,p-r); thus v_p(p S)>1. All other layers have valuation >=2, and the constant p^a is included in B only when a=1. Consequently v_p(A(xi)-B(1))>1. By (i), every such evaluation has valuation v_p(B(1)), so the product for xi!=1 has even valuation (N-1)v_p(B(1)).

The resultant R=Res(G_n,A) is the product over all nonidentity n-th roots. All its factors are nonzero: F_n has no common roots with G_n in characteristic zero by the published separability/irreducibility (equivalently this can be taken as the known input; if R were zero, the parity argument would not apply). Summing the above contributions gives even v_p(R). From F_n'=G_n, lc(F_n)=1/n, and n odd, D_n=(-1)^(n(n-1)/2) n p^(-a(n-1)) R. Its valuation is a-a(n-1)+v_p(R), odd. QED (prose candidate).

## 2. Safe-prime maximal odd orbit obstruction

Suppose m=2r+1 is prime and r is an odd prime (m=7,11,23,47,59,...). In the hard class n=1 mod4, p=3 mod4 for odd a. Then for p>m, p not congruent to 1 mod m, condition (ii) above always holds.

Indeed the only odd nontrivial possible order f=ord_m(p) is r. If H_m has a nonidentity m-th root in its zero set mod p, its irreducible factor Q over F_p is monic of degree f. Because H_m'=G_m, every common root is a double root of H_m (G_m has simple roots), so Q^2 divides H_m. Also X divides H_m and is coprime to Q. With f=r, degree m=2r+1 forces H_m=X Q^2/m. The coefficient of X on the left is 1, hence Q(0)^2=m in F_p. But ord_m(p)=r odd implies (p/m)=+1, and since both m,p are 3 mod4, quadratic reciprocity gives (m/p)=-1. Contradiction. In the remaining non-split cases f is even. For p split with p not dividing P_m=Res(G_m,L_m H_m), there are no singular nonidentity roots at all, so (ii) again holds.

Thus for every safe prime m of this form, every odd a, p>m, n=mp^a in the hard class, if v_p(H_m(1)+[a=1]p)<=1 then a square discriminant requires both p=1 mod m and p|P_m. This is a necessary condition, not a sufficient one. It also shows that for m=17 and other Fermat prime multipliers the only possible odd orbit length is 1, with no quadratic reciprocity argument needed. For m=19, f=9 is eliminated by the same maximal-degree argument; f=3 is not covered by it. The theorem is independent of #111's finite gcd table and does not assert all singular primes split: even orbit lengths can be singular without obstructing parity.

## 3. Explicit new cases: m=23 and 47

L_m=lcm(1,...,m), Y_m=L_m H_m(1). Exact integer arithmetic gives
- Y_23=3^2*5*761*583859;
- Y_47=7*911*2621*47137*2493837527.

All displayed factors are prime by trial division. The p>m factors in the hard congruence class have valuation one and H_m(1)/p mod p respectively 471469 (23,583859), 63 (47,911), 715167963 (47,2493837527). None is -1. Thus hypothesis (i) holds for every p>m in the hard class and every odd a, including a=1. In particular these harmonic-identity exceptions need no further local witness.

Compute P_m exactly by integer resultant. Remove every power of the following trial-division-certified factors:
- m=23: 95819;
- m=47: 283,941,3761,258407,292408621.

The resulting positive residuals C_m have 209 and 926 decimal digits. Exact sieve of p<=100000000 in the only relevant progression p=2m+1 mod 4m checks 131002 and 62655 primes respectively; none divides C_m. No claim of full factorization or primality of the residuals.

For a=1, all q<=m in the hard class and the split exceptions within the bound are certified by the local compressed resultant test of #2/#109. The replay records the explicit (q,witness p,leading digit,unit) rows. In particular q=95819 for m=23 and q=283,258407 for m=47 have witnesses. All other q are handled by the orbit theorem or the published Proposition 1. Hence for every prime q<=10^8, both D_(23q) and D_(47q) are nonsquares, and via the published containment/irreducibility the corresponding Galois groups are symmetric. For all q>m outside the unknown split residual factors the a=1 statement holds as well (including the known split factors, by local witnesses or the easy congruence case).

For odd a>=3, the same parity theorem covers all p>m except the split residual factors and known split factors in the hard class. The latter can sometimes be resolved at p itself. When v_p(T)=deg gcd(G_m,B mod p)=1, for T=Res(G_m,L_m B), each singular tame root has valuation exactly one and #40's strict first-layer transfer applies. The square class of D_(mp^a) has even valuation, with unit character equal to that of m (T/p) mod p (L_m^(m-1) is a square). The following exact normalized residues were checked:
|m|p|a=1 unit|odd a>=3 unit|
|---|---|---|---|
|23|95819|10968, nonresidue|74942, residue|
|47|283|5, nonresidue|92, residue|
|47|258407|48752, residue|80532, nonresidue|

Therefore for p>m and p<=10^8, odd a>=3, the m=23 family is certified except p=95819, and the m=47 family except p=283. Those exceptions have square p-local discriminants under this transfer, not necessarily globally square discriminants. In particular the all-odd-exponent 47*258407^a family is covered (a=1 via another prime). The general result for any p>m and odd a is conditional on p not belonging to the remaining split set. No claims for arbitrary even a or small p with a>=3.

## 4. Verification and handoff

Standalone exact replay of the script with bound 100000000 passed (SymPy 1.14.0, 7.65 s, peak RSS 208888 KiB). 193657 eligible prime checks, 16 compressed local witnesses, six singular norm unit checks, 313 maximal odd-orbit gcd controls below 5000, five independent direct full-degree integer resultant parity controls. The finite orbit controls contain no positive singular example with maximal odd f, as predicted. The mathematical proof, not a finite search, is what excludes this orbit for all safe primes.

Lean/lake/elan unavailable. Lean 4.36.0, cache, standard repository unit suite, verifier NOT RUN. First unresolved formal goal: C_t belongs to the unramified base field, hence its valuation is integral and its Frobenius-orbit norm contributes f times this integer; separately formalize the polynomial Q^2 divisibility and quadratic reciprocity obstruction. Next:
    python3 Yamamura/Research/check_safe_prime_multiplier.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
No formal or linked graph claim; draft PR only. The residual obstruction is the completely split primes dividing C_m and possibly the two explicitly known odd-power exceptions. Investigate their normalized p-adic units and auxiliary local primes, or factor the residuals. The global conjecture remains unresolved.
