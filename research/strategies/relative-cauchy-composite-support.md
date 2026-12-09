# Relative Cauchy support for composite orders and large primes

Refs #1 (target/exploration), #53, #74, #79, #102. Primary role: mathematical research. Candidate prose proof, not Lean-verified. No target, active route or graph changes. The prime-power small-prime bound is already in #102; the delta here is arbitrary composite exact orders and a residue-degree-sensitive large-prime bound beyond #74.

## Exact claims

Let n>1 be odd, d>1 divide n, p be prime with p not dividing d, L=lcm(1,...,n), R_d=Res(Phi_d,L F_n). Put
    f=ord_rad(d)(p), g=gcd(d,p^f-1), D=d/g.
If p divides R_d, then:

* for p<=n, set e=floor(log_p n), m=floor(n/p^e). If f>=2, necessarily m>=D(D+f-1)+1. In particular D<n^(1/4) and gcd(d,p^f-1)>d/n^(1/4).
* for p>n and D>1, writing h=n/D, necessarily h>=max(D+1,D+f-1). This strengthens the previous h>D condition of #74 whenever f>=3.
* for primitive d=n and p<=n, odd valuation of R_n can occur only with f odd >=3 and gcd(n,p^f-1)>n^(3/4).

The bounds do not assert a prime divisor exists with odd valuation, nor do they control cancellation among different orders.

## Relative extension: composite orders

Write d=product q^a_q, all q odd. Since f is the order modulo rad(d), each q divides p^f-1. LTE gives v_q(p^(fj)-1)=v_q(p^f-1)+v_q(j) for every j>=1. Every exponent making p^k=1 mod d is a multiple of f. Thus the least possible j is product q^max(0,a_q-v_q(p^f-1))=D; ord_d(p)=fD. In particular this handles cross-prime factors of f, which cannot simply be ignored by multiplying independent orders.

If x has order d in an algebraic closure of F_p and y=x^D, y has order g. Since rad(d)|g and g|p^f-1, ord_g(p)=f. Hence [F_p(y):F_p]=f, [F_p(x):F_p(y)]=D. The powers x,...,x^D (or 1,x,...,x^(D-1)) form a basis over F_p(y). This is the only extension hypothesis needed for the Cauchy argument.

## Small primes: extend #102

Reduction of L F_n modulo p is a nonzero scalar times H_m(X)^(p^e) with H_m(X)=sum_{j=1}^m X^j/j and m<p. The resultant condition supplies a primitive d-th root x with H_m(x)=0. Its degree is fD and x is nonzero, so m>=fD+1.

Write m=DK+s, 0<=s<D. Group by the basis x,...,x^D. Each row polynomial
    P_r(Y)=sum_{j=0}^{K-1} Y^j/(r+jD) + [r<=s]Y^K/(r+KD), 1<=r<=D
vanishes at y (the final term is absent for r>s). K>=1 by the degree bound. The common first K columns form a Cauchy matrix: row/column differences are nonzero mod p and every denominator is between 1 and m. Its rank is min(D,K); consequently the full row rank is at least min(D,K). All row polynomials are multiples of the minimal polynomial of y of degree f, so their span has dimension at most max(K+1-f,0). If f>=2 and K<=D, this contradicts rank K. Therefore K>D and K>=D+f-1. If s=0, the polynomial space has degree <=K-1, so K>=D+f. In both cases m>=D(D+f-1)+1. This is the #102 argument with the composite extension justified explicitly above. Since m<sqrt(n) for every p<=n, D^2<m<sqrt(n).

For primitive d=n and f=1, g|p-1 so p>=g+1 and m<=n/p<D, contradicting degree fD. Also for p not dividing d, the unramified factor degrees of Phi_d are all fD; the norm valuation is a multiple of fD. Since D is odd, an odd valuation requires f odd, and the f=1 case was excluded. At p dividing n, the primitive norm is not addressed by this argument; the primitive parity claim above explicitly concerns p not dividing n.

## Large primes: new rank inequality

For p>n, L is a p-unit, so a common root satisfies F_n(x)=0. Let h=n/D (integer). For r=1,...,D-1, the coefficients in the basis 1,x,...,x^(D-1) are
    Q_r(Y)=sum_{j=0}^{h-1} Y^j/(r+jD).
They must vanish at y. The constant term 1 appears only in the r=0 row, which is NOT used. The (D-1)-by-h coefficient matrix is Cauchy, with rank min(D-1,h). The polynomials are multiples of the f-degree minimal polynomial of y, so rank <=max(h-f,0). This rules out h<=D-1, and otherwise gives h>=D+f-1.

For the independent h>=D+1 bound (#74), y^h=1 and y!=1 (g contains rad(d)). The numerator N(T)=sum_{j=0}^{h-1} y^j product_{l!=j}(T+lD) has degree <=h-2 because sum y^j=0. It is nonzero at T=0 (only j=0 survives, with nonzero product since p>n). Each r=1,...,D-1 is a root, hence D-1<=h-2. Combining proves the asserted max bound.

## Strict examples

Small-prime columns n,d,p,m,f,D, new lower bound:
    45125 45125 251 179 9 19 514
    38074045953889 13680936383 78017 6255 7 841 712328
The first is a composite primitive norm (5^3*19^2); the second n=(23*29^3*11)^2 is a square with a composite exact-order factor. Both satisfy fD<=m-1 and f odd, so the old elementary degree/parity test does not exclude them. Direct modular powering and inclusion-exclusion of root sets independently certifies the first gcd is zero; the second is an arithmetic exclusion, not a direct huge-degree gcd.

Large-prime columns n=d,p,f,D,h,new lower bound D+f-1:
    2380691 2389297 828 1369 1739 2196
    12528119 12528863 435 3481 3599 3915
Both satisfy h>D, so pass #74's relative degree threshold. The latter has odd residue degree, so it is also eligible under the old valuation parity restriction. Both are now excluded by the rank inequality; no enormous polynomial gcd was performed for them.

## Verification / handoff

Python 3.13.5/SymPy 1.14.0 exact replay: 1681 small-prime relative-extension gcd controls for odd n<=301, all divisors d>1 with p not dividing d and D>1; 1248 exclusions, 27 still eligible under the degree bound, zero common-root hits in this finite scope. 167 large-prime controls for odd n<=101 and n<p<n+70, zero hits. Four strict examples including one independent modular gcd. Runtime 1.78 s, peak RSS 130072 KiB. No extrapolation of zero-hit scan.

Replay: python3 Yamamura/Research/relative_cauchy_composite.py.
Lean/lake/elan unavailable, git DNS failed; lake cache, repo unit tests, Lean and scripts/verify.py NOT RUN. First unresolved formal goal: ord_d(p)=fD using odd-prime LTE and simultaneous divisibility; next the relative field dimension, full Cauchy rank, and polynomial multiple-space dimension. Once formalized, connect #102's existing matrix argument and #74's large-prime numerator proof. Next command: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py.

The central obstruction remains pointwise existence of a nonsquare total discriminant for arbitrary odd squares and remaining nonsquare degrees. Support exclusion alone gives neither odd valuations nor a nonresidue unit; #73's split-prime cancellation remains untouched. This is a mathematical candidate and not a proof of Yamamura.
