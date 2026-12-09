# Mixed Cauchy rank: sharper small-prime primitive support

Refs #1, #53, #69, #79; target/exploration. Primary role mathematical research; the mixed Cauchy arithmetic endpoint is Lean verified, while block rank/row span are not. Candidate only, no selected-route or graph changes.

## Claim

Let q be an odd prime, a>=1, n=q^a, p<=n a prime distinct from q, e=floor(log_p n), m=floor(n/p^e), b=ord_q(p), t=v_q(p^b-1), Q=q^max(0,a-t), and R=Res(Phi_n,lcm(1,...,n) F_n). If p divides R, then b>=3 and

    m >= Q*(Q+b-1)+1,
    4*t > 3*a.

In particular for n=q^(2k), t>=floor(3k/2)+1, improving #79's exponent for even k>=2. For n=q^4, every small prime dividing the primitive norm must satisfy p^(q-1)=1 mod q^4 (full Teichmuller congruence, not merely mod q^3). The bound improves #79's bQ+(Q^2+1)/2 by (Q-1)^2/2.

## Proof

Modulo p the denominator-cleared polynomial is a nonzero scalar times H_m(X)^(p^e), where H_m(X)=sum_{j=1}^m X^j/j. Since p!=q, divisibility of R gives a root x of exact order n with H_m(x)=0. Its degree is ord_n(p)=bQ by LTE. For completeness b=1 or 2 is impossible: when t<a, p>=q^t+1 for b=1 and p>=q^t-1 for b=2, implying m<=n/p<Q or <2Q, respectively. For t>=a the same inequalities with q^a in place of q^t imply p>n or m<=1, respectively. These contradict bQ<=m (indeed H_m has a zero at 0 in addition to x's conjugates).

Put y=x^Q, whose degree over F_p is b, and [F_p(x):F_p(y)]=Q. The powers x,...,x^Q form a basis over F_p(y). Write m=QK+s, 0<=s<Q. The grouped rows

    P_r(Y)=sum_{j=0}^{K-1} Y^j/(r+jQ) + [r<=s]Y^K/(r+KQ),
    1<=r<=Q,

satisfy P_r(y)=0 by the basis and H_m(x)=0. (The last term is absent for r>s, not a quotient with an invalid denominator.) K>=1 by bQ<=m.

Unlike #79, combine all rows into the same Q-by-(K+1) matrix, padding the short rows with zero. Its first K columns are a single full Cauchy matrix. Every square minor there is nonsingular: r and jQ differences are nonzero mod p, and every denominator r+jQ lies in [1,QK] subset [1,m], with m<p. Thus the row rank is at least min(Q,K).

All rows represent polynomials of degree <=K divisible by the minimal polynomial of y, a b-degree polynomial. Their span has dimension <=max(K+1-b,0). Since b>=3, K<=Q would imply min(Q,K)=K>max(K+1-b,0), impossible. Therefore Q<K and Q<=K+1-b. When s=0, the rows lie in the smaller degree<K space, giving Q<=K-b. Consequently K>=Q+b-1, and either K>=Q+b or s>=1. In both cases m>=Q(Q+b-1)+1.

For any p<=n, m<sqrt(n): if p<=sqrt(n), m<p; otherwise e=1 and m=n//p<sqrt(n). The new bound yields Q^2<m<q^(a/2). If t<a then q^(2(a-t))<q^(a/2) and 4t>3a; if t>=a the inequality is immediate. Since b divides q-1 and q does not divide (q-1)/b, LTE also gives v_q(p^(q-1)-1)=t. This proves the corollaries.

## Strict exclusions and verification

Columns: q,a,p,b,t,Q,m,old lower bound,new lower bound.
```
13 10 822557039 4 9 13 167 137 209
19 7 2342959 6 6 19 381 295 457
31 7 40373093 6 6 31 681 667 1117
43 7 119612113 14 6 43 2272 1527 2409
53 6 10000453 13 5 53 2216 2094 3446
151 4 25667 25 3 151 20255 15176 26426
```
The final row demonstrates strict improvement of the exponent congruence in degree 151^4. The first, fifth, and sixth examples are square degrees. All primality and numerical conditions verified (the example primes are <2^64); direct modular polynomial gcd for the first three additionally excludes primitive roots. The accompanying exact replay checks 1111 prime pairs for q<40, q^a<=1000, with zero primitive hits, and 464 mixed rank matrices. This zero-hit scan does not assert the absence of primitive hits outside its scope. Python/SymPy 1.14.0, 7.15 seconds, peak 128652 KiB.

Replay: python3 Yamamura/Research/check_mixed_cauchy_support.py (requires SymPy).
Lean, cache, standard unit tests and verifier NOT RUN; no Lean/lake/elan in execution environment. The separate Lean candidate proves only the final arithmetic inequality conditional on rank-derived bounds. First formal obligation: full Cauchy block rank, then grouped row span (building on #79); first standalone candidate command: lake env lean Yamamura/Research/MixedCauchySupport.lean. Then lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py.

## Remaining obstacle

The result restricts small p only, not p>n, and does not show the existence of any odd valuation or a nonsquare local unit for the full discriminant. In particular the split-prime cancellation example #73 remains. The next targeted test is to combine the full-Teichmuller restriction for fourth-power degrees with factorwise mod-8 constraints (#69/#96) and test cross-layer gcd at the surviving split primes. No claim of universal isolation or proof of Yamamura.
