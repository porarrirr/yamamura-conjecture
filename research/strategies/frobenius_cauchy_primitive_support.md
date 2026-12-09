# Frobenius–Cauchy obstruction for primitive cyclotomic support

Refs #1 (target, exploration), #53 (primitive prime support), #62 (general odd-square cancellation). Primary role: mathematical research. No target, route or proof-graph changes. All arguments are candidates pending independent review/formalization.

Let q be an odd prime, a>=1, n=q^a, L=lcm(1,...,n), A=L F_n, and R=Res(Phi_n,A). Let p<=n be a prime distinct from q; e=floor(log_p n), m=floor(n/p^e)<p, H_m(X)=sum_{j=1}^m X^j/j over F_p. Write b=ord_q(p), t=v_q(p^b-1), Q=q^max(0,a-t). Then ord_n(p)=bQ by LTE. By #53's reduction (also immediate from A mod p=(L/p^e) H_m(X)^(p^e)), p|R implies that H_m has a root x of order n in an algebraic closure of F_p, and b>=3. We use #53's argument for b=1,2: if t<a then p>=q^t+1 for b=1 and p>=q^t-1 for b=2, making n/p<b q^(a-t) (strict for q^t>=3); if t>=a, b=1 would force p>n, and b=2 gives p>=n-1 and m<2. These contradict the degree bound bQ<=m.

## New lemma 1: Cauchy rank bound

If p|R, then
    m >= bQ + (Q^2+1)/2.                                      (1)
Here Q is odd. This is stronger than the bare degree bound bQ<=m and includes the unramified-in-the-order case Q=1.

Proof. If x is a primitive n-th root with H_m(x)=0, its degree over F_p is bQ. Put y=x^Q; its order is q^min(a,t), its degree over F_p is b, and [F_p(x):F_p(y)]=Q. The equality F_p(y)=F_(p^b) follows from the multiplicative order formula, not from a guess about the field of definition. Thus x has minimal polynomial X^Q-y over F_p(y), and x,x^2,...,x^Q are a basis over F_p(y) (multiplication of the ordinary power basis by x is invertible).

Write m=QK+s with 0<=s<Q. Since m>=bQ and b>=1, K>=1. Group the harmonic coefficients by j mod Q, using r=1,...,Q instead of 0,...,Q-1:
    H_m(x)=sum_{r=1}^Q x^r P_r(y),
    P_r(Y)=sum_{j=0}^{K-1+1_{r<=s}} Y^j/(r+jQ).
In this display the correct upper limit is K-1 for r>s and K for r<=s, so there are K or K+1 terms, respectively. All denominators are positive integers <=m<p. The basis forces P_r(y)=0 for every r.

The Q-s short rows (r>s) have coefficient matrix (1/(r+jQ)) with K columns. Every square submatrix is nonsingular by the Cauchy determinant: its numerator is a product of nonzero differences between distinct r and distinct jQ, and the denominator is a product of nonzero sums. Indeed Q<=m<p, jQ<=m<p, and r+jQ<=m. Therefore its row rank is min(Q-s,K). Its rows lie in the vector space of degree<K polynomials divisible by the degree-b minimal polynomial of y, of dimension max(K-b,0). Since at least one short row is nonzero, K>b; comparison gives Q-s<=K-b.

The s long rows, when s>0, similarly have rank min(s,K+1) and lie in the dimension K+1-b subspace of polynomials of degree<=K. Hence s<=K+1-b (also true for s=0).
Consequently Q<=2K+1-2b, so K>=b+(Q-1)/2 and
    m=QK+s >= (Q-1)K+Q+b
      >= Qb+(Q^2+1)/2.
This proves (1). For Q=1 the same calculation is valid, though it only says m>=b+1.

Corollary for n=q^(2k): m<q^k (if p<=q^k then m<p; otherwise m<=n/p). Therefore Q^2<2q^k. If t<a and 2(2k-t)>=k+1, then Q^2>=q^(k+1)>2q^k, contradiction. If t>=a there is nothing to prove. Thus
    t >= ceil(3k/2).
Combining with #53 and the same proof gives the necessary congruence
    p^(q-1) = 1 mod q^max(k+1,ceil(3k/2)).
This improves the prior k+1 condition for every k>=3. It is not a sufficient criterion for p|R and says nothing about prime factors p>n.

The improvement is nonvacuous: the following pairs satisfy the old bQ<=m and t>=k+1 (k=3) but violate (1):
| q | n=q^6 | p | b | t | Q | m | bQ | new lower bound |
|---|---|---|---|---|---|---|---|---|
|29|594823321|78017|7|4|841|7624|5887|359528|
|73|151334226289|5934307|3|4|5329|25501|15987|14215108|
Primality, exact multiplicative orders, valuations and band parameters independently checked with SymPy. No huge degree resultant needed.

## New lemma 2: norm-one exclusion at the degree boundary

For odd n>1 and a prime p with gcd(n,p-1)=1, p∤n, 1<=m<p, every irreducible factor of Phi_n over F_p has product of roots 1: the product is an n-th root of unity lying in F_p, hence 1. If m>=2 and the gcd of Phi_n and H_m/X has degree m-1, the monic H_m/X (scaled by m) is a product of such factors, since Phi_n is separable. Its product of roots is (-1)^(m-1)m; this is 1 in F_p only if m=1 for odd m or m=p-1 for even m. The former is excluded by m>=2; the latter is impossible because H_(p-1)(1)=0 for odd p (pair j with p-j), whereas 1 is not a primitive n-th root. Thus the gcd has degree at most m-2. For m=1 there are no nonzero roots, a separate trivial case. Applied to prime powers with b>=3, this strengthens f<=m to f<=m-2. For m=p-1 there is also a reciprocal symmetry H_m(X)=-X^p H_m(1/X); when f=ord_n(p) is odd the primitive factors pair with distinct reciprocal factors and the gcd degree is a multiple of 2f, giving 2f<=p-3 for a nonempty gcd. This additional assertion follows because inversion cannot belong to a Frobenius orbit of odd size for n odd>1.

## Exact prime-square scan

Extend #53's finite scan from q<1000 to 1000<=q<10000. For a=2, #53's necessary t>=2 implies p is the unique Teichmuller lift r^q mod q^2 of its nonzero residue r mod q, with p<q^2. Enumerate every r=1,...,q-1; sieve primality, compute the exact order b=ord_q(r) by factoring q-1, and keep b>=3, b<=m. Here Q=1. Lemma 2 excludes b>m-2; for all remaining pairs compute
    deg gcd(H_m/X, X^(q^2)-1) - deg gcd(H_m/X, X^q-1).
The difference is exactly the primitive root count since p!=q and X^(q^2)-1 is separable. Work modulo the monic H_m/X; use binary powering, polynomial multiplication by GMP Kronecker packing in 128-bit coefficient slots, and monic remainder via reversed-series inverse (Newton iteration). The Euclidean gcd is separate. For these bounds, every unreduced convolution coefficient is < 10000*(10^8)^2 < 2^128; there is no cross-slot carry. All coefficients and modular multiplications fit in uint64_t before reduction except the convolution, which is explicitly unpacked into uint128_t. The remainder routine asserts all eliminated coefficients are zero.

Commands (GCC 14.2.0, GMP 6.3.0, Python 3.13.5, SymPy 1.14.0):
    g++ -O3 -std=c++17 Yamamura/Research/cauchy_teich_enumerate.cpp -o /tmp/teich
    g++ -O3 -std=c++17 Yamamura/Research/cauchy_teich_check.cpp -lgmpxx -lgmp -o /tmp/check_teich
    /usr/bin/time -f '%e s %M KB' /tmp/teich 10000 1000 >/tmp/teich.out
    /usr/bin/time -f '%e s %M KB' /tmp/check_teich </tmp/teich.out
    python3 Yamamura/Research/cauchy_teich_controls.py /tmp/teich.out

Executed equivalent sources (the committed C++ adds only input-bound assertions). Enumeration 348051 prime Teichmuller pairs, 562 degree-eligible; 0.80 s, 13696 KB RSS. Checker 518 exact gcd comparisons, 44 exclusions by Lemma 2, zero primitive hits; 24.97 s, 5172 KB RSS. Independent SymPy gcd via galoistools for all 210 rows with m<=100 (including any degree-excluded rows) gave zero hits, and the two large exponent examples were verified. In combination with #53's reported q<1000 scan (not independently rerun in its entirety here), this supports coprimality of R_(q^2)(q^2) with (q^2)! for odd primes q<10000; the new range is independently tested except 44 exclusions via the proved candidate lemma. The case p=q is excluded as A mod q is a nonzero monomial and Phi_n mod q a power of X-1. This is a finite computational result contingent on the mathematical reduction, not a uniform theorem or proof of nonsquareness.

## Formalization and remaining obstacle

The first unresolved Lean goal is the finite-field Frobenius order/extension degree identification; then the power basis and the full-rank Cauchy matrix lemma, rank bound by the kernel of polynomial evaluation, and the degree-bound implication. The elementary integer inequality endpoint is kernel-checked in `Yamamura.Research.CauchyBandBound`. Lean/lake/elan absent, git ls-remote failed DNS; cache, unit tests and verify.py NOT RUN. Next:
    lake exe cache get
    lake env lean Yamamura/Research/CauchyBandBound.lean
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

This excludes additional small-prime support, but the global obstacle is to show the full discriminant has a nonsquare local class. A large prime divisor of R does not guarantee odd valuation, and even odd primitive valuation may be canceled by imprimitive contributions (#62). Next mathematical target: use the Cauchy constraints across the two row-length groups to sharpen (1), or exploit actual prime valuations/units above n; do not infer the target from absence of small primes. No formal or linked graph claims.
