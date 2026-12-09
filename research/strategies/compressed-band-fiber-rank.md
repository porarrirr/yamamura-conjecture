# Compressed-band full-fiber multiplicity and primitive prime support (candidate)

Refs #1 (target, exploration), #2, #53, #69, #75, #76. Primary role: mathematical research; shifted Euler coefficient action is Lean verified, while compressed fiber/multiplicity/rank arguments are not. No target, route, or graph changes. This extends the full-fiber obstruction to primes at most the degree, where the leading band rather than F_n is the relevant polynomial.

## 1. Uniform fiber lemma

Let p be prime, 1<=L<=m<p, m=LM+s with 0<=s<L, and H_m(X)=sum_(k=1)^m X^k/k in F_p[X]. In an algebraic closure, call a nonzero y a full-fiber zero if H_m(z)=0 for every z^L=y. Write D for the number of distinct full-fiber zeros (over the algebraic closure, equivalently the degree of their squarefree polynomial). Then
  D(L-s)<=M-1,
  Ds<=M if s>0,
  D<=M+1-min(L,M) if s>0.
For s=0, the first inequality alone gives DL<=M-1. If L>m there cannot be a full fiber by the ordinary polynomial root bound.

Proof: decompose
  H_m(X)=sum_(r=1)^L X^r B_r(X^L),
  B_r(Y)=sum_(0<=h<K_r) Y^h/(Lh+r),
with K_r=M+1 for r<=s and K_r=M otherwise. Since p>L, the fiber has L distinct nonzero elements. Dividing by z gives a polynomial of degree L-1; the root bound gives equivalence to B_r(y)=0 for every r. All B_r have nonzero constant term 1/r, so 0 is not a common root.

For either nonempty index set J={1,...,s} or J={s+1,...,L}, its K=K_r is constant. Define
  C_J(Y)=sum_(h=0)^(K-1) Y^h / prod_(r in J)(Lh+r).
Every denominator is nonzero since 1<=Lh+r<=m<p. Put E=L Y d/dY and P_r(T)=prod_(t in J, t!=r)(T+t). Coefficientwise P_r(E)C_J=B_r for r in J. The P_r form a basis for polynomials of degree <|J| by evaluation at the distinct points -r. Thus all B_r(y)=0 for r in J iff E^i C_J(y)=0 for 0<=i<|J|. At y!=0 the Euler powers are triangular combinations of ordinary derivatives with invertible diagonal (Ly)^i. Since |J|<=m<p, this is equivalent to multiplicity at least |J| in C_J (all relevant factorials invertible). As C_J has degree K-1, D |J|<=K-1. This yields the first two bounds, including the case s=0. Unlike #76, y need not be a root of unity, m need not be a multiple of L, and there is no constant term in H_m.

For the third inequality, all B_r lie in the vector space of polynomials of degree <=M divisible by the common squarefree polynomial of degree D, of dimension M+1-D. The first M columns of the L by (M+1) coefficient matrix are the Cauchy matrix 1/(r+Lh), 1<=r<=L, 0<=h<M. Every square minor is nonzero by the Cauchy determinant identity: the row and column parameters are distinct modulo p and no denominator vanishes. In particular the rank is >=min(L,M), so D<=M+1-min(L,M). The two separate group bounds can be strictly stronger than linear rank bounds.

## 2. Prime-local reduction and stronger congruence restriction

Let n=q^a with q an odd prime and a>=1, p<=n prime distinct from q, p^e<=n<p^(e+1), m=floor(n/p^e), b=ord_q(p), t=v_q(p^b-1). Assume t<a. Put L=q^(a-t). Let A=lcm(1,...,n)F_n and R_a=Res(Phi_(q^a),A). If p divides R_a, then the leading-band reduction from #2/#69 shows H_m(z)=0 for some primitive q^a-th root z. Indeed A mod p is a nonzero scalar times H_m(X)^(p^e). By LTE the residue degree of z is bL; y=z^L has degree b. The minimal polynomial of z over F_p(y) is X^L-y, because the relative degree is L. Hence the entire fiber vanishes and all b conjugates of y are distinct full-fiber zeros. In particular L<=m. With m=LM+s, necessarily
  b(L-s)<=M-1, and bs<=M if s>0;
  b<=M+1-min(L,M) if s>0.
These strengthen the earlier bL<=m constraint. They also yield bL<=2M-1 (for s=0, bL<=M-1 is stronger).

There are no nonsplit candidates with b=1 or b=2: for b=1, p>=q^t+1, so m<L; for b=2, p>=q^t-1 (q odd and p is -1 mod q^t), so m<2L, contrary to bL<=m.

**New uniform congruence threshold:** for b>=3 and t<a, a necessary condition for p|R_a is
  (2*phi(b)-1)t > phi(b)*a.
Proof: from bL<=2M-1 and m>=LM we get m>bL^2/2, thus p<=n/m<2q^(2t-a)/b. Let Q=q^(2t-a). This implies Q>b (p>=2), so 2t>a and p+1<Q (since b>=3 and Q>b). All q-adic divisibility of p^b-1 is in Phi_b(p), since ord_q(p)=b and q divides none of the proper cyclotomic factors. Therefore
  q^t <= |Phi_b(p)| <= (p+1)^phi(b) < Q^phi(b).
Compare powers of q to obtain the strict threshold. This improves t>a/2 from #69 for every fixed b>=3, e.g. b=3 requires t>2a/3. The argument does not use a prime distribution conjecture. It applies to all valuations, not just odd ones; odd valuations additionally require odd residue degree. The case t>=a is not covered, and p>n needs #76 or other methods.

## 3. Strict examples

(n,p,b,t,L,m,M,s):
- (923521,6287,3,3,31,146,4,22): earlier degree bL=93<=146 and threshold t>=floor(a/2)+1 pass, but new fiber conditions fail. Independent direct primitive gcd in H_m confirms no primitive zero.
- (24137569,15541,16,5,17,1553,91,6): the old degree and both separate Cauchy rank bounds and the combined rank bound pass, but bs=96>91. (Even residue degree, so not an odd-valuation example.)
- (28629151,6287,3,3,961,4553,4,709): old degree and threshold pass; new uniform bound requires 3t>2a, false (9<=10). This is an odd-degree residue case.

All three exact block gcds are constant, calculated in F_p[Y]. The first is also checked by direct compressed H_m gcd with X^n-1 and X^(n/q)-1, using modular powers and removing the nonprimitive factor. No assertion that a local nonsquare witness exists follows from these exclusions.

## Verification and handoff

Replay: python3 Yamamura/Research/check_compressed_fiber_rank.py
Python 3 / SymPy 1.14.0. 1450 exact block/operator/ordinary derivative comparisons for p=3,5,7,11,13,17,19,23,29,31, 2<=m<p, 2<=L<=m; 7 nonempty full-fiber cases. All pass, including the 3 strict examples. Time 3.99 s, peak 128656 KiB. The exact tests are finite checks of auxiliary claims, not an unbounded proof by computation.

Lean/lake/elan unavailable; cache, standard repository unit tests and verifier NOT RUN. Candidate prose only. First formal goal: coefficient identity P_r(E)C_J=B_r for the two equal-length groups, then a triangular Euler-to-ordinary derivative lemma and root multiplicity bound. Handoff commands:
  lake exe cache get
  python3 Yamamura/Research/check_compressed_fiber_rank.py
  python3 -m unittest discover -s tests
  python3 scripts/verify.py

Remaining obstacle: guarantee an odd valuation or nonresidue unit of the *entire* discriminant, including split-prime cross-level cancellation. The threshold eliminates additional prime support but does not prove the target. No formal/linked graph declarations, no selected route change.
