# Reciprocal full-fiber multiplicity (candidate)

Refs #1 (target, exploration), #76 (forward fiber), #69 (interpolation), #62 (parity cancellation). Primary role: mathematical research. No selected route or graph change.

## Claim

Let n=LM, L,M>=2, p>n prime. Work over the algebraic closure of F_p. Let y be a nonidentity M-th root of unity. Suppose every z with z^L=y satisfies both F_n(z)=0 and F_n(z^{-1})=0, with F_n(X)=1+sum_{k=1}^n X^k/k. Write D=L-1+min(p-n,L-1). There are at most floor((M-1)/(D+1)) such y. More precisely, even if we discard both residue-zero equations in the forward and reciprocal expansions, the remaining common zeros among nonidentity M-th roots have multiplicity exactly D+1 in the explicit polynomial B below.

Consequently, let d|n, L|d, d/L>1, z primitive of order d, [F_p(z):F_p(z^L)]=L, and suppose p^j=-1 mod d for some j. If F_n(z)=0, then

  b (D+1) <= M-1,  b=ord_{d/L}(p).

When p>=n+L-1 this is b(2L-1)<=M-1, stronger than the forward-fiber bound b(L+1)<=M in #76 for L>=2 (including L=2 via the strict constant). For small p-n we retain the forward bound independently; the combined bound is the minimum of both.

## Proof

At nth roots of unity, reducing exponents modulo n gives forward coefficients 1+1/n at k=0 and 1/k for 1<=k<n. The reciprocal expansion has coefficient 1+1/n at k=0 and 1/(n-k) for 1<=k<n. Group exponents k=Lh+r, 0<=h<M, 0<=r<L. On a full fiber z^L=y the evaluation of each expansion is a polynomial of degree at most L-1 in z, with coefficients depending on y. Since p>n, its L roots in that fiber are distinct. Vanishing of the two expansions on the entire fiber implies that each residue-block polynomial vanishes at y; for 1<=r<L these are

  A_r(Y)=sum_{h=0}^{M-1} Y^h/(Lh+r),
  C_r(Y)=sum_{h=0}^{M-1} Y^h/(n-Lh-r).

Define the set S={-r:1<=r<L} union {n-r:1<=r<L} in F_p. The two sets have L-1 elements each, and overlap in max(0,L-1-(p-n)) elements: equality of -s and n-r modulo p is precisely s-r=p-n. Thus |S|=D. Let P(T)=prod_{a in S}(T-a) and B(Y)=sum_{h=0}^{M-1} Y^h/P(Lh). Every denominator is nonzero, since 1<=Lh+r<=n-1 for each r in range and likewise 1<=n-Lh-r<=n-1. Thus B has degree exactly M-1.

Use the Euler operator E=L Y d/dY. By coefficient inspection P(E)B=G_M=1+Y+...+Y^{M-1}, and (P(T)/(T-a))(E)B equals A_r for a=-r or -C_r for a=n-r. If poles collide the associated equations agree up to sign. The D polynomials P(T)/(T-a) form a basis of degree <D polynomials by evaluation at the distinct poles a. Hence simultaneous vanishing of the nonzero-residue blocks is equivalent to E^i B(y)=0 for 0<=i<D. Since G_M(y)=0 and P is monic, E^D B(y)=0. Applying E to P(E)B=G_M gives E^(D+1)B(y)=EG_M(y) !=0: y is a simple nonzero root of G_M because p>M and y!=1. The Euler powers through D+1 are triangular combinations of ordinary derivatives with diagonal (Ly)^i; D+1<=2L-1<p. Thus the multiplicity of B at y is exactly D+1. The degree bound follows, and holds also for the subset satisfying the two omitted r=0 equations.

For the residue-degree consequence, the minimal polynomial of z over F_p(y) is X^L-y by its assumed degree L. Since the coefficients of F_n are in F_p, every member of the fiber is a zero. Inversion z -> z^{-1} is a Frobenius power by assumption, so F_n(z^{-1})=0; also the reciprocal polynomial X^n F_n(1/X) has coefficients in F_p and vanishes on the entire fiber by the same minimal-polynomial argument. All b distinct Frobenius conjugates of y are therefore reciprocal full-fiber zeros. The count proves the inequality.

## Strict example

n=d=441=21^2, p=467, L=7, M=63, b=ord_63(467)=6 and ord_441(467)=42, with 467^21=-1 mod 441. The only proper divisor L>1 with the required exact relative degree is 7. The previous forward bound 6*(7+1)=48<=63 allows this pair, whereas D=12 and 6*13=78>62. Also L^2=49<441 and the double-root bound 84<=441 are insufficient. An independent exact gcd of Phi_441 and F_441 modulo 467 is 1. As p>n, integer normalization by lcm(1,...,n) is a unit; hence this excludes 467 from the primitive norm. It is not a discriminant nonsquare witness.

## Replay and limits

Run python3 Yamamura/Research/check_reciprocal_full_fiber.py (Python, SymPy 1.14.0). Exact modular polynomial tests: n=4..80, every proper divisor L>1, first four primes in (n,n+40). 836 cases, 315 pole collision cases, four cases with nonconstant relaxed gcd, zero cases with nonconstant full gcd. Each compares the gcd of residue blocks with the gcd of ordinary derivatives through D, verifies exact multiplicity and degree inequality, and checks that the full gcd substituted at X^L divides both original and reciprocal polynomials. Independent direct gcd and order checks for the strict example. Wall 9.84 s, peak 132236 KiB. The finite search does not prove universal absence of reciprocal full fibers.

Lean/lake/elan not present; cache, repository unit tests, verify.py and Lean NOT RUN. First unresolved formal goal: coefficient identity for P(E)B and the deleted-pole operators; then basis evaluation and multiplicity. Next: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. Candidate, not formal or linked. Remaining mathematical obstacle: the argument applies only to inverse-stable orbits, whose even residue degree already contributes even valuation at unramified primes; the crucial odd-valuation split primes and cancellation between cyclotomic layers remain uncontrolled. Do not infer pointwise discriminant nonsquareness from this bound.
