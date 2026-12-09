# Differential multiplicity bound on full fibers (candidate)

Refs #1 (target, exploration), #69 (interpolation), #53 (prime support), #62 (parity collisions). Primary role: mathematical research; shifted Euler coefficient action is Lean verified, while transform basis/multiplicity arguments are not. No selected route or graph edits. This is a stronger obstruction on residue degrees for arbitrary composite n, not a proof of nonsquareness.

## Theorem candidate

Let p>n be prime, n=LM with L,M positive integers, and let y be a nonidentity Mth root of unity in an algebraic closure of F_p. Call y a full-fiber zero if F_n(z)=0 for every z with z^L=y. There are at most floor(M/(L+1)) full-fiber zeros (counted without multiplicities). More precisely, they are exactly the roots among nonidentity Mth roots of unity of multiplicity L+1 in the degree-M polynomial

 C(Y)=c_L + sum_{h=0}^{M-1} Y^(h+1)/prod_{r=1}^L(Lh+r),

 where c_L=1/prod_{s=1}^{L-1}(s-L), with empty product 1.

Consequently, if d|n, L|d, z is primitive of order d, y=z^L!=1, and [F_p(z):F_p(y)]=L, then F_n(z)=0 implies

 b(L+1) <= M, or equivalently b L(L+1) <= n,

where b=[F_p(y):F_p]=ord_{d/L}(p). The usual root multiplicity gives 2 ord_d(p)<=n; #69 gives L^2<n for L>1. Our bound strictly improves on the latter whenever b>1 in the relevant regime and includes the usual degree bound for L=1.

## Proof

All denominators are nonzero since p>n. Work in Laurent polynomials over F_p. Put E=L Y d/dY, B=C/Y, P(T)=prod_{s=1}^L(T+s), P_r(T)=P(T)/(T+r).

Define
 B_r(Y)=sum_{h=0}^{M-1}Y^h/(Lh+r) (r<L),
 B_L(Y)=Y^(-1)+sum_{h=0}^{M-1}Y^h/(Lh+L).

Grouping exponents of F_n by residue modulo L gives F_n(z)=sum_{r=1}^L z^r B_r(z^L), including the constant term via the Laurent term of B_L. Since p>L and z!=0, the L distinct roots above y are z times the Lth roots of unity. Evaluating the degree-(L-1) polynomial in those roots obtained after dividing by z shows that vanishing on the entire fiber is equivalent to B_r(y)=0 for all r (ordinary Vandermonde/root bound).

By coefficient inspection, using E(Y^h)=LhY^h, we have P_r(E)B=B_r and P(E)B=G_M=1+Y+...+Y^(M-1). In particular the Laurent constant coefficient at exponent -1 is correct: P_L(-L)c_L=1 and P_r(-L)=0 for r<L. The P_r form a basis of polynomials of degree <L: evaluation at -s is zero for r!=s and nonzero for r=s. Thus B_r(y)=0 for all r iff E^j B(y)=0 for j=0,...,L-1. Since G_M(y)=0, the monic relation P(E)B=G_M also forces E^L B(y)=0. Applying E once more to that relation gives E^(L+1)B(y)=E G_M(y)!=0, since y is a simple nonzero root of G_M (p>M, y!=1).

The Euler and ordinary derivatives at y are related by a triangular matrix with leading coefficients (Ly)^j. As p>n>=L+1 when M>1, factorials through L+1 are invertible. Thus C=YB has multiplicity exactly L+1 at y. Conversely multiplicity >=L+1 implies B_r(y)=0 by the same identities. Since C has degree M with nonzero leading coefficient, the asserted count follows. M=1 has no nonidentity roots and is vacuous.

For the residue-degree consequence, if [F_p(z):F_p(y)]=L, the monic minimal polynomial of z over F_p(y) equals X^L-y because it divides that degree-L polynomial. Hence F_n(z)=0 forces every root of X^L-y to be a zero. The b conjugates of y are also full-fiber zeros since the coefficients are rational modulo p; the count yields b(L+1)<=M.

## Strict example / scope

n=d=1089=33^2, p=1097, L=11, b=ord_99(1097)=10, ord_1089(1097)=110. Among 1<L<d dividing d only L=11 has the exact extension-degree property. #69 does not exclude p (121<1089), and the ordinary double-root bound 220<=1089 also does not exclude p. Our bound excludes p from Res(Phi_1089,F_1089) since 1320>1089. Independent direct modular gcd confirms no primitive common root. In integer normalization the lcm of 1..n is a p-unit.

For prime powers d=n=q^a and L=q^(a-t)>1 as in #69, the bound becomes b q^(a-t)(q^(a-t)+1)<=q^a; the q-adic threshold already proved in #69 is not improved in general because b<=q-1. The new restriction is genuinely useful for composite d with larger unramified residue degree. It says nothing by itself about split primes (L=1,b=1) or the parity of the total norm. It does not rule out the split-prime cancellation in #62.

## Verification and handoff

Python 3.13.5, SymPy 1.14.0:
  python3 Yamamura/Research/check_differential_fiber.py

Executed 1148 exact modular coefficient/operator/gcd comparisons for n=3..80, first up to four primes in (n,n+40), all proper divisors L of n. 18 nonempty full-fiber cases (not asserted to have L>1). For each checked case the gcd using block polynomials equaled the derivative gcd, all roots had exact multiplicity L+1, and the substituted full-fiber gcd divided F_n. Also checked the strict n=1089 example by direct cyclotomic gcd. Wall 11.46 s, peak 150260 KiB. No unbounded inference from experiments.

Lean/lake unavailable in execution environment; Lean, cache, standard unit test harness and verify.py NOT RUN. The coefficient action of the shifted Euler operator is kernel-checked in `Yamamura.Research.ShiftedEulerOperator`. First remaining formal obligation: the coefficient identities P_r(E)B=B_r and P(E)B=G_M over a field of characteristic p>LM, preferably use C=YB in ordinary polynomials and shifted Euler operator E=L(Y*d/dY-1). Then basis via evaluation at -s and multiplicity bound. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py. No formal/linked graph assertions. Next mathematical obligation: use the polynomial C and support restrictions to constrain odd-valuation primes of the full discriminant, including split primes; the final conjecture remains open.
