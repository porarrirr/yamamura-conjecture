# Euler–Hermite cyclotomic degree obstruction (candidate)

Refs #1, #69, #53. Target node, exploration, mathematical research. Fixed target, proof graph and active route unchanged. This extends #69 to arbitrary composite degrees, and improves its small-prime support constraint.

## 1. Large primes: an exact multiplicity certificate

Let p>n be prime, d|n, L|d, 1<=L<d. Let z be primitive of order d in an algebraic closure of F_p, y=z^L, M=n/L, f=ord_(d/L)(p). Assume ord_d(p)=L f; equivalently the relative field degree is L, so 1,z,...,z^(L-1) are a basis over F_p(y). All denominators below are invertible. Write F_n(z)=1+sum_(k=1)^n z^k/k. Put
- C_r(Y)=sum_(h=0)^(M-1) Y^h/(Lh+r) for 1<=r<L;
- C_L(Y)=Y^(-1)+sum_(h=0)^(M-1) Y^h/(Lh+L).

Then F_n(z)=sum_(r=1)^L z^r C_r(y); it is zero iff all C_r(y)=0 (the last basis coefficient is y C_L(y)). Define D=Y d/dY, S=1+Y+...+Y^(M-1), x_r=-r/L. Each (L D+r)C_r=S, including the Laurent term. Write a_r(j)=D^j C_r(y), s_j=D^j S(y)/L. Thus a_r(j+1)=x_r a_r(j)+s_j. Since y!=1 and y^M=1, s_0=0 and s_1=M/(L(y-1))!=0.

Weights w_r=(-1)^(r-1) binom(L-1,r-1) have sum w_r x_r^j=0 for 0<=j<L-1 and sum w_r x_r^(L-1)!=0 by finite differences, p>n. Put B=sum w_r C_r. Unrolling the recurrence yields D^k B(y)=sum w_r x_r^k a_r(0) for k<=L-1: every source term has moment degree <=k-1. The weighted Vandermonde matrix is invertible. Therefore D^k B(y)=0 for k=0,...,L-1 iff every C_r(y)=0. At such a zero, a_r(0)=a_r(1)=0, and for j>=2,
a_r(j)=sum_(i=1)^(j-1) x_r^(j-1-i) s_i.
Consequently D^j B(y)=0 up to j=L, and D^(L+1) B(y)=s_1 sum w_r x_r^(L-1)!=0. Euler derivatives and ordinary derivatives are triangularly equivalent at y!=0, with diagonal y^j; factorials through L+1 are nonzero since L<d<=n<p. Thus F_n(z)=0 iff the degree-M polynomial
P(Y)=(-1)^(L-1)+sum_(h=0)^(M-1) ((L-1)! / prod_(r=1)^L(Lh+r)) Y^(h+1)
has root y of multiplicity at least L+1, in which case the multiplicity is EXACTLY L+1. The coefficient formula follows from partial fractions or the finite-difference identity sum w_r/(u+r)=(L-1)!/prod(u+r). Constant and leading coefficient are nonzero. This equivalence (between common block zeros and multiplicity) does not require the extension hypothesis; that hypothesis is needed to identify a zero of F_n with a common block zero.

All f distinct conjugates of y have this multiplicity, so **(L+1) f <= M=n/L**. This strengthens #69's L^2<n (for L>1), and incorporates the ordinary stationary degree bound 2 ord_d(p)<=n when L=1. Equivalently (L+1) ord_d(p)<=n. It is useful also for odd residue degree: n=d=1089, p=1093, L=11, f=15; n=d=2025, p=2131, L=15, f=9. In both cases L^2<n and 2 ord_d(p)<=n, yet the new inequality fails. Thus these primes cannot divide the respective primitive norms. Direct finite-field gcd checks confirm both exclusions; no claim that these primes are the only possible divisors.

## 2. Small primes: split unequal blocks

Let 1<=m<p, gcd(d,p)=1, L|d, L<d, ord_d(p)=L f with f=ord_(d/L)(p), and H_m(X)=sum_(k=1)^m X^k/k. Write m=L M+R, 0<=R<L. If H_m(z)=0 for primitive d-th root z, then all
C_r(Y)=sum_(h=0)^(N_r-1) Y^h/(Lh+r), N_r=M+1 for r<=R and M otherwise, vanish at y=z^L, by the basis argument. If L>m then C_1 is a nonzero constant, impossible. Hence M>=1.

For either nonempty consecutive group of K residues r with common N_r=N, take weights w_r=(-1)^(r-r0) binom(K-1,r-r0). The differential identity is (L D+r) C_r=S_N(Y). The same recurrence and Vandermonde argument shows that the group vanishes at y iff the polynomial sum w_r C_r has root multiplicity >=K. No condition y^N=1 is required for this lower bound. The sum is nonzero by its coefficients (K-1)!/prod_(r in group)(Lh+r), with all denominators <p and K<=m<p. Its degree is N-1, so K f<=N-1. In particular
**(L-R) f <= M-1**, and if R>0, **R f <= M**.
Summing gives **L^2 f < 2m**, including R=0. This is more restrictive than the original degree-only bound L f<=m for many residue orders.

Apply to n=q^a, q odd prime, p<=n, p!=q. With e=max{j:p^j<=n}, m=floor(n/p^e), the normalized polynomial (lcm(1,...,n))F_n reduces to a nonzero scalar times H_m(X)^(p^e), by the leading-digit coefficient calculation. If p divides its primitive norm, there is a primitive q^a root z at which H_m vanishes. Let b=ord_q(p), t=v_q(p^b-1); LTE gives ord_(q^a)(p)=b*q^max(0,a-t). If t<a choose L=q^(a-t), d=q^a, y of order q^t, f=b. The two grouped inequalities apply; in particular b*q^(2(a-t))<2m. Since m<=sqrt(n) (if p<=sqrt(n), m<p; otherwise m<=n/p), for even a we obtain
**t>=ceil(3a/4)**,
because 2(a-t) and a/2 are integers and q>=3. If t>=a the conclusion is automatic. Hence for even a every p<=n dividing the primitive norm satisfies p!=q and p^(q-1)=1 mod q^ceil(3a/4). The p=q reduction is a nonzero monomial, so cannot vanish at a root of unity. The large-prime threshold in #69 is unchanged for prime powers; the strengthened small-prime bound is a separate conclusion. For example q=31,a=4,p=6287,b=3,t=3,L=31,m=146,M=4,R=22, or q=43,a=4,p=3623,b=7,t=3,L=43,m=943,M=21,R=40: the original residue degree fits m but the grouped inequalities exclude both. These two examples are arithmetic checks, not full-degree polynomial calculations.

## 3. Verification and handoff

Exact independent replay: python3 Yamamura/Research/check_hermite_degree.py (Python 3.13.5, SymPy 1.14.0, 16.46 s, peak RSS 188328 KB). 765 block/multiplicity comparisons (n=3..40, first three primes >n, all eligible divisors), 410 direct cyclotomic checks, 12 hits, no L>1 hit in this base grid; two additional strict exclusions checked directly; nontrivial positive common-block control n=6,p=31,L=2 with constant 19/12 instead of 1 (not a target or extension-degree counterexample). 2265 small-band direct gcd and grouped multiplicity comparisons, 34 hits. Initial larger grid timed out and is not claimed as tested. Exact arithmetic, no probabilistic inference.

`HermiteDegree.lean` kernel-checks the weighted recurrence cancellation, not the full multiplicity theorem. Lean/lake/elan not available; cache, standard unit suite, verification harness NOT RUN. `weighted_iterate` is now formalized. First remaining formal goal: prove the finite-difference moment and invertible Vandermonde identities, Euler/ordinary derivative multiplicity and finite-field extension bridge. Next: python3 Yamamura/Research/check_hermite_degree.py; lake exe cache get; lake env lean Yamamura/Research/HermiteDegree.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py.

Remaining mathematical obstacle: the support restriction excludes possible norm primes but does not force any odd valuation or prevent cancellation between cyclotomic levels. Split primes (L=1) and many low-relative-degree primes survive; no universal square-degree witness, no proof/refutation of target. Next pursue exact multiplicity/resultant elimination with the single P and its derivatives, then investigate surviving split-prime parity independently. No formal/linked graph claims.
