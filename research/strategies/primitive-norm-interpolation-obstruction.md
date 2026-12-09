# Primitive norm interpolation obstruction (candidate)

Refs #1, #53, #62; graph node target, exploration. Primary role: mathematical research; polynomial root cardinality is Lean verified, while interpolation construction and tower/norm arguments are not. Fixed Target and active route unchanged. This strengthens #53 for primes ABOVE the degree, not the split-prime collision investigation #62.

## 1. Interpolation lemma

Let n>=1, p>n prime, d|n, z a primitive d-th root in an algebraic closure of F_p. Suppose L>1 divides d, y=z^L != 1, and [F_p(z):F_p(y)]=L. Write M=n/L. Then F_n(z)=0 implies L^2<n.

Proof. In the basis 1,z,...,z^(L-1) over F_p(y), the coefficient of z^r for 1<=r<L is B(r)=sum_(h=0)^(M-1) y^h/(r+Lh), because F_n has coefficients 1/k. All these denominators are nonzero (1<=r+Lh<=n<p). Therefore B(r)=0 for each r=1,...,L-1. Clear the denominators of the rational function B(T) over F_p(y) to obtain
N(T)=sum_h y^h prod_(i!=h)(T+Li).
Because y^M=1 and y!=1, sum_h y^h=0, so deg N<=M-2. N is nonzero: N(0)=prod_(i=1)^(M-1) Li !=0, since each Li<n<p. Thus L-1<=M-2 by the polynomial root bound, i.e. L<M. QED.

## 2. Uniform primitive prime support, including p>n

Let q be odd prime, n=q^a, a>=1, L_n=lcm(1,...,n), A=L_n F_n, R_j=Res(Phi_(q^j),A) for 1<=j<=a. Let p!=q and b=ord_q(p), t=v_q(p^b-1). LTE gives ord_(q^j)(p)=b*q^max(0,j-t). For j>t choose L=q^(j-t), y=z^L of order q^t. Its field degree is b and that of z is bL; the extension hypothesis in Lemma 1 follows. If p>n divides R_j, then p divides no denominator or L_n, and some primitive root z has F_n(z)=0, so 2(j-t)<a. In particular EVERY prime p>n dividing the primitive norm R_a satisfies t>=floor(a/2)+1. This applies to even as well as odd residue degrees.

For p<=n, p!=q, use the leading-digit reduction A mod p = (L_n/p^e) H_m(X)^(p^e), with p^e<=n<p^(e+1), m=floor(n/p^e), H_m=sum_(k=1)^m X^k/k. A primitive common root has degree b*q^max(0,a-t)<=m<sqrt(n) (m<p and m<=n/p, and p cannot equal sqrt(n) here), hence the same threshold. For p=q, the reduction of A is a unit times X^n, so q never divides R_a. Combining these cases:
  p | R_a  ==>  p!=q and p^(q-1) == 1 (mod q^(floor(a/2)+1)).
The equality v_q(p^(q-1)-1)=t uses q not dividing (q-1)/b. This strengthens the small-prime support theorem of #53. If v_p(R_a) is odd, the common residue degree b*q^max(0,a-t) must be odd, by the unramified factor norm formula. In particular for q=3 (or any Fermat prime q), b=1 and p==1 mod q^(floor(a/2)+1). For n=q^2 all primes dividing R_2 have t>=2. For q=3, #53's argument excluding p<=n also follows from b=1 or 2 and m<=n/p (p>=q^t-1 for b=1,2); thus for n=9 every prime divisor of R_2 is >9 and splits completely in Q(zeta_9) or has residue degree 2 (odd valuations only in the first case).

## 3. Exact nonsplit-prime finite elimination

For j>t, in the preceding basis define integer polynomials C_0(Y)=L_n + sum_(h=1)^M (L_n/(Lh))*Y^h and C_r(Y)=sum_(h=0)^(M-1) (L_n/(r+Lh))*Y^h for 1<=r<L. A vanishing F_n(z) implies all C_r(y)=0 modulo p. Hence p divides both integer resultants Res(Phi_(q^t),C_0) and Res(Phi_(q^t),C_1). If their gcd has no prime factors >n, the whole nonsplit t-case is ruled out, without enumerating unbounded p. The script computes these exact integer resultants (reducing modulo Phi first) and repeatedly removes factors shared with L_n.

For (q,a,t) = (3,3,2), (3,4,3), (3,5,3), (3,5,4), (3,6,4), (5,3,2), (7,3,2), every stripped gcd is 1. Together with interpolation this proves no p>n dividing the primitive norm at n=3^a for 1<=a<=5 can have t<a; also for n=5^3 and 7^3. This does NOT assert b=1 for every prime; for q=3 an odd valuation forces b=1, giving p==1 mod 3^a in these cases. The n=729,t=5 case was not completed: pure Python SymPy integer resultant computation exceeded the initial 20s run's limit.

## 4. Factorwise dyadic classes (n odd, n>=9, q^j|n)

Set Q=2^floor(log2 n), T=Q/4, U=Q F_n over Z_(2), and W_j=Res(Phi_(q^j),U). Since the roots have product 1, multiply U(z) by z^(-Q) without changing its norm. Mod 8,
z^(-Q) U(z)=1+2 B+4 C,
B=z^(-2T) plus 3*z^(2T) if n>=6T;
C=sum z^((k-4)T), over k in {1,3,5,7} with kT<=n.
The constant Q is divisible by 8. Lower 2-adic coefficient layers vanish mod 8. Let tr denote the trace of multiplication in Z_(2)[X]/Phi_(q^j). The determinant expansion mod 8 is 1+2 tr B+4 tr C+4 e_2(B), where 2e_2(B)=(tr B)^2-tr(B^2) over the integers. The trace of z^h is the Ramanujan sum: phi(q^j) if q^j|h, -q^(j-1) if q^(j-1)|h but q^j does not, else 0. This follows by subtracting the sum over all q^(j-1)-th roots from all q^j-th roots.

For j>=2, tr B=0 and e_2(B) is even: if both terms of B are present, tr(B^2)=6 phi(q^j), otherwise zero. tr C=0 except q=3,j=2, for which each exponent +-3T contributes -3. For j=1,q>=5, tr B=-1 or -4; e_2(B) is odd in both cases (1 or 16-3q), tr C=-#C. For j=1,q=3 the same B terms and e_2 formula apply, but each +-3T increases tr C by 3. Thus the residues in four successive quarter bands [4T,5T),[5T,6T),[6T,7T),[7T,8T) are:
* q>=5,j=1: 3,7,1,5.
* q=3,j=1: 7,3,5,5.
* q=3,j=2: 5,5,5,1.
* all other j>=2: 1,1,1,1.

The odd unit L_n/Q is raised to the even degree phi(q^j), hence the same mod-8 residues hold for integer R_j when n=q^a. This locates the dyadic square classes of the individual factors, not only their product. In the difficult third band for n=3^(2k), R_1 and R_2 are both 5 mod 8, all R_j for j>=3 are 1 mod 8. If their positive product is a rational square, a prime with odd valuation in R_1 must also have odd valuation in some other R_j (because R_1=5 mod8 is not an integer square). More precisely at least one such prime has residue !=1 mod8. The interpolation theorem bounds which nonsplit levels can participate if that prime is >n. This does not itself establish any contradiction. #62 shows general primitive/imprimitive cancellation can occur for composite square degrees.

## Verification and handoff

Exact replay: python3 Yamamura/Research/check_primitive_interpolation.py (Python 3.13.5, SymPy 1.14.0). Passed 172 individual dyadic resultant comparisons (all odd n=9..201 and prime-power divisors), 7 exact stripped integer-resultant gcd certificates, 451 finite-field gcd comparisons (4 hits) for prime powers n=9,27,81,25,125,49,121 and n<p<=3n, and 2 split-prime controls from #53. No unbounded empirical inference.

Lean 4.36.0/lake/elan unavailable; git ls-remote DNS failed. Lean, cache, standard harness and verify.py NOT RUN. The finite root cardinality bound is kernel-checked in `Yamamura.Research.PrimitiveInterpolationRootBound`. First remaining formal goal: over a field of characteristic p>LM, construct N(T) above, prove degree <= M-2 from sum_h y^h=0, N(0)!=0, and instantiate that bound. Then formalize finite-field tower degrees and the normalization congruence. Next commands: lake exe cache get; python3 -m unittest discover -s tests; python3 scripts/verify.py.

Core obstacle: even strong congruence support restrictions do not prove an odd valuation or eliminate split-prime cancellation. Next investigate the common-factor gcd of block resultants symbolically for arbitrary q,a,t and, separately, split-prime cross-level parity. No route selection, no formal or linked graph claim, no final theorem.
