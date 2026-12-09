# Singular local resultants: exact 3-adic square class

Refs #1, complements #2. Mathematical research, candidate; the harmonic antiderivative and geometric-series factorizations are Lean verified, but the valuation theorem is not.
The fixed conjecture and active route are unchanged.

## Main result

For n>=5, n=1 mod 4, put a=v_3(n), d=n/3^a, e=floor(log_3 n),
and m=floor(n/3^e), which is 1 or 2. Write D=disc(F_n).
Then

* m=1: v_3(D)=a-e(n-1), and the unit 3^(-v_3(D))D is d mod 3.
* m=2: the unit is 1 mod 3, and v_3(D) has parity a, except n=21
  where v_3(D)=-34. More precisely the valuation formula below applies.

Thus **every n=1 mod 4 with odd v_3(n) has nonsquare discriminant**,
except that n=21 needs a separate witness (e.g. v_7(D) is odd by the
n=mq formula in the literature, with m=3,q=7). This includes arbitrary
cofactors, not only prime powers or a prime larger than its cofactor.
The published alternating-group containment then yields S_n for this
family; its Lean formalization remains separate.
The criterion gives no 3-adic witness for odd square n, so it does not
solve the principal square-degree obstruction.

## General local lemma

Let p be odd, n=p^a d with p not dividing d, e=floor(log_p n)>=1,
q=p^e, G_k=1+X+...+X^(k-1), A=q F_n in Z_(p)[X], and
H=sum_{i=1}^{floor(n/q)} X^i/i in F_p[X].
Let R=Res(G_n,A), t=v_p(A(1)), and assume gcd(G_d,H)=1.
The rational A(1)>0 so t is finite and nonnegative.
Then

v_p(R) = sum_{j=1}^a phi(p^j) min(t,e+a-2j+p/(p-1)),

and the residue of its normalized unit is Res(G_d,H) in F_p.
The same expressions hold when a=0 (empty sum).

Proof: split G_n=G_{p^a} B with monic B. Reduction modulo p gives
B=G_d^(p^a), A=H^q, by Frobenius and cancellation of (X-1)^(p^a-1).
Consequently Res(B,A) is a unit with residue Res(G_d,H)^(p^a q)
=Res(G_d,H). Also G_{p^a}=product_{j=1}^a Phi_{p^j}.

Fix a primitive p^j-th root z, pi=z-1, with v_p(pi)=1/phi(p^j).
Using F_n'=G_n, Taylor expansion about 1 gives exactly

A(z)-A(1)=p^e sum_{k=1}^n binom(n,k) pi^k/k.

The identity follows by integrating G_n(1+T)=((1+T)^n-1)/T
coefficientwise. The underlying antiderivative identity
`derivative_harmonicPoly` and the division-free shifted geometric identity
`shifted_geomPolyQ_mul_X` are kernel-checked in
`Yamamura.Research.SingularCyclotomicTaylor`; the full Taylor sum with
binomial coefficients is not yet formalized. From binom(n,k)=(n/k)binom(n-1,k-1) we have
v_p(binom(n,k))>=a-v_p(k). Thus the kth summand has valuation at least
e+a-2b+k/phi(p^j), b=v_p(k). For each b this is minimized at k=p^b.
The sequence f(b)=p^b/phi(p^j)-2b has consecutive difference
p^(b-j+1)-2, strictly negative for b<j and strictly positive for b>=j
because p>=3. Hence its unique minimum is k=p^j. For this k equality
holds in the binomial bound: binom(n-1,p^j-1)=product_{i=1}^{p^j-1}
(n-i)/i is a p-unit because v_p(i)<j<=a.
The unique minimal summand therefore gives
v_p(A(z)-A(1))=e+a-2j+p/(p-1). This is nonintegral, unlike t,
so no cancellation with A(1) is possible.

The norm over Q_p(z)/Q_p contributes phi(p^j) times the minimum.
Its normalized unit is 1 mod p: if A(1) dominates, divide by A(1);
otherwise divide by C*pi^(p^j), where C=p^e binom(n,p^j)/p^j.
The ratio is 1 modulo the maximal ideal; its norm is 1 modulo p
since the extension is totally ramified. The norm of pi is p,
and the rational leading unit is raised to phi(p^j), a multiple
of p-1. Thus its unit residue is 1 in either case. Multiplying
the cyclotomic norms and the B-resultant proves the lemma.

Finally the discriminant identity is D=(-1)^(n(n-1)/2) n R/q^(n-1)
(Cullinan–Gajek-Leonard, INTEGERS 25 (2025), A39, equations (2),(6)).
For n=1 mod 4 the sign is positive and q^(n-1) is a square.

## Specialize at 3, remove the harmonic obstruction

For m=1, H=X, Res(G_d,H)=1 (d odd), A(1) unit, so R unit.
For m=2, H=X(1-X), and Res(G_d,H)=d mod 3 since G_d(1)=d,
and the product of its roots is 1. In both cases the gcd hypothesis
holds since 3 does not divide d. Thus for m=2 the unit of D is d^2=1.

Write h_k=sum_{i=1}^k 1/i. The elementary recurrence
h_{3k+r}=h_k/3 + sum_{1<=i<=3k+r,3 not dividing i} 1/i
holds for r=0,1,2. The second term is 3-integral, and for r=0
it is divisible by 3 (pairs of residues 1 and 2).
If v_3(h_k)<=0, every child has valuation v_3(h_k)-1<0.
The only possible positive-valuation nodes in the ternary tree are
therefore obtained by expanding nodes of positive valuation starting
at 1,2. Exact rational checks give

k:       1 2 6 7 8 21 22 23 66 67 68
v_3(h_k):0 1 0 1 0  0  1  0  0  0  0

Hence v_3(h_k)<=1 for all k>=1, with equality precisely at 2,7,22.
This is a finite induction, not a conjectured bound.

If a>=2, repeated r=0 recurrence gives v_3(h_n)=v_3(h_d)-a<0:
at each step h_k/3 has valuation <=0 and the other summand has
valuation >=1. Consequently t=e+v_3(h_d)-a<=e-a+1.
This is strictly less than every cyclotomic threshold, the smallest
being e-a+3/2. Thus v_3(R)=(3^a-1)t is even.

If a=1 and v_3(h_d)<=0, the same reasoning gives t<=e-1,
again below the threshold. If a=1 and v_3(h_d)=1, then
d in {2,7,22}; odd n=1 mod 4 permits only d=7, n=21.
Here e=2, h_21=5 mod 9 (exact rational computation),
so t=3 and the sole threshold is 5/2. The general lemma yields
v_3(R)=5, v_3(D)=1-40+5=-34. For a=0 the resultant is a unit.

At n=21, the published Theorem 5 gives the separate 7-adic witness
(or directly H=X+X^2/2+X^3/3 modulo 7, H(1)=11/6 !=0, and
Res(G_3,H)=13/36 !=0 modulo 7). This covers the exception.

## Verification and limitations

Python 3.13.5, SymPy 1.14.0: exact discriminants for n=5,9,...,101
(25 checks) matched both the valuation and unit. For n=5,9,...,10001,
all 2500 parity checks agreed with the theorem, including n=21;
209 singular cases yield a new local witness relative to the nonzero
residue test of #2 (not new degrees relative to its combined search).
49 square degrees, zero singular 3-adic square witnesses.

Run: python3 Yamamura/Research/singular_cyclotomic_valuations.py --check 101 --limit 10001

The antiderivative and shifted geometric factorization steps now have formal
declarations, but the route remains open. First remaining formal obligation:
establish the full polynomial Taylor identity by coefficient calculation and
the unique minimum for p-adic valuations of its summands; the cyclotomic norm
valuation/residue and the finite harmonic tree induction remain formal
obligations. Start with
lake exe cache get, then build a module under Yamamura/Research for
the harmonic recurrence and induction. Generalization to primes
p>=5 needs control of positive-valuation harmonic nodes and the
additional singular roots of H; the current argument does not resolve
those roots or all odd square degrees.
