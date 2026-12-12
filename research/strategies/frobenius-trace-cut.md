# All-prime binomial capacity and fixed-field trace cuts

Refs #1, #373, #486, #623, #625, #652, #655, #658, #659. The new items
are the effective CRT kernel and one all-prime capacity inequality, and
an orbit-sum construction for the reduced norm and moment ideal in a
fixed field. This is an obstruction to support, not a proof that a
noncancelling prime exists.

## Effective CRT kernel

Let n>1 be odd, 1<d|n, p a prime not dividing n, and let
H=<p> in (Z/dZ)^× have size f. Choose the largest divisor t of d for
which rad(d/t)=rad(d) and the full kernel of reduction modulo d/t is
contained in H. The group order ratio is then f/ord_(d/t)(p)=t.
There is a closed order formula for this maximal t. For every
q^e || d, set
```
w_q = v_q(ord_(q^e)(p)),
z_q = v_q(ord_(d/q^e)(p)),   ord_1(p)=1.
t = product over q^e||d of q^max(w_q - z_q,0).
```
Indeed for any 0≤a≤e−1, the ratio of image sizes after lowering q^e to
q^(e−a) is a power of q. Its exponent is
max(w_q,z_q) − max(w_q−a,z_q,0). This uses the odd-prime lifting of
multiplicative order: after the first order modulo q, each step
multiplies the order by q once the valuation of p^(ord_q(p))−1 is
exceeded. It follows directly by applying the binomial expansion to
a q-adic unit congruent to 1 modulo q. The full subgroup of size q^a
is contained exactly when this ratio equals q^a, i.e. a≤max(w_q−z_q,0).
The kernels for distinct q lie in different CRT coordinates and the
product of the contained kernels is contained in H. This proves
maximality. One must **not** use the product of the local wild parts:
p=11 modulo d=63 has local orders 6 and 3, total order 6, and no
nontrivial full binomial kernel, whereas p=29 has local orders 6 and 1
and a kernel of size 3.

## A uniform constraint at every tame prime

On primitive d-torsion reduce L_n F_n, where F_n=1+Σ X^k/k and
L_n=lcm(1,...,n). If any value is singular modulo p, then
```
                      f(t+1) ≤ n.
```
In particular t²<n, and t<s for n=s². Proof by two independent calculations:

* If p>n, the entire fibre X^t−y is singular at y=x^t, since it is
  contained in the Frobenius orbit. The y has degree f/t and is
  nonidentity. #625's integration polynomial for t|n has degree n/t
  and has multiplicity t+1 at each conjugate y. Hence
  (t+1)f/t ≤ n/t. This uses the exact complete-fibre bound, not
  just the number of roots of F_n. For an independent description of
  that step, put Q=n/t and use the polynomial with coefficients
  1/(tj)(tj−1)···(tj−t+1) for j=1,...,Q, with constant
  1/[(-1)^(t−1)(t−1)!]. The Euler operators obtained by omitting
  one factor from product_(b=0)^(t−1)(tY d/dY−b) applied to it yield
  the t cyclic coefficient rows (times Y in the nonconstant rows).
  They span the operators through order t−1 by evaluation at
  b=0,...,t−1. The full operator gives Σ_(j=1)^Q Y^j, vanishing at
  y. Thus the derivatives through order t vanish at every conjugate,
  giving multiplicity at least t+1.
* If p≤n, let P=p^a be the largest power at most n and b=floor(n/P).
  Since b<p≤P, one has b²<bP≤n without a square hypothesis. Modulo p, dividing the
  common unit L_n/P leaves Σ_(j=1)^b X^(jP)/j, so the Frobenius
  conjugate x^P is a root of a polynomial of degree b−1 (after
  removing the monomial). Hence f≤b−1. Since t≤f this implies
  f(t+1)≤b²<n. This case gives the stronger f≤b−1.

For n=q^(2a) and d=q^k (q odd), p≠q, put
c=v_q(p^(q−1)−1). Then v_q(f)=max(k−c,0) and t=q^max(k−c,0). Thus
**any nonunit conductor must have k≤a+c−1**. For prime squares the
upper conductor q² can only use primes from the Teichmüller lifts
p^(q−1)=1 mod q², without placing p above n. For a certified
odd-valuation lower prime outside this subgroup, no upper cancellation
is possible. Equivalently, if the squarefree kernel of the lower
norm has a nontrivial image in the order-q quotient of
(Z/q²Z)^× after stripping q, the full norm is nonsquare; a nontrivial
image of the *norm itself* does not suffice, since q is odd and an
even multiplicity can have nontrivial image. For higher powers the
same argument gives a prime-dependent cutoff on all higher conductors.

At actual strict-Q3 n=441,d=441,p=443 the effective t=7 rather
than naive t=21 (f=42). The incorrect formula would assert an
exclusion by 42·22>441; the correct capacity alone does not decide
this row. At p=461 the effective t=21, f=42 and the cut does
exclude the primitive factor. This illustrates why computing local
orders separately but ignoring their overlaps is not justified.

## Fixed-field moments and a reduced integral determinant

Now let d=q^k, and H0 be a fixed subgroup of order ell in (Z/dZ)^×.
The following also applies when ell is not prime. Its distinct
monomials evaluated at a primitive root x are z_h=x^h, h in H0. For
A=L_n F_n form moment traces in E=Q(zeta_d)^H0,
```
B_j = Tr_(Q(zeta_d)/E)(zeta_d^j A(zeta_d)),   0 ≤ j < ell.
```
At any odd or even p not dividing d, after passing to an unramified
extension splitting the torsion, the matrix (z_h^j) is a unit
Vandermonde. Therefore B_j all vanish at the same prime of E iff
the entire H0-coset vanishes. The minimum valuation of the moments
is exactly the minimum depth among these ell values, also at capped
precision. When H0⊂<p> the depths in that coset agree, so this is the
exact depth there. One can calculate the ideal of all moments in E
to retain same-prime synchronization. The gcd of rational norms of
just B_0,B_1 is only a **necessary** cut: divisibility of two rational
norms is not evidence that the same prime above p occurs. To rule
out all primes with order divisible by a prime ell, take the unique
subgroup of order ell in this cyclic group. This yields a short
list of certified congruence restrictions even when no residue
degree of the actual roots is known.

There is a direct fixed-field matrix, without finding a minimal
polynomial for a Gaussian period. In Q[X]/(X^d−1) use orbit sums of
the exponents modulo d. The quotient to Q(zeta_d) kills the d/q
distinct residue-class sums S_i=Σ_(j=0)^(q−1) X^(i+j d/q). Their span
is H0-stable. The invariant part has the relation Σ_{i in O} S_i
for each lower orbit O modulo d/q. That relation is just the sum of
all upper orbit sums lying above O, each with coefficient one.
Delete exactly one upper pivot orbit over each O. The remaining
sums give a basis of E: exactness of taking rational invariants
follows by averaging. For each pivot eliminate its row by
subtracting its coefficient from the other rows above O. Multiply
by a trace in the cyclic algebra, and use this elimination to get
an integral matrix of size phi(d)/ell for its rational norm.
Over Z[1/ell] this orbit construction represents the whole invariant
quotient. The norm determinant is exact even at primes dividing ell
because it is a rational field determinant in an integral matrix,
not a claim that the chosen lattice is maximal there.

## Exact controls and current gap

The two adjacent trace norms at (n,d)=(49,49) have gcd 1 for
both ell=2 and ell=3. Capacity excludes ell=7. Thus every actual
upper singular prime p≠7 is **fully split modulo 49**, with no
search cutoff. At d=7 the same conclusion follows from gcds 1,4
and the leading monomial at p=2. This strictly extends #658's
conductor-7 obstruction. Likewise (25,25) is split-only apart
from p=5; (121,121) is split-only apart from p=11 (the only
extraneous odd candidate 3 is removed by direct reduction).
For n=441 the d=49 cuts for ell=2,3 are both 1, so only orders
1 and 7 remain for that factor at p∤441. For its d=7 factor,
the extra p=13 candidate is a unit, while p=2 is excluded by the
first-band monomial. This statement does not cover the other
conductors of 441.

A positive reciprocal control (n,d,p)=(21,7,41) is retained by
the calculation and independently has the two conjugate roots.
Two independent private lower witnesses use this criterion without
computing any upper factor: (n,p)=(49,88725463) and (841,9281).
In each case p splits modulo q, jumps to order q modulo q², and
an exact lift of the unique active lower linear factor has depth one.
These degrees were already known; the calculation exercises the
noncancellation implication, not new degree coverage.

The certificates concern nonvanishing modulo p; they do not
decide the quadratic character of units or guarantee any odd
valuations in the remaining split subgroup. To use #659, seek an
actual marked support contradiction in the remaining Teichmüller
classes or an independent surviving split-jump lower prime.

Reproduce with
`python3 Yamamura/Research/check_frobenius_trace_cut.py`, then
`python3 scripts/verify.py`. Lean checks the Vandermonde moment
criterion and the two-branch arithmetic capacity transfer; the
cyclotomic field, CRT, and #625 linkage are written mathematics.
