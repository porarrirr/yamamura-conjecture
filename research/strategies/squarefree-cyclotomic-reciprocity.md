# A reciprocal symbol for every odd squarefree second-band index

[Issue #871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The [Lean module](../../Yamamura/Research/SquarefreeCyclotomic.lean)
proves the primitive-valuation and independence results of §1.
Sections 2–3 apply them on paper to the actual resultants at a
**prescribed** degree. The analytic inputs are external.

## 1. The primitive valuation

Write $A_d=\Phi_d(-2)$ for $d$ odd and $d>1$.
For **every squarefree** such $d>3$ there is a prime $r$ with
$$
 v_r(A_d)\text{ odd},\qquad \operatorname{ord}_r(-2)=d .
$$
Equivalently $\operatorname{ord}_r(2)=2d$, since $d$ is odd.
Every nonempty finite product of distinct $A_d$ at odd squarefree
indices $d>1$, **including 3**, is nonsquare.

The issue with using $A_d\equiv3\bmod 4$ directly is a possible
imprimitive prime. For example $11\mid A_{55}$ and
$\operatorname{ord}_{11}(-2)=5$. The new test uses a Jacobi symbol
whose denominator is independent of the prime factorization of $A_d$.

First $A_d$ is positive and $3\bmod 4$. Indeed for $d=hp$ with
$p$ prime, $p\nmid h$, use
$$
 \Phi_{hp}(X)\Phi_h(X)=\Phi_h(X^p).
$$
Modulo 4 at $X=-2$ the right side is $\Phi_h(0)$.
When $h=1$ this is $-1$ while $\Phi_1(-2)=-3$.
When $h>1$ it is 1, so induction gives the assertion.

If $p\mid A_d$ and $p\nmid d$, reduction of the cyclotomic polynomial
gives order $d$. If $p\mid d$, write $h=d/p$. Then $p\nmid h$ and
the reduction is $\Phi_h^{p-1}$, so the order is $h$, and $h\mid p-1$.
In particular $p$ is the largest prime divisor of $d$, uniquely
determined. Thus if the claim failed we would have
$$
 A_d=p t^2,\qquad p\equiv3\pmod 4.
$$
The case $h=1$ forces $p=3$ and is excluded.

Set $M=2^h-1\equiv3\bmod4$. Since $h\mid p-1$ and $p$ is odd,
$(-2)^p\equiv-2\bmod M$. The factor $\Phi_h(-2)$ divides
$(-2)^h-1\equiv-2\bmod M$, a unit. Hence the displayed polynomial
identity gives $A_d\equiv1\bmod M$. But $2^h\equiv-1\bmod p$ and
$-2$ has odd order modulo $p$. Quadratic reciprocity now gives
$$
 \left(\frac{p}{M}\right)
   =-\left(\frac{M}{p}\right)
   =-\left(\frac{-2}{p}\right)=-1.
$$
This contradicts $A_d=p t^2\equiv1\bmod M$.
For independence take the largest index $d$ in the product.
Its prime $r$ cannot divide any earlier atom, since $A_e$ divides
$(-2)^e-1$. If the maximum is 3, the product is $A_3=3$.

[PR #161](https://github.com/porarrirr/yamamura-conjecture/pull/161)
and [#162](https://github.com/porarrirr/yamamura-conjecture/pull/162)
use an incompatibility between obstructions at two different indices
to supply private primes for square seeds. Here the lower squarefree
index itself always works, with no hypothesis at the higher index.
[PR #284](https://github.com/porarrirr/yamamura-conjecture/pull/284)
handles prime powers by a different argument. Its primitive primes
and ours can be used in the same maximum-index argument on paper.
[PR #599](https://github.com/porarrirr/yamamura-conjecture/pull/599)
concerns square indices. Our use of $3\bmod4$ is specific to squarefree
indices. In particular it does not settle the primitive question for
general mixed nonsquarefree indices.

## 2. Separating actual factors at one degree

Write $L_n=\operatorname{lcm}(1,\ldots,n)$,
$R_d(n)=\operatorname{Res}(\Phi_d,L_n F_n)$. The following uses
only the second leading digit, even for imprimitive examples like 55.
[PR #926](https://github.com/porarrirr/yamamura-conjecture/pull/926)
also covers general mixed nonsquarefree indices, using larger digits
when necessary. Here is a uniform transfer statement for our indices.

Suppose we have the integrated prime-ideal estimate
$$
 \sum_{N\mathfrak a\le x}\Lambda_K(\mathfrak a)(x-N\mathfrak a)
 =x^2/2+O(x^{2-\delta}(\log |\Delta_K|+[K:\mathbb Q]))
$$
uniformly for $\mathbb Q$ and real quadratic fields $K$. Here
$0<\delta\le1/2$ is fixed. For $\delta=1/32$ use the
[Cureton–Thorner zero-free theorem](https://hexagonmath.org/2610.00200v2)
as in [#962 §2](https://github.com/porarrirr/yamamura-conjecture/blob/78b8dac931943cf8fa51b0ff643ee02770d1f816/research/strategies/sparse-band-decoding.md).
Under RH and quadratic Dirichlet GRH the same contour gives $\delta=1/2$,
since $\zeta_K=\zeta L(\cdot,\chi_{\Delta_K})$.
These inputs and their application are outside the Lean module.

There are constants $c,c'>0$ such that at any sufficiently large $n$,
for every nonempty set $S$ of odd squarefree indices above one with
$$
 \sum_{d\in S}\varphi(d)\le c n^\delta,
$$
the squarefree part of $\prod_{d\in S}R_d(n)$ exceeds
$\exp(c'n^\delta)$. In particular the actual factors in any collection
obeying this budget are independent in rational squareclasses.

Indeed $B=\prod_{d\in S}A_d$ is positive nonsquare, with
$\log B\le(\log 3)\sum_{d\in S}\varphi(d)$ by the complex root
product. For $n/3<p<n/2$ only the terms at $p,2p$ survive modulo $p$.
The reduction of $L_n F_n$ is a nonzero scalar times
$(X(X+2))^p$. The first polynomial of each resultant is monic with
constant term 1 and even degree $\varphi(d)$, so the product has
the quadratic character of $B$ modulo $p$, including zeros.
This calculation does not require $p\nmid d$.

For clarity, for fixed $0<a<b$ and positive nonsquare $D$ with
$\log D\le c_0 n^\delta$, a sufficiently small $c_0=c_0(a,b)$
ensures a prime $an<p<bn$ with $(D/p)=-1$.
Take the triangular weight $w$ of slopes $1,-1$ with support $[a,b]$.
The second difference of the integrated formula at $an,(a+b)n/2,bn$,
divided by $n$, gives the weighted ideal sum with main term
$n\int w$ and error $O(n^{1-\delta}(1+\log D))$ for
$K=\mathbb Q(\sqrt D)$ since $|\Delta_K|\le4D$.
Over $\mathbb Q$ the weighted rational prime sum is
$n\int w+o(n)$ by removing prime powers, at cost
$O(\sqrt n\log^2 n)$. If none of these primes detected $D$,
all except those dividing $2D$ would split, giving at least
$2n\int w-o(n)-O(\log(2D))$ for the ideal sum, a contradiction.

Apply this with $D=B$ on $(1/3,1/2)$ to prove that the actual product
is nonzero and nonsquare. Its factors are positive by conjugate pairing.
If its squarefree part is small, apply the same argument to that part
on $(3/4,9/10)$. Every prime there gives a square unit for every
$R_d(n)$, because only the monomial of degree $p$ survives. This proves
the asserted lower bound. Equivalently one may delete any rows with
total log-prime weight at most $c'n^\delta$ in the matrix of valuation
parities and retain the same independence.

## 3. How much of the squarefree part of the conductor lattice is covered?

Take $n=m^2$, $m$ odd, $k=\omega(m)$ and $r=\operatorname{rad}m$.
All the indices $d\mid r$, $d>1$, are actual conductors. Their total
totient is $r-1$. Thus $r-1\le c m^{2\delta}$ covers all $2^k-1$
of these factors. In particular under the $\delta=1/2$ input it
suffices that $m/r$ exceed a fixed constant.

Even without this condition one obtains the following bounds as
$k\to\infty$.

* For $\delta=1/32$ the rank is at least
  $2^{(H_2(1/16)-o(1))k}$, with $H_2$ the binary entropy function.
  For fixed $0<\epsilon<1/32$ choose $s=\lfloor(1/16-2\epsilon)k\rfloor$
  distinct primes of $m$ uniformly. The mean logarithm of their product
  is $(s/k)\log r$. By Markov a positive fraction depending only on
  $\epsilon$ of all these products are at most $m^{1/16-\epsilon}$.
  Their total totient is at most $2^k m^{1/16-\epsilon}=o(m^{1/16})$
  since $m\ge k!$. Apply §2 and Stirling, then let $\epsilon$ tend to zero.
* For $\delta=1/2$ the rank is at least
  $2^k-\exp(O(\log k\log\log k))$. In the probability measure
  assigning $d\mid r$ weight $\varphi(d)/r$, each prime $p\mid r$
  is omitted with probability $1/p$. The expected number omitted
  is $O(\log\log k)$ by Mertens on the primes at most $k$ and
  $k/k$ for the rest. Retain the indices $d>1$ omitting at least
  $C\log\log k$ primes. By Markov their total weight is at most
  $c$ for large fixed $C$, so their total totient is at most $cm$.
  At most $1+\sum_{j<C\log\log k}\binom{k}{j}$ columns were set aside.

The full discriminant uses **all** $d\mid m^2$, including the large
nonsquarefree ones. A relation of the full product could match the
class of the retained subproduct with the class of its complement.
Excluding that equality at a prescribed residual root remains open.

## 4. Reproduction

Use the pinned Lean 4.36.0, Python 3.12.16 and SymPy 1.14.0.

~~~sh
lake build Yamamura.Research.SquarefreeCyclotomic
python3 Yamamura/Research/check_squarefree_cyclotomic.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/squarefree-audit.json
~~~

The [control](../../Yamamura/Research/check_squarefree_cyclotomic.py)
computes all 204 integer atoms for odd squarefree $3\le d\le501$.
It checks the two imprimitive cases above 3, namely
$(d,p,M)=(55,11,31),(301,43,127)$, and factors the stripped values
at all 48 indices $3<d\le121$ to verify an odd primitive valuation.

For $m=1\,336\,335=3\cdot5\cdot7\cdot11\cdot13\cdot89$ the degree
$n=1\,785\,791\,232\,225$ is in the third dyadic quarter.
Use consecutive primes above $n/3$ through $595\,263\,746\,009$.
The 67 rows give binary rank 64 on the 63 nontrivial squarefree
conductor factors and one additional column for the full product.
This certifies every nonempty combination of the 64 classes at once.
The calculation uses the congruence in §2 and the full-product value
$3(1+2^n)$ up to squares. The divisor recursion was compared against
1,072 direct polynomial evaluations for $d\le120$. There were 35
negative full-product signs, first at $595\,263\,744\,149$.
This is a nonresidual control. These finite calculations are outside Lean.

### A two-band certificate for every conductor at this same degree

[check_squarefree_full_rank.py](../../Yamamura/Research/check_squarefree_full_rank.py)
tests the stronger statement that **all 728** actual factors $R_d(n)$,
$d\mid n$, $d>1$, are independent even after deleting the valuation
rows at every prime $\le60\,000$. It takes the same Python and SymPy
versions and no inputs.

~~~sh
python3 Yamamura/Research/check_squarefree_full_rank.py
~~~

Work over $\mathbb F_2$, encoding a negative quadratic symbol by 1.
Use a column for each of the 6,057 primes up to the cutoff and one for
each of the 728 products $V_d=\prod_{e\mid d,\ e>1}R_e(n)$.
In increasing index order the change from factors to products is
unitriangular. In Band 2 the column of $V_d$ is the character of
$3(1+2^d)$, since the product of the corresponding atoms is
$(1+2^d)/3$. All symbols on the selected rows are nonzero.
In Band 1 all $V_d$ are square units. The two lists of primes below
are consecutive starting just above the indicated lower endpoint.

| Band | Lower endpoint | Last prime | Rows | Cumulative rank |
|---|---:|---:|---:|---:|
| 2 | $n/3$ | 595,263,935,351 | 7,200 | 6,775 |
| 1 | $n/2$ | 892,895,617,123 | 32 | 6,785 |

The initial deficit is **forced**. For
$d=3,5,7,9,11,13,15,21,25,33$, all primes occurring to odd
valuation in $3(1+2^d)$ lie below the cutoff. Thus in Band 2 each
of these ten different product columns equals a specified sum of
small-prime columns. The rank computation shows these relations span
the entire kernel of the first 7,200 rows. The restriction of the
next 32 rows to these ten relations has rank ten. The check verifies
both ranks, the relations on every Band 2 row, and the cumulative
rank. It also verifies that the Band 2 product columns alone have rank
728. For speed it uses tables of squares and quadratic reciprocity on
the small-prime columns, comparing with Euler's criterion at both ends
of each sample.

A nonempty subproduct with even valuations outside the cutoff would
be a square times a product of the small primes, by positivity. This
would give a nonzero kernel vector on the combined matrix. Hence there
are 728 independent valuation columns outside the cutoff. This proof
is for this one degree. It does not identify the large valuation primes
with the character probes, or yield a uniform lower bound on rank at
residual roots.
