# Triangular shifts for harmonic orbits

Mathematical research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871#issuecomment-7796540275)
and [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870#issuecomment-7796679568).
[Lean counts and parameter certificates](../../Yamamura/Research/TriangularHarmonicShifts.lean).

## 1. Claims

For $1\le j<p$ with $p$ prime, write $H_j(X)=\sum_{i=1}^j X^i/i$.
Let $d\ge1$ and $c\in\overline{\mathbb F}_p$. Count the **distinct**
solutions of
$$
                    X^d=1,\qquad c+H_j(X)=0 .
$$
Write $G$ for their number, including 1 if applicable, and $G_*$ for
the number different from 1. Then
$$
                          G^4<1000 d^2 j.                       \tag{1}
$$
The finite version below gives more precise orbit exclusions.

Take $n=B^2q^2$ with $q$ prime and write
$R_d(n)=\operatorname{Res}(\Phi_d,\operatorname{lcm}(1,\ldots,n)(1+H_n))$.
Consider either row of the table.

| $B$ | $q$ at least | $h$ |
|---:|---:|---:|
| 1 | 1,284,239 | 8 |
| 3 | 428,080 | 4 |

* Every $p\le n$ dividing $R_q(n)$ is prime to $q$ and has
  $\operatorname{ord}_q(p)<(q-1)/h$.
* If $q-1=2^a r$ with $r$ an odd prime and $2\le 2^a\le h$, **no**
  $p\le n$ can have odd valuation at one of $R_q(n),R_{q^2}(n)$
  and positive valuation at the other. In fact there are at most
  $2^{a-1}-1$ common prime divisors up to $n$, even counting those
  with even depths. For $a=1$ there are none.
* Under the same factorization, if $q\equiv2\bmod3$ and the leading
  ternary digit of $q^2$ is 2, a square discriminant forces a common
  prime **above** $n$, congruent to 2 modulo 3, with odd valuation in
  both layers. The first two bullets need no ternary hypothesis.

These cutoffs cover the indicated cases starting at the residual
threshold $Bq\ge1\,284\,239$. We do not assume the remaining binary
or second-band restrictions, or assert that any residual root exists.

The starting point is the polynomial-tuple argument in
[#986 §5](https://github.com/porarrirr/yamamura-conjecture/blob/3a210c7a4fa6ecbfb98984cfcefbfcc0c409aafe/research/strategies/harmonic-orbit-jets.md).
There the bound is $G^4<65536d^2j$ for $c=0$, with a large size
condition in §6 for the prime pair. Here we keep every distinct
monomial in a triangular region, assign its exponent consistently
across harmonic degrees and count only the blocks seen within a
single window. This also replaces the growth condition in
[#991 §5](https://github.com/porarrirr/yamamura-conjecture/blob/fabd6a276d3fe6c15ae62d74f9f9c35fe5434e60/research/strategies/cyclotomic-valuation-order.md)
in the indicated cases with $B=3$. These are paper arguments with
Lean proofs of the counting and numerical inequalities.

## 2. Finite inequality and dimension count

Take positive integers $A,E,L,D$ with $L,D<p$ and put
$$
 T=\min\left(EL,\left\lceil\frac jd\right\rceil\frac{L(L+1)}2\right).
$$
Suppose
$$
 T(A-1)+T(T-1)/2+A<j,\qquad AE(L+1)>2AD+D(D-1).                 \tag{2}
$$
Then
$$
                  D G_*\le A-1+(L-1)j+(E-1)d .                 \tag{3}
$$

For $F=c+H_j$, index the columns by the integer sets below and their residues modulo $d$.
$$
 \begin{aligned}
 S_h &=\{i+bj+ud:0\le i<A,\ 0\le b<h,\ 0\le u<E\},\\
 R_h(A)&=\{i+bj\bmod d:0\le i<A,\ 0\le b<h\}.
 \end{aligned}
$$
Here $R_h(A)$ is only local notation in §§2–3, separate from the
integer resultants. Use one column $X^e F^k$ for each $0\le k<L$
and $e\in S_{L-k}$. Section 3 proves their independence.
All have degree at most the right side of (3).

For the union of the first $m$ translates of a set along an arithmetic
progression, the number of new elements at each step is nonincreasing.
Indeed translation back by one step injects the new part into the
previous new part. Thus the average size per step is nonincreasing.
Apply this first to translation by $j$, then to translation by 1 with
the roles of $i,b$ reversed. This gives
$$
  2\sum_{h=1}^L |R_h(A)|\ge (L+1)|R_L(A)|,\qquad
  A |R_L(A+r)|\le(A+r)|R_L(A)|.
$$
Each residue in $R_h(A)$ gives at least $E$ distinct integers in $S_h$
by varying $u$ in a single representation. Thus the number of columns
is at least $E(L+1)|R_L(A)|/2$.

Let $\Theta=X(1-X)\partial_X$. Since $\Theta F=X(1-X^j)$, one
application to a term can increase $i$ by at most one and preserves
the bound $b+k<L$. The increase in $b$ by one is possible only when
$k$ decreases. On the solutions we can use $F=0$ and $X^d=1$.
For order $r$, the evaluations of all $\Theta^r(X^eF^k)$ therefore
belong to the span of the evaluations of the powers in $R_L(A+r)$.
The number of linear conditions on a combination $\Psi$ to make
$\Theta^r\Psi$ vanish there for $0\le r<D$ is at most
$$
 \sum_{r=0}^{D-1}|R_L(A+r)|\le
       \big(D+D(D-1)/(2A)\big)|R_L(A)|.
$$
By (2) and $|R_L(A)|>0$ this is strictly less than the column count.
The Lean theorem `surplus` proves this strict comparison using the
actual sets after removing duplicates.

Work over $\overline{\mathbb F}_p$. By independence there is a nonzero
polynomial $\Psi$ satisfying the conditions. At each solution $x\ne1$
we have $x(1-x)\ne0$. If the multiplicity were $s<D$, the $s$-th iterate
there would be the nonzero leading local coefficient times
$s!\,(x(1-x))^s$. Thus the multiplicity is at least $D$, proving (3).

## 3. Independence with overlapping intervals

For each integer $e\in S_L$ choose a representation $e=i+bj+ud$
minimizing $b$ and then $u$. Whenever $e\in S_{L-k}$ the same choice
works, since the only new restriction is an upper bound on $b$.
Group the columns by $t=bj+ud$. A fixed $t$ always uses the same
pair $(b,u)$, because its alternative representations leave $i$
unchanged. The intervals $[t,t+A)$ can overlap. The **assigned powers
of $X$** in different blocks are disjoint, even across different $k$.

Suppose a nontrivial combination vanishes. In block $t$ write it
formally as $X^t P_t(X,Y)$ with $\deg_X P_t<A$ and
$\deg_Y P_t\le L-1-b$, to be evaluated at $Y=F$. Remove blocks with
zero polynomial. Divide by $X^{t_0}$ for the smallest remaining $t_0$
and keep the offsets $s=t-t_0<K=j-A$. Renaming the polynomials by
offset, we obtain
$$
 \sum_s X^s P_s(X,F)=0\bmod X^K,\qquad c_s=\deg_Y P_s .
$$
The initial block survives. In this interval of length $<j$, each
$u$ allows at most one $b$ and each $b$ allows at most $\lceil j/d\rceil$
values of $u$. Counting each block with weight $c_s+1\le L-b$ gives
$$
                       W=\sum_s(c_s+1)\le T .
$$

Here is the rank argument, including why disjoint assigned powers suffice.
Concatenate the coefficient rows in $Y$ of
$$
 \nabla_s^r P_s,\qquad
 \nabla_s=X(1-X)\partial_X+s(1-X)+X\partial_Y,\qquad r\ge0,
$$
using $c_s+1$ entries for block $s$. Each row annihilates the column
$(X^s F^k)_{s,0\le k\le c_s}$ modulo $X^K$. Indeed $\Theta$ preserves
$(X^K)$ and replacing $\Theta F$ by $X$ changes the result by a multiple
of $X^{j+1}$. The degrees in row $r$ are at most $A-1+r$.

For rank only multiply block $s$ by $X^s$. The rows become iterates
of $\nabla=X(1-X)\partial_X+X\partial_Y$ on the tuple $(X^sP_s)_s$.
Their span over $\overline{\mathbb F}_p(X)$ is stable under $\nabla$ by
the product rule. A dependence on earlier rows makes the preceding
span stable already. Thus full rank of the whole sequence will imply
independence of the first $W$ rows.

The span is stable under $U=X^{-1}\nabla=(1-X)\partial_X+\partial_Y$.
On polynomial tuples $U^p=(1-X)\partial_X$, since the two terms
commute, $\partial_Y^p=0$, and $(1-X)\partial_X$ is diagonal on
$(1-X)^iY^k$ with eigenvalues in $\mathbb F_p$. Hence polynomial tuples
in the span can be acted on by $\partial_Y=U-U^p$ and
$X\partial_X=XU^p/(1-X)$, again giving polynomial tuples in the span.

All assigned $X$-powers in this initial tuple are in $[0,K+A-2]$,
hence below $p$. In each block choose a power $m$ with nonzero
coefficient in the top $Y$-degree. Apply
$1-(X\partial_X-m)^{p-1}$ to the initial tuple. This selects precisely
the $m$-th power. By the common assignment no other block survives.
After division by $X^m$ the first $c_s+1$ successive derivatives in
$Y$, starting with order zero, span the block by their distinct degrees
since $c_s<L<p$. This proves full rank.

The determinant of the first $W$ original rows is now nonzero and has
degree at most $W(A-1)+W(W-1)/2<K$. The adjugate and the component 1
at $(s,k)=(0,0)$ force divisibility by $X^K$, a contradiction.

## 4. A uniform constant

For $G>0$ put $x=d/G,\ y=j/G,\ z=xy$. Then $x,y\ge1$.
If (1) fails, $j\ge1000 z^2$ and $G=j/y\ge1000 z$. Choose
$$
 \begin{aligned}
 L&=\lfloor5x\rfloor,\qquad E=\lceil5y\rceil,\qquad
 \delta=E/y-5\in[0,1),\\
 D&=\lfloor10z+1/2\rfloor,\qquad A=\lceil25z/(1+\delta)\rceil .
 \end{aligned}
$$
Here $L,D<j<p$ and $E(L+1)-2D\ge5z(1+\delta)-1\ge4z(1+\delta)$.
Multiplying by $A$ gives at least $100z^2>D(D-1)$.
Since $T\le5(5+\delta)z$, the left side of the first inequality
in (2) is at most
$$
 \left(125\frac{5+\delta}{1+\delta}+
       \frac{25}{2}(5+\delta)^2+26\right)z^2<1000z^2 .
$$
The bracket is convex on $[0,1]$ and its endpoint values are
$963.5$ and $851$. But (3) gives
$$
 DG\le D+DG_*\le D+25z+(10z-y)G .
$$
This is impossible since $(y-1/2)G\ge500z>D+25z$ and $D\ge10z-1/2$.
This step allows the possible root 1 as well.

## 5. The two conductors

Use $n=B^2q^2$ as in §1. For $p\le n$ let $p^v\le n<p^{v+1}$
and $j=\lfloor n/p^v\rfloor$. We have $j<p$ and $j<Bq$ by considering
$p\le Bq$ and $p>Bq$ separately. Only the denominators divisible by
$p^v$ survive in the integral polynomial, so its reduction is a unit
times $H_j(X)^{p^v}$. At $p=q$ both cyclotomic factors have only the
root 1. Here $j=B^2$ and $H_1(1)=1,\ H_9(1)=7129/2520$ are nonzero
modulo $q$. Thus $p=q$ is excluded.

For $p\mid R_q(n)$ there is a root of $H_j$ of order $q$. Its
Frobenius orbit has size $f=\operatorname{ord}_q(p)$, so $f\le G_*$
at $d=q$, and $f<j$ since zero is also a root. Suppose
$f\ge(q-1)/h$. The following choices satisfy (2), $L,D<j$, and
$A-1+(L-1)j+(E-1)q<Df$, contradicting (3).

| $B$ | $j$ | $A$ | $E$ | $L$ | $D$ | upper bound on $T$ | first cost in (2) at this bound |
|---:|---|---:|---:|---:|---:|---:|---:|
| 1 | $4j\le q$ | 303 | 9 | 35 | 133 | 315 | 144888 |
| 1 | $2j\le q<4j$ | 739 | 46 | 25 | 457 | 325 | 293239 |
| 1 | $q<2j$ | 1250 | 90 | 27 | 921 | 378 | 544625 |
| 3 | $j\le q$ | 877 | 124 | 13 | 637 | 91 | 84688 |
| 3 | $q<j$ | 877 | 124 | 13 | 637 | 273 | 277153 |

These inequalities are checked by `prime_index` and `small_index`,
respectively. For example the last two rows have dimension surplus
$AE(L+1)-2AD-D(D-1)=42$. The last bound on $T$ uses
$\lceil j/q\rceil\le3$. This proves the first claim of §1.

### A common prime

Assume now $p\le n$ divides both resultants. Write
$g=\operatorname{ord}_{q^2}(p)$. We have $f\mid g\mid qf$.
If $g=qf$, a root of order $q^2$ over the field generated by its
$q$-th power $y$ has degree $q$. Thus $X^q-y$ divides $H_j$,
impossible if $j<q$. Otherwise $j=sq+t$ with $s=1,2$ and $0\le t<q$.
In the remainder, the coefficients at indices $i=1,\ldots,t$ and
$i=t+1,\ldots,q-1$ are respectively
$$
             \sum_{b=0}^{u-1}\frac{y^b}{i+bq},
             \qquad u=s+1\ \text{and}\ u=s .
$$
One interval contains at least $(q-1)/2$ indices. In it the displayed
function of $i$ has numerator of degree at most $u-1\le2$ after
clearing the product of the denominators. That numerator is nonzero
at 0, and the indices are distinct modulo $p$ since $j<p$. This rules
out simultaneous vanishing, as in [#991 §4](https://github.com/porarrirr/yamamura-conjecture/blob/fabd6a276d3fe6c15ae62d74f9f9c35fe5434e60/research/strategies/cyclotomic-valuation-order.md).
Hence $g=f$. The two orbits have different orders, so
$$
                      2f+1\le j,\qquad p\le n/(2f+1).           \tag{4}
$$

If $q-1=2^a r$ as in §1, the first claim excludes every multiple of
$r$, so $f\mid 2^a$.

* For $f=1$, $p=kq^2+1$ with positive even $k$. The value $k=2$
  gives a multiple of 3 greater than 3. For $k\ge4$ we have $j\le2$,
  violating (4).
* For $f=2$, $p=kq^2-1$ since $-1$ is the unique element of order
  two modulo $q^2$. Again $k$ is positive and even. This implies
  $p\ge2q^2-1>n/5$, violating (4).
* For $4\le f\mid2^a$, both valuations are multiples of $f$ by the
  integer norm argument of [#991 §1](https://github.com/porarrirr/yamamura-conjecture/blob/fabd6a276d3fe6c15ae62d74f9f9c35fe5434e60/research/strategies/cyclotomic-valuation-order.md).
  Equivalently, prime ideals over $p$ in the two cyclotomic fields
  have norms that are powers of $p^f$. By (4), $p\le q^2$. The
  elements of order $f$ modulo $q^2$ occur in opposite pairs since
  $4\mid f$ and $-1$ is the $(f/2)$-th power of each. At most one
  representative per pair in $[1,q^2]$ is odd, and $p=2$ is excluded
  by $j=1$. The group is cyclic, giving at most $\varphi(f)/2$ such
  primes. Summing over $f=4,8,\ldots,2^a$ gives $2^{a-1}-1$.

This proves the second claim, including the even-valuation assertion.
In particular an odd valuation in just one layer at any prime up to
degree precludes **all** support in the other at that prime.

### What a square still requires

If $q\equiv2\bmod3$ and $q^2$ has leading ternary digit 2, then $n$
also has this digit. Both positive resultants are $2\bmod3$ by
reduction to a unit times a power of $X(1-X)$, using the even degrees
of the cyclotomic polynomials and $\Phi_q(1)=\Phi_{q^2}(1)=q$.
Thus each has some $p\equiv2\bmod3$ of odd depth.
At any such $p$ every conductor divisible by 3 has even depth by
the order argument. Only $q,q^2$ remain in the conductor product.
A square discriminant requires the same odd depths modulo two in
these two layers, by [#991 §§2–3](https://github.com/porarrirr/yamamura-conjecture/blob/fabd6a276d3fe6c15ae62d74f9f9c35fe5434e60/research/strategies/cyclotomic-valuation-order.md).
Thus the prime must be above $n$. In fact under the square hypothesis
both layers have **only even valuations at every** $p\le n$ with
$p\equiv2\bmod3$. For $B=1$ that last conclusion holds at all
$p\le n$ without any ternary hypothesis.

Above $n$ the constant 1 survives, and the length is $n$, so the
short-length argument no longer applies. For $B=3$ the separate
paper argument of [#987 §5](https://github.com/porarrirr/yamamura-conjecture/blob/32ab3c618d2703be0a8194ff8866ddb4b66e5602/research/strategies/long-cauchy-rows.md)
under its residual hypotheses also forces $p^{q-1}\equiv1\bmod q^2$.
We have no exclusion of matching odd valuations above the degree.
Neither witness problem is resolved.

## 6. Verification boundary

The Lean file proves the distinct-column and derivative-condition
counts including their strict comparison, and the inequalities for
the parameters of §5. The polynomial independence, multiplicity
argument, uniform bound and arithmetic applications here are paper
results. No other research branch is needed for the Lean build.
The commands below use Lean and Mathlib 4.36.0.

```sh
lake build Yamamura.Research.TriangularHarmonicShifts
lake env leanchecker --verbose Yamamura.Research.TriangularHarmonicShifts
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/triangle.json
```
