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

## 6. An exact reduction above degree

Here is a further [application](https://github.com/porarrirr/yamamura-conjecture/issues/871#issuecomment-7796918621)
to the two conductors. It separates two possibilities for a shared
odd valuation, including above degree where $j$ is no longer small.
Relative norms and products over subgroups also appear in
[#377](https://github.com/porarrirr/yamamura-conjecture/pull/377),
[#381](https://github.com/porarrirr/yamamura-conjecture/pull/381) and
[#787](https://github.com/porarrirr/yamamura-conjecture/pull/787).
We use the subgroup of **order** $2^a$ and the bound on the number
of distinct zeros to control the entire support of a coefficient gcd.

Keep the two ranges in §1. Write $q-1=H r$ with $H=2^a\le h$ and $r$
odd. For now $r$ need not be prime. Let $U$ be the subgroup of order
$H$ in $G=(\mathbb Z/q)^\times$. In this section write $A$ for the
integral polynomial $\operatorname{lcm}(1,\ldots,n)(1+H_n)$, and form
$$
 \begin{aligned}
 A_1(X)&=A(X),&
 A_2(X)&=\operatorname{Res}_Y(Y^q-X,A(Y)),\\
 B_i(X)&=\prod_{u\in U} A_i(X^u)\bmod\Phi_q(X),&
 C_i&=\gcd\{\text{coefficients of } B_i\},\qquad i=1,2 .
 \end{aligned}
$$
Use the unique remainders of degree $<q-1$ and positive gcds.
For any primitive $q$-th root $x$, the $q$ roots of $Y^q=x$ are
primitive of order $q^2$, giving
$\prod_x A_i(x)=R_{q^i}(n)$. These integers are nonzero by reduction
modulo 2. In particular the $C_i$ are nonzero.

**Claims.**

1. Every prime divisor of $C_1$ exceeds $n$.
2. $C_i^r\mid R_{q^i}(n)$. At every prime $p\ne q$ for which
   $r\mid\operatorname{ord}_q(p)$ we have the exact formula
   $v_p(R_{q^i}(n))=r\,v_p(C_i)$.
3. Suppose also that $r$ is prime. In the ternary case of §1 a
   square discriminant requires some $p>n$, $p\equiv2\bmod3$,
   of one of the following two kinds.
   * It has order $r$ modulo $q$ and **both** $v_p(C_1),v_p(C_2)$
     are odd.
   * It has $p=kq^2+1$ with $k\equiv4\bmod6$ and both original
     valuations odd. In particular $k\ge4$ for $B=1$ and
     $k\ge10$ for $B=3$.

Consequently a gcd $\gcd(C_1,C_2)=1$ rules out the first possibility
without factoring either resultant. Even a gcd having prime divisors
only $1\bmod 3$ suffices for this use. This test by itself leaves
the second possibility.

### Proof

If $p\mid C_1$, it cannot be $q$ by the reduction at 1 in §5.
For every primitive $q$-th root $x$ in characteristic $p$,
some $A(x^u)$ vanishes. There are $r$ disjoint orbits of $U$,
so there are at least $r\ge(q-1)/h$ distinct primitive zeros.
If $p\le n$ then $H_j$ vanishes at all of them and $j>r$.
The proof by the parameter table in §5 applies with $r$ in place
of $f$, because only the number of nonzero roots was used. This
contradicts (3), proving the first claim.

For $p\ne q$ work in a finite unramified extension of $\mathbb Q_p$
containing the $q$-th roots of unity. Fix a primitive root $z$ and
put $w(s)=v_p(A_i(z^s))$ for $s\in G$. The products defining $B_i$
have depths $m(s)=\sum_{u\in U}w(su)$. The Vandermonde matrix at the
primitive roots has unit determinant, since those roots remain
distinct after reduction. Evaluation and interpolation are therefore
integral and
$$
 v_p(C_i)=\min_s m(s),\qquad
 \sum_s m(s)=H\sum_s w(s)=H v_p(R_{q^i}(n)).
$$
This proves the divisibility bound at $p$. It also holds at $q$,
where neither resultant vanishes modulo $q$ and hence neither
coefficient gcd does.

Frobenius preserves $w$. When $r$ divides the order of $p$, the
subgroup generated by $p$ contains the unique subgroup of order $r$.
Since $(H,r)=1$, the product $U\langle p\rangle$ is $G$. Every
translate of $U$ thus gives the same sum $m(s)$, proving equality.
The finite group arguments are checked in `orbit_total`, `orbit_bound`,
`orbit_support` and `orbit_exact`. The interpolation and the application
to cyclotomic quantities are on paper.

Finally take the prime supplied by §5. Its order modulo $q$ is odd
by the order divisibility of the lower depth. When $r$ is an odd
prime the only options are $r$ and 1. In the former case claim 2
preserves the parities. In the latter case we need the order modulo
$q^2$ as well. A jump to $q$ would force an entire fibre $Y^q=x$ of
zeros of $1+H_n$ at $p>n$. Apply the finite inequality
[(6) of #987](https://github.com/porarrirr/yamamura-conjecture/blob/32ab3c618d2703be0a8194ff8866ddb4b66e5602/research/strategies/long-cauchy-rows.md)
with $t=q$, zero exceptions and 7 blocks. For $B=1,3$ its $K$ is
8, 64 respectively and the integer parts of both thresholds are at most 18,915.
Thus $p\equiv1\bmod q^2$. Reducing $p=kq^2+1$ modulo 6 gives the
stated restrictions. This last use of #987 is a paper implication.

### Integer procedure and controls

Folding the coefficients of $A$ modulo $X^q-1$ and taking cyclic
products with indices multiplied by $u$ computes $B_1$ after
subtracting the last coefficient from the others. The positivity of
the original coefficients gives $C_1\le A(1)^H$. To find
$\gcd(C_1,C_2)$ it suffices to compute $B_2$ modulo $C_1$. For example
one can use Newton identities for the $q$ values $A(y)$ at $y^q=X$.
The $k$-th power sum is $q$ times the terms of $A(Y)^k$ whose
exponents are multiples of $q$, with $Y^q$ replaced by $X$. Every
integer $1,\ldots,q$ used for division is invertible modulo $C_1>1$
by claim 1. When $C_1=1$ no upper calculation is needed.

The [small controls](../../Yamamura/Research/check_triangular_contents.py)
use exact integers for both layers and compare with independent
fraction-free determinants. For each of four inputs at $q=7,H=2$,
the script checks divisibility in claim 2 and the depth equalities at
all primes up to 300 satisfying the order hypothesis. In the two
actual cases $B=1,3$ the gcds $(C_1,C_2)$ are $(1,1)$. To exercise
nonzero depths the other two inputs replace $A$ by
$P_c(X)P_c(X^7)$, $P_c=c+X+X^2+X^4$. At $p=67$ the depths of
$(C_1,C_2)$ are $(1,7)$ for $c=12$ and $(2,14)$ for $c=190$.
The corresponding resultant depths are three times those pairs.
These are arithmetic controls only. The synthetic polynomials are
not instances of the conjecture, and the actual small cases test
claim 2 outside the large-$q$ applications. We have no general
evaluation of the gcd or exclusion of fully split common primes.

## 7. Verification boundary

The Lean file proves the distinct-column and derivative-condition
counts including their strict comparison, the inequalities for the
parameters of §5 and the finite group statements in §6.
The polynomial independence, multiplicity
argument, uniform bound and arithmetic applications here are paper
results. No other research branch is needed for the Lean build.
The commands below use Lean and Mathlib 4.36.0 and CPython 3.12.16.

```sh
lake build Yamamura.Research.TriangularHarmonicShifts
lake env leanchecker --verbose Yamamura.Research.TriangularHarmonicShifts
python3 Yamamura/Research/check_triangular_contents.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/triangle-final.json
```
