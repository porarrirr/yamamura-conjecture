# Failure of order and digit bounds at the square-root cofactor

Independent refutation research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The comparison is [#1007 §7](https://github.com/porarrirr/yamamura-conjecture/blob/2ee3d3cd71fcf8a859dcefb2a858d1a2376d0500/research/strategies/compressed-fourier.md).
This proof uses no results or source files from that branch.

## The two auxiliary claims

Let $m=pq$ with odd primes $p<q$, $n=m^2$, $d=pq^2$. Then
$n/d=p<\sqrt m$. Require $3M/2<n<7M/4$, $M$ the largest power
of two at most $n$. For integers $m<x\le n$ coprime to $d$, set

$$
 j=\lfloor n/x\rfloor,\qquad
 f=\operatorname{ord}_d(x),\qquad g=\operatorname{ord}_{pq}(x).
$$

Consider the following proposed bounds as $m$ grows through these roots:

1. The primes $x$ with $f$ odd and $2f<j$ have log weight $o(m)$.
2. The **integers** $x$ with $f$ odd, $2f<j$ and $f=g$ number $o(m)$.

Both are false. On the same infinite family with $p\asymp q$ we find
$\gg m/\log m$ primes in $(3m,4m)$ as in part 1, **all with $f=qg$**,
and $\gg m$ integers as in part 2. We can arrange $p/q$ as close to
one as desired, with implied constants depending on this choice.

We also prove that every exhibited prime in part 1 fails the actual
resultant test. Part 2 does not assert primality. The simultaneous
conditions **prime and $f=g$** are outside both refutations. The
binary condition alone is weaker than the residual condition.

## 1. Choosing many pairs in one binary interval

Use [Maynard, *Dense clusters of primes in subsets*, Theorem 3.4](https://arxiv.org/pdf/1405.2593#page=3),
with requested cluster size two and $\epsilon=1/12$. It provides a
fixed number $k$ of forms. Choose $k$ distinct odd integers
$a_i\in[A,1.001A]$ with $A$ sufficiently large. The relative width
may be decreased arbitrarily by increasing $A$. Fix an even integer
$L>100\max_i a_i$. Use the forms

$$
 L a_i(2u+1)+1.
$$

For odd primes take $2u+1=0$ in the residue field to see admissibility.
All forms are odd. Their slopes and intercepts are fixed.

For each sufficiently large integer $h$ put
$X=\sqrt{1.6\cdot 2^h}$, $U=\sqrt X/(2LA)$.
On $U\le u\le U+0.001U$ the theorem gives $\gg U/(\log U)^k$
integers with at least two prime values. The interval length exceeds
$U^{7/12+\epsilon}$ for large $U$. Fix two indices accounting for at
least the reciprocal binomial fraction of this count. They may depend
on $h$. Write the pair as

$$
 p=Lat+1,\qquad q=Lbt+1,\qquad t=2u+1,\quad a<b.
$$

Then $X<m=pq<1.01X$ for large $h$, since both prime values are between
$\sqrt X$ and $1.004\sqrt X$. Thus $1.5\cdot2^h<n<1.75\cdot2^h$.
Within the fixed index pair each of $p,q,m$ increases strictly with $u$.

## 2. Simultaneous power residues in a prime interval

Let $\mathcal I$ be the primes in $(3.1X,3.8X)$, so $3m<x<4m$.
By the prime number theorem $P=|\mathcal I|\asymp X/\log X$.
We show that all but $O_L((\log X)^2)$ of the pairs have at least
$P/(2L^2)$ elements of $\mathcal I$ that are $L$-th powers modulo
both primes.

For $r=p,q$ the indicator on units is $L^{-1}$ times the sum of the
$L$ characters of order dividing $L$, by cyclicity. The principal pair
contributes $P/L^2$. Therefore failure requires a nonprincipal product
character satisfying
$|\sum_{x\in\mathcal I}\chi(x)|\ge P/(2L^2)$. Its inducing primitive
character has conductor $p,q$ or $pq$ and agrees on $\mathcal I$.
Any one primitive character can account for at most two pairs, by
strict increase in each slot and unique factorization.

Use the [multiplicative large sieve](https://kskedlaya.org/ant/chapter-18.html)
with conductor cutoff $\lceil2X\rceil$. To work at a length comparable
to the square of this cutoff, square each character sum first.
The coefficients are now counts of ordered
products of two primes of $\mathcal I$. They are at most two by unique
factorization and the sum of their squares is at most $2P^2$. The length
is at most $\lceil16X^2\rceil$. Thus the sum of fourth powers over the
same primitive characters is $O(X^2P^2)$, giving
$O_L(X^2/P^2)=O_L((\log X)^2)$ exceptional pairs. This is
$o(U/(\log U)^k)$.

Keep a nonexceptional pair. For each prime $x$ counted by the two
power conditions we have $x^{at}=1\bmod p$, $x^{bt}=1\bmod q$.
Discard the primes satisfying $x^{q-1}=1\bmod q^2$. This costs
$O(q)$ since there are only $q-1$ such residues and the interval
has length less than $q^2$. We retain $\gg_L m/\log m$ primes.
For each remaining prime, lifting from $q$ to $q^2$ multiplies the
order by $q$ and $q\nmid g$ since $g\mid\operatorname{lcm}(p-1,q-1)$.
Thus $f=qg$ and $f\mid qabt$, an odd number. Also
$f\le qabt < bm/L<m/100$, whereas $j>m/4-1$.
This disproves the first bound.

## 3. Actual harmonic exclusion

At these primes the polynomial $L_n F_n$ reduces up to a nonzero
factor to $H_j(Z)^x$, $H_j=\sum_{i=1}^j Z^i/i$, since $x^2>n$.
If $x$ divides $\operatorname{Res}(\Phi_d,L_nF_n)$ there is a primitive
$d$-th root $z$ with $H_j(z)=0$ in characteristic $x$.
The class $x^g\bmod d$ generates the kernel of reduction to $pq$,
which has size $q$. Frobenius then gives $H_j(z\xi)=0$ for **all**
$\xi^q=1$, because $z^{pq}$ has order $q$.

Write $j=uq+c$, $0\le c<q$, and $y=z^q$.
Collect terms by their indices modulo $q$, using representatives
$1,\ldots,q$. The $q$ characters on the $q$-th roots are independent,
so each row gives
$$
 \sum_{i=0}^{s-1}\frac{y^i}{r+qi}=0,\qquad
 s=\begin{cases}u+1&r\le c,\\u&r>c.\end{cases}
$$
Here $1\le u<q/3$ for large roots, as $m/4-1<j<m/3$ and $p<q$.
If $c\ge u+1$ take the first $u+1$ rows, otherwise take $u$ rows
after $c$. In either case the resulting square Cauchy matrix is
invertible. The row parameters are distinct, the column parameters
are distinct and the denominators lie between $1$ and $j<x$.
The constant coordinate of the kernel vector would be one, a contradiction.
This is the elementary complete-fibre obstruction, cf.
[#987](https://github.com/porarrirr/yamamura-conjecture/pull/987).

## 4. Eliminating the lift does not rescue the integer count

For the same $p,q$, choose all units $1\le x\le d$ satisfying
$x^{at}=1\bmod p$ and $x^{bt}=1\bmod q^2$. There are exactly
$abt^2\asymp m$ choices by CRT and cyclicity. Only $O(bt)$ lie
through $m$, since $m<q^2$ and the second condition allows $bt$
residues. For the others $f\mid abt$ is odd and $q\nmid f$, so $f=g$.
Also $j\ge n/d=p$ and $2abt<p$. This proves the second refutation.
A proof at or beyond this boundary must use additional information
if it attempts to discard the whole set at cost $o(m)$.

## 5. Exact control

Run `python3 Yamamura/Research/check_order_half_boundary.py` with
CPython 3.12.16. For $m=31\cdot43=1333$, $d=57319$, this scans all
155 primes in $(3m,4m)$. Exactly three pass the odd order and digit
conditions. The lift test removes 4903 and 5209 with $f=129,g=3$,
using Cauchy matrices of sizes 9 and 8 respectively. It leaves 4783
with $f=g=105$. Direct polynomial Euclidean division gives
$\gcd(H_j/Z,Z^d-1)=1$ for all three. The finite example checks the
distinction between the tests independently of the asymptotic construction.
Neither calculation determines the full discriminant squareclass.
