# A degree obstruction to interpolating the square root at the leading harmonic terms

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
node `odd-prime-witness`. Paper argument for a failed route.

[Multilinear band interpolation](https://github.com/porarrirr/yamamura-conjecture/blob/6459dc3bf962c5d6269a9a1c1fbf554ac56fbdcd/research/strategies/multilinear-harmonic-bands.md)
uses leading terms to gain divisibility in combination with a common
ideal divisor. One might try instead to use the *hypothetical rational
square root itself* as an extra variable. We rule out the auxiliary
claim that a single form on that cover can obtain enough divisibility
from its ordinary Taylor orders at the leading terms to exceed its
full denominator scale. This applies even with an independent choice
of square-root sign at every prime.

## 1. Setup and bound

Take an odd prime $q$, $n=q^2$, $d=(n-1)/2$, $L=\operatorname{lcm}(1,\ldots,n)$,
and a primitive $n$th root $Z$. In coordinates indexed by $0,\ldots,n-1$
write $e_j$ for the basis vector at $j\bmod n$. Set
$$
 z_i(x)=\sum_{j=0}^{n-1}x_j Z^{ij},\qquad W(x)=\prod_{i=1}^{n-1}z_i(x),\qquad
 A=L\left(e_0+\sum_{j=1}^n e_j/j\right).
$$
Thus $W(A)$ is the product of the two integral harmonic norms.
The square hypothesis gives a rational point $(A,T)$ on $T^2=W(x)$.
Give $T$ weight $d$ and the $x_j$ weight 1.

For each prime $p\le n$ take the largest $k=p^a\le n$ and put
$$
 m=\lfloor n/k\rfloor,\qquad v_k=\sum_{b=1}^m e_{bk}/b.
$$
Then $k>q$ since $k^2\ge kp>n$, so $m<q$. The term $k=n$ occurs
for $p=q$ and has $v_n=e_0$. Always
$A\equiv (L/k)v_k\pmod p$ over $\mathbb Z_{(p)}$.
Each $W(v_k)$ is nonzero in characteristic zero. For $k=n$ it is 1.
Otherwise $q\nmid k$, and $f_m(X)=\sum_{b=1}^m X^b/b$ divided by $X$
has degree $m-1<q-1$, less than the degree of every nontrivial
$n$th root over $\mathbb Q$.

Let $P(x)+TQ(x)$ be a nonzero weighted homogeneous form of degree $D$,
in reduced form modulo $T^2-W$, over $\mathbb C$. For each $k$ independently
choose either lift of $v_k$ to the cover. Let $M_k$ denote ordinary
vanishing order of the form on the cover there, computed by expanding
the chosen square root in the local coordinates $x-v_k$.

**Theorem.** With $k$ ranging over the maximal prime powers above,
$$
 \sum_k M_k\log k\le D\log L.                                      \tag{1}
$$
If $Q\ne0$, suppose in addition that $P$ is divisible by
$H_S=\prod_{i\in S} z_i$, for some $S\subseteq\{1,\ldots,n-1\}$
of size $s\le d$. If $P\ne0$, we allow all sizes $s\le 2d$. Taking $S=\varnothing$ is always possible.
Uniformly over all such forms, subsets, degrees and choices of lifts,
$$
 \sum_k M_k\log k
 \le (D-s/2)\log L-\left(\tfrac18-o(1)\right)n^2
 \qquad(q\to\infty).                                               \tag{2}
$$
For $Q=0$ equality in (1) is possible, for example $P=x_1^D$.
The extra term $s/2$ in (2) accounts for the cost of forcing a
common ideal divisor of the two summands. Section 6 gives a
necessary size condition on the overlap of complementary products
for this divisor to compensate the loss.

Here $D\log L$ is the logarithm of the scaling factor under
$(x,T)\mapsto(Lx,L^d T)$. Even a credit of $M_k\log k$ per prime
cannot beat that scale. Ordinary congruence modulo $p$ generally
credits only $M_k\log p$. For example, at odd $p$ with $W(v_k)$ a
$p$-adic unit and $T^2=W(A)$, the point $(k/L)A$ and square root
$(k/L)^d T$ reduce to one of the two branches by Hensel lifting at
$v_k$. For a form with integral coefficients its Taylor series on
this branch has integral $p$-adic coefficients, giving divisibility
by $p^{M_k}$. The bound makes no prediction of exact valuations,
nor does it assume this lifting argument works at singular reductions
or at 2. It is a bound on the characteristic-zero orders themselves.

## 2. Binary sections of the harmonic product

For distinct maximal powers $k,h$ the vectors $v_k,v_h$ are
independent, by the distinct first supported indices if both are
less than $n$, and by the separate coordinate $0$ for $v_n$.
Put $l=\lfloor n/h\rfloor$. On the joining line write
$$
 G(X,Y)=W(Xv_k+Yv_h)
 =\prod_{i=1}^{n-1}\left(X f_m(Z^{ki})+Y f_l(Z^{hi})\right).
$$
The two endpoints are off its zero set. We claim $G$ is never a
square over $\mathbb C$. In fact, unless $m=l=1$ and $k\equiv h\pmod q$,
all $n-q$ factors for $q\nmid i$ give simple roots.

To prove this, consider
$\lambda=f_m(Z^k)/f_l(Z^h)$. The factors for $q\nmid i$ correspond to
its Galois conjugates. The other factors have their roots in
$\mathbb Q(Z^q)$. We show $\lambda$ has trivial stabilizer in
$(\mathbb Z/n)^\times$ outside the stated exception. This also rules
out equality with a lower root, since $[\mathbb Q(Z):\mathbb Q(Z^q)]=q$.

We will use that a cyclic coefficient array of length $n$ mapping
to zero modulo $\Phi_n=1+X^q+\cdots+X^{(q-1)q}$ is constant on
each class of indices modulo $q$. This follows by multiplying
$\Phi_n$ by a polynomial of degree $<q$, and works over any field.
In particular an equality between two sums of powers of $Z$ with
distinct exponents modulo $q$ *within each sum* forces coefficientwise
equality in the cyclic arrays. At most two entries in each class
can be nonzero in the difference, and $q>2$. We may also use this
after clearing denominators and reducing modulo a prime, since an
integral identity at $Z$ gives divisibility by the monic $\Phi_n$.

Exchange $k,h$ to arrange $m\ge l$ and suppose $u$ fixes $\lambda$.

* If $m=l=1$, then $\lambda=Z^{k-h}$. This has trivial stabilizer
  unless $q\mid k-h$.
* If $m\ge2$ and $l=1$, compare the sums for $\lambda$ and its
  translate directly over $\mathbb Q$. The exponents $bk-h$ for
  $1\le b\le m$ are distinct modulo $q$ since $k<n$. Their coefficients
  $1/b$ are distinct. Hence $u(bk-h)\equiv bk-h\pmod n$ for every $b$.
  Subtracting consecutive equations gives $u=1$. This includes $h=n$.
* If $l\ge2$, take a prime $\ell$ with $m/2<\ell\le m$ by Bertrand's
  postulate. Multiply $f_m$ by $\ell$ before reduction modulo $\ell$,
  so only its term of index $\ell$ survives. If $\ell>l$, the
  cross-multiplied identity becomes
  $$
     \sum_{b=1}^l Z^{uk\ell+hb}/b
        =\sum_{b=1}^l Z^{k\ell+uhb}/b
        \quad\text{in }\mathbb F_\ell[Z]/(\Phi_n).
  $$
  The same coefficient argument and subtraction now give $u=1$
  since $h$ is a unit modulo $n$. If $\ell\le l$, multiply both sums
  by $\ell$ before reduction. Comparing the resulting monomials gives
  $n\mid(u-1)(k-h)$ since $\ell<q$. Thus either $u=1$ or
  $u\equiv1\pmod q$. In the latter case, if $u\ne1$, it generates
  the subgroup fixing $\mathbb Q(Z^q)$ and $\lambda\in\mathbb Q(Z^q)$.
  Compare $f_m(Z^k)=\lambda f_l(Z^h)$ in the basis
  $1,Z,\ldots,Z^{q-1}$ over that field. There are $m$ and $l$
  nonzero coordinates respectively, hence $m=l$. Also $u\ne1$
  forces $k\equiv h\pmod q$. Thus equal indices correspond, so
  $\lambda=Z^{b(k-h)}$ for every $b\le m$. Indices 1 and 2 give
  $k=h$, impossible.

In the exception $m=l=1$, $q\mid k-h$, the ratio has order $q$.
Taking the product over all indices including 0 and then removing
index 0 gives
$$
                  G=(X^q+Y^q)^q/(X+Y).                            \tag{3}
$$
The scalar is 1 since $\prod_{i=0}^{n-1}Z^{hi}=1$ for odd $n$.
The $q-1$ roots other than $X=-Y$ have odd multiplicity $q$.
This proves the claim also in the exception.

## 3. A multiplicity bound on a binary double cover

Let $G$ be any nonsquare binary form of degree $2d$ nonzero at
$[1:0],[0:1]$. Write $g$ for its number of distinct projective roots.
Let $G=UV$ with $\deg U=s$. For a nonzero binary form $UR+TQ$
of weighted degree $E$ on $T^2=G$, let $b_0,b_1$ be its orders at the
two chosen endpoint lifts. Then
$$
 b_0+b_1\le 2E-s,\qquad
 b_0+b_1\le 2E-s-(d-g)\quad\text{if } E\ge\max(s,d).                    \tag{4}
$$
Indeed the norm, divided by $U$, is $N=UR^2-VQ^2$.
It is nonzero, has degree $2E-s$, and its endpoint orders dominate
the chosen orders since $U$ is a unit there.

For the stronger bound assume $E\ge\max(s,d)$. If $Q=0$, then $b_0+b_1\le E-s$
by considering $R$. If $R=0$, the sum is at most $E-d$ by considering
$Q$. Otherwise divide out $\gcd(R,Q)$. Removing degree $c$ decreases
the endpoint sum by at most $c$ and decreases $2E$ by $2c$, and the
remaining form still has weighted degree at least $\max(s,d)$. Retain the
same notation for the primitive pair.

We use a binary polynomial degree estimate. If three pairwise coprime
forms $B_1,B_2,B_3$ of the same positive degree $t$ satisfy
$B_1-B_2=B_3$, then $t$ is at most the number of distinct projective
roots of $B_1 B_2 B_3$ minus 2. Indeed the Jacobian
$(B_1)_X(B_2)_Y-(B_1)_Y(B_2)_X$ has degree $2t-2$ and is nonzero
by Euler's identity and nonconstancy of $B_1/B_2$ in characteristic
zero. It is unchanged up to sign by taking any two of the three forms.
At a root of multiplicity $a$ of one of them the Jacobian is divisible
by the corresponding linear factor to power $a-1$. Summing gives
the estimate.

Apply this to $UR^2,VQ^2,N$ after dividing all three by their gcd $C$.
They become pairwise coprime, and their common degree is positive
since $UR^2/(VQ^2)$ constant would make $G$ a square. By primitivity
of $R,Q$, $C$ is nonzero at the endpoints. Write
$N=X^aY^b N_0$ where $N_0$ is nonzero at both endpoints, so $C\mid N_0$.
The roots after division come from $G,R,Q$, the two endpoints and
$N_0/C$. Thus
$$
 2E-s-\deg C\ \le\ g+(E-s)+(E-d)+\deg N_0-\deg C .
$$
Hence $\deg N_0\ge d-g$ and $b_0+b_1\le a+b=2E-s-\deg N_0$,
as required.

## 4. Returning to the full cover

Use $S$ as in (2) when $Q\ne0$, and $S=\varnothing$ otherwise.
Extend $v_k,v_h$ to a basis of coefficient space, with coordinates
$X,Y$ along their span and transverse coordinates $w$. Expand $P,Q$
in $w$. Take the least total transverse degree $u$ occurring in
either and a monomial $w^\beta$ of this degree with nonzero pair of
coefficients $P_\beta,Q_\beta$. Write $U=H_S(Xv_k+Yv_h)$.
Since $U$ is nonzero at both endpoints, the least transverse degree
of $P=H_S R$ equals that of $R$ when $P\ne0$, and
$P_\beta=U R_\beta$. Thus the binary form
$P_\beta+TQ_\beta$ on the section has degree $E=D-u$ and the
factorization in §3. It cannot vanish identically since $G$ is nonsquare. In either endpoint chart
the coefficient of $w^\beta$ in the expansion on the full cover
is exactly this form on the chosen local branch. All contributions
from higher transverse terms of the square root multiply lower
coefficients of $Q$, which vanish. The order at the lifted vector
agrees with the order in the projective chart by homogeneity.

Hence $M_k+M_h\le 2u+b_0+b_1\le2D-s$. If $Q\ne0$ in the full form,
then $u\le D-d$ and $E\ge d$, even when $Q_\beta=0$. If $P\ne0$, then
$u\le D-s$ from the factorization, so $E\ge s$ as well. If $P=0$
we already required $s\le d$.
Thus (3) and the second inequality of (4) give
$$
 M_k+M_h\le 2D-s-(d-q)
 \quad\text{if }Q\ne0,\quad k,h>n/2,\quad q\mid k-h.              \tag{5}
$$

## 5. Summation and exact checks

Write $c_k=D-s/2-M_k$. The pairwise sums $c_k+c_h$ are nonnegative,
so any nonnegative weighted sum is nonnegative if no one weight
exceeds half the total. Indeed if some $c_k<0$, every other entry
is at least $-c_k$. The weights $\log k$ satisfy this condition:
$L\ge n(n-1)(n-2)/2>n^2$ for $n\ge9$ by taking the lcm of the
last three integers. This proves (1).

For (2), pair the primes in $(n/2,n]$ within their classes modulo
$q$, leaving at most $q-1$ unmatched. There are
$(1/4+o(1))n/\log n$ pairs by the prime number theorem. Allocate
weight $\log(n/2)$ to each member of each pair. The remaining weights
have total $(1/2+o(1))n$ by $\log L\sim n$, and each is at most
$\log n$, so their contribution to the weighted sum of the $c_k$
is nonnegative for large $q$. Now (5) on the pairs gives (2).

An independent check of the binary-section claim uses Python 3.12.16
and the standard library. From the repository root run
`python3 Yamamura/Research/check_band_vertex_pairs.py`.
All unordered pairs of maximal powers were checked for every odd
prime $q\le19$, comparing the upper ratio to all its conjugates and
all lower ratios in the exact cyclotomic quotient.

| $q$ | maximal powers | pairs | pairs including $k=n$ or $h=n$ | pairs as in (3) |
|---:|---:|---:|---:|---:|
| 3 | 4 | 6 | 3 | 1 |
| 5 | 9 | 36 | 8 | 1 |
| 7 | 15 | 105 | 14 | 3 |
| 11 | 30 | 435 | 29 | 5 |
| 13 | 39 | 741 | 38 | 9 |
| 17 | 61 | 1830 | 60 | 14 |
| 19 | 72 | 2556 | 71 | 25 |

## 6. How much additional common divisibility is needed?

Suppose $W(A)=T^2$, $Q\ne0$, and take $K=\mathbb Q(Z)$.
Since $W(A)\equiv(L/n)^{2d}\not\equiv0\pmod q$, the factors and
$T$ are nonzero. Use integral coefficients in $K$ and an integral factorization $P=H_S R$.
For an integral ideal $I$ write
$h(I)=\log\mathcal N I/[K:\mathbb Q]$, using the same notation
for a nonzero principal generator. Put
$$
 I_S=(H_S(A),T),\qquad
 B_S=h\big((H_S(A),H_{S^c}(A))\big).
$$
The value of $P+TQ$ at the putative point belongs to $I_S$. At
every prime ideal, if $a,b$ are the valuations of the two complementary
products, the identity
$\min(a,(a+b)/2)=(a+\min(a,b))/2$ gives
$$
 h(I_S)=\tfrac12 h(H_S(A))+\tfrac12 B_S.
$$
Each conjugate of $z_i(A)$ has absolute value at most
$L(1+\sum_{j=1}^n1/j)$ by the triangle inequality. Therefore even
if we credit the full $h(I_S)$ in addition to all the Taylor orders,
(2) gives
$$
 \sum_k M_k\log k+h(I_S)\le
 D\log L+\tfrac12 B_S-\left(\tfrac18-o(1)\right)n^2 .
$$
Thus to reach the scale $D\log L$ with these credits one needs
$B_S\ge(1/4-o(1))n^2$. This bookkeeping gives the method the benefit
of both contributions even at primes where they need not be additive.

As a benchmark, suppose that at every prime ideal at most two of the
$N=n-1$ values $z_i(A)$ have positive valuation. For a uniformly
chosen subset of size $s$, an ideal contributes to $B_S$ only when
two such positions exist and are separated, an event of probability
$2s(N-s)/(N(N-1))$. The smaller valuation is at most that of $T$.
Consequently
$$
 \mathbb E B_S\le \frac{2s(N-s)}{N(N-1)}\log |T|
              \le (1/4+o(1))n^2 .
$$
This is an average bound under the stated support hypothesis. It
does not bound the best adapted choice of $S$, or cover more than
two contacts. Gains from selected tangent directions, further
ideal divisors, or unusually small archimedean values also remain
possible. The actual simultaneous parity cancellation required for
a square remains unresolved.
