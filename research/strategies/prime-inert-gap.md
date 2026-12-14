# Inert signs of both quadratic gap supports

Paper candidate for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870).
This is a necessary condition for **simultaneous** cancellation, not a proof
that it fails. No assumption of an existing odd valuation, mask search, or
conditional detection result from #915 is used.

## Statement

Let $q\ge5$ be prime, $q\equiv1\bmod4$, $n=q^2$, $L=\mathrm{lcm}(1,\ldots,n)$,
$A=L(1+\sum_{j=1}^n X^j/j)$. Put $K=\mathbf Q(\sqrt q)$, with nonidentity
automorphism $\sigma$, and take $\zeta_q=\zeta_n^q$. Set
$$
 a=N_{\mathbf Q(\zeta_q)/K} A(\zeta_q),\quad
 b=N_{\mathbf Q(\zeta_n)/K} A(\zeta_n),\quad
 R=N_{K/\mathbf Q}a,\quad S=N_{K/\mathbf Q}b,\quad W=RS .
$$
The conductor product puts the discriminant in the squareclass of $W$
(the multiplier is $(q/L^{(n-1)/2})^2$). **Suppose $W=T^2$, $T>0$.**
We do not assume $R,S$ separately square. Let $U=\pm T$ be the root
$1\bmod q$ (proved below). Write $\mathrm{sf}$ for the positive squarefree
kernel of a positive integer and retain the sign in $\mathrm{sf}_s$. Define
$$
 Z_0=ab,\quad Z_1=a\sigma b,\quad D_i=\mathrm{sf}(\operatorname{cont} Z_i),
 \quad M_i=\mathrm{sf}_s(UD_i),\quad
 J=\mathrm{sf}(S),\quad P_i=\mathrm{sf}(TS^i)\qquad(i=0,1).
$$
Content is the gcd of coordinates in an integral basis.
At a split prime let $x,y$ be the differences between the two depths
of $a,b$ respectively, in the same order. Then $|M_i|$ multiplies
exactly the split primes with $x+(-1)^i y\equiv2\bmod4$. The common odd
rational support of the two norms is the symmetric difference within
**each** of the three pairs $(D_i),(|M_i|),(P_i)$. These support identities
are the accounting of [#719](https://github.com/porarrirr/yamamura-conjecture/pull/719)
and [#896](https://github.com/porarrirr/yamamura-conjecture/pull/896).

The additional information here is the sign of the **individual** gap
supports at inert places and its coupling to the dyadic content:

* For $p\equiv3\bmod4$ inert in $K$, $p\nmid W$,
  $$(M_i/p)=Z_i^{(p^2-1)/4}\quad\text{in }\mathbf F_{p^2}.$$
  In particular at every odd prime having a power strictly between $n/2$
  and $n$, $(-q/p)=1$ implies $(M_0/p)=(M_1/p)=1$.
* If $3H/2<n<7H/4$ for $H$ the largest power of two below $n$ (strict Q3)
  and **$q\equiv5\bmod24$**, either both $D_i\equiv5\bmod8$, or both
  **signed** $M_i\equiv3\bmod4$. In the latter branch $|M_1|>1$
  unconditionally, and $|M_0|>1$ too if the leading ternary digit of $n$
  is 1. If that digit is 2, then $J>1$. No lower bound on $q$ is needed.
* Under the Dirichlet GRHs in §4, for $q\ge10^6$ in this Q3 class,
  **either both** $\log D_i$ **or both** $\log|M_i|$ exceed
  $0.14608q-\log q-4$. The two supports may intersect or even agree.
  These inequalities do not imply any odd valuation of $W$.

## 1. The signed root and the inert identity

Both $a,b$ are totally positive: inversion preserves each quadratic
half, and no evaluated factor vanishes by the monomial reduction at 2.
As in #896, $C_i=\operatorname{Tr}Z_i+2T>0$ and
$(Z_i+T)^2=C_iZ_i$. Remove rational squares from $C_i$ and any remaining
factor $q=(\sqrt q)^2$ in $K$. The result gives
$$
 Z_i=D_i\eta_i^2,\qquad \eta_i\in\mathcal O_K .
$$
Indeed every prime other than $q$ is unramified; the common parity
of the depths of $Z_i$ over it is that of the scalar and hence of
the minimum depth, the content valuation. At $q$, $A$ reduces to
$(L/n)X^n$, a unit on the roots, so the scalar and $Z_i$ are units.
All remaining half-depths are nonnegative. This argument uses no
hypothesis on units, narrow classes, or principality of a square ideal.

At the unique prime over $q$ both $Z_i$ reduce to $(L/n)^{(n-1)/2}=1$.
Here $\sigma$ acts trivially, so $D_iN_{K/\mathbf Q}\eta_i\equiv1\bmod q$.
Its square is $W$, proving it is the same signed root $U$ for both $i$.
At a split prime with $Z_i$-depths $u,v$ we have $v_p(T)=(u+v)/2$
and $v_p(D_i)\equiv\min(u,v)\bmod2$; their sum has parity
$|u-v|/2\bmod2$. At inert primes $v_p(T)$ equals the unique depth,
so no such prime enters $M_i$. Switching the $b$ coordinates switches
this gap bit precisely when $x,y$ are both odd. Thus, writing $\sim$
for equality of rational squareclasses,
$$
 J=\mathrm{sf}(R),\qquad J\sim D_0D_1\sim M_0M_1\sim P_0P_1,\qquad
 P_i\sim|M_0|D_i.
$$
For an odd inert $p\nmid W$, reduction gives $\eta_i^p=\sigma\eta_i$,
hence
$$
 U\equiv(D_i/p) Z_i^{(p+1)/2}\pmod p.
$$
If $p\equiv3\bmod4$, raise to $(p-1)/2$ and multiply by $(D_i/p)$.
This proves the asserted inert identity. Using $T$ instead of $U$ here
could reverse **both** signs. At an odd split $p\nmid W$, $(D_i/p)$
is the ordinary quadratic character of either component of $Z_i$.
At any $p\equiv1\bmod4$, $p\nmid W$, $(P_i/p)=W^{(p-1)/4}(S/p)^i$.

## 2. First band and the dyadic alternative

If $n/2<p^k<n$ with $p$ odd and $k\ge1$, then $p\ne q$ and
$A\equiv(L/p^k)X^{p^k}\bmod p$. Each half-product of roots is 1 by
inversion. Therefore $Z_i\equiv(L/p^k)^{(n-1)/2}$ is a rational square
unit and $R,S$ are square units too. For all such primes,
$$
 (J/p)=1,\qquad
 (q/p)=1\Rightarrow(D_i/p)=1,\qquad
 (-1/p)=1\Rightarrow(P_i/p)=1,\qquad
 (-q/p)=1\Rightarrow(M_i/p)=1 .
$$
For the last implication use the inert identity when $p\equiv3\bmod4$,
and combine $D_i,P_0$ when $p\equiv1\bmod4$. The power of 2 in this band
also gives a unit, not necessarily a dyadic square.

Assume strict Q3 and $q\equiv5,17\bmod24$. Recall the calculation of
[#790](https://github.com/porarrirr/yamamura-conjecture/pull/790).
For each stationary root $x$ put $y=x^{H/4}$. Removing $(L/H)x^H$
leaves, modulo 8,
$$
 1+2(y^{-2}-y^2)+4(y^{-3}+y^{-1}+y).
$$
Only the six multiples of $H/4$ up to $6H/4$ can contribute.
Pairing inverses gives $1+4(y^3+y^{-3}+y^4+y^{-4})$.
The lower exponent sums over the selected half occupy opposite
quadratic cosets since $(3/q)=-1$; together they sum to $-1$.
Both upper sums vanish over complete lifting fibres, also after $\sigma$.
The removed scalar has even exponent. Thus $Z_i\equiv5\bmod8\mathcal O_K$.

Since $\mathcal O_K/2$ is reduced, $\eta_i\equiv1\bmod2$, whence
$D_i\equiv1\bmod4$. If $q\equiv17\bmod24$, 2 splits and $D_i\equiv5\bmod8$
as in #896. If $q\equiv5\bmod24$, 2 is inert. Write $\eta_i=1+2v_i$.
In $\mathbf F_4$, $\sigma v_i=v_i^2$ and
$$
 v_i+v_i^2=(5-D_i)/4\bmod2,\qquad
 U\equiv1+2(v_i+v_i^2)\equiv-(2/D_i)\pmod4 .
$$
The last symbol is Jacobi. Both $D_i$ therefore have the same residue
modulo 8. If both are 1 then both signed $M_i$ are $3\bmod4$.
The mod-3 assertions follow from §3: for leading digit 1 the first
band gives both $(M_i/3)=1$; for digit 2 the signs are $(-1,+1)$.
In particular $M_1$ cannot be $-1$, even without GRH.

## 3. A full-digit formula distinguishing the two gap orientations

Let $p\equiv3\bmod4$ be inert, $(p-1)p^k\le n<p^{k+1}$.
Write $c=L/p^k$. Then $A(X)\equiv c H_p(X^{p^k})\bmod p$, where
$$
 H_p(X)=\sum_{j=1}^{p-1}X^j/j
       =X^{(p-1)/2}(1-X)B_p(X+X^{-1}).
$$
Indeed $H_p/X$ has antisymmetric coefficients, so dividing by $1-X$
gives a reciprocal monic polynomial of degree $p-3$.
Define $V=\prod_{\{x,x^{-1}\}\subset\mu_n\setminus\{1\}}B_p(x+x^{-1})$
in $\mathbf F_p$, one factor per inverse pair. Suppose $V\ne0$.
The rational layers each reduce to $q$ times a square unit by inverse
pairing and $\Phi_q(1)=\Phi_{q^2}(1)=q$; compare
[#890](https://github.com/porarrirr/yamamura-conjecture/pull/890).
Thus $W\equiv c^{n-1}q^2V^2$, $(J/p)=-1$. More precisely,
$$
                         (M_0/p)=-(V/p),\qquad (M_1/p)=(V/p).
$$

To see the orientation, take $\gamma$ to be the product of $1-x^{p^k}$
over the lower half defining $a$. The upper half defining $b$ gives
the **same** product by collecting all $q$ lifts, and
$\gamma\gamma^p=q$. Let $v_a,v_b$ be the products of $B_p$ over inverse
pairs of the respective halves after powering by $p^k$. All three
quantities are in $\mathbf F_{p^2}$, with Frobenius exchanging halves
and $N(v_a v_b)=V$. Thus
$$
 Z_0\equiv c^{(n-1)/2}\gamma^2(v_a v_b)^2,\qquad
 Z_1\equiv c^{(n-1)/2}q(v_a v_b^p)^2.
$$
Raising to $(p+1)/2$ gives $c^{(n-1)/2}qV$ and its negative
respectively, using $(q/p)=-1$ and the even scalar exponent.
The character calculation of `1 gives the claim.
At $p=3$ we always have $B_3=1$, so $V=1$.

## 4. Conditional size estimate and comparison

Suppose $q\ge10^6$. For each nontrivial signed squarefree $B$ in
the indicated column let $\chi$ be the primitive quadratic character
of $\mathbf Q(\sqrt B)$, and take the primitive quadratic $\rho$ shown:
$$
\begin{array}{c|ccc}
 B & D_i & P_i\text{ or }J & M_i\\ \hline
 \rho & (q/\cdot)&(-1/\cdot)&(-q/\cdot)
\end{array}
$$
Here nontrivial means $B\ne1$, **including** $B=-1$ in the last column.
Assume RH for zeta and GRH for $\rho,\chi$ and the primitive character
$\theta$ inducing $\rho\chi$ for the row being used. This is not an
inference from the two estimates of #252. Then
$$
                    \log|B|>0.14608q-\log q-4.
$$

Here are details of the adaptation of
[#896's explicit split-prime-power argument](https://github.com/porarrirr/yamamura-conjecture/blob/aed142f70ac2085615d8d5679435ae070a8e7f37/research/strategies/orientation-mass.md).
The three characters are distinct and nontrivial by $q\nmid B$ in the
first and third columns and positivity in the second. Their conductor
product is at most $16q^2|B|^2$: in the last column the conductors are
$4q$, $|B|$ and $4q|B|$ if $B\equiv1\bmod4$, or $4q$, $4|B|$
and $q|B|$ otherwise. This also covers $B=-1$. At odd primes the
primitive product equals the pointwise product since the odd conductor
parts are coprime. Thus $1+\rho-\chi-\theta$ vanishes at every odd
prime power in the first band by `2 (even exponents give 1 for each
character). At 2 it has magnitude at most 4. Archimedean terms cancel
because $\chi$ is even or $\rho$ is odd.

Specifically put $h=(\log2)/2$, $b=\log(n/\sqrt2)$,
$F(v)=(1-|v|/h)_+$, $I=\int F(v)e^{v/2}dv$. Use the primitive
Guinand–Weil normalization and unshifted bounds of the cited argument
([Zhao, Lemma 4, (13)](https://arxiv.org/pdf/2508.13301#page=6)):
$\widehat F\ge0$, $I<0.348$, $I/2^{1/4}>0.29216$ and for conductor
$Q$ the zero mass is at most $\log Q+0.9+2I\,\mathbf1_{Q=1}$.
For $F(v-b)+F(v+b)$ combine the four formulas with signs $+,+,-,-$
and divide by two. Its zero terms are bounded by the sum of those
unshifted masses by GRH and $|\cos(bt)|\le1$ for real ordinates.
The only possible prime term is the power of 2. Hence
$$
 0.29216q<2I\cosh(b/2)
 \le\log(16q^2|B|^2)+3.6+2I+4\sqrt2\log(2)/q ,
$$
which implies the displayed size bound. In particular the exceptional
signed value $-1$ cannot persist under these GRHs.

In [#910](https://github.com/porarrirr/yamamura-conjecture/pull/910)
the high binary row assumption $s>m$ in the maximal dyadic CM field
forces **both rational** $P_i$ to have large support; its boundary
extension for $s\ge m$ concerns the CM companion, not the $D_i$ here.
We do **not** obtain both $P_i\ne1$ in general. Instead for
$q\equiv5\bmod24$ strict Q3 the alternative of `2 gives two large
contents or two large **quadratic projected gap** supports. This
uses no CM row-order hypothesis, no comparison between orders of 2
and 3, no supply of a prescribed full-digit prime and no assumption
of a small internal overlap. The first-band identity holds for every
$q\equiv1\bmod4$; the extra forced alternative uses the dyadic class.

## 5. Exact controls, not residual roots

The [checker](../../Yamamura/Research/check_prime_inert_gap.py) uses
Python 3.12.16 and python-flint 0.9.0. Run
`python3 Yamamura/Research/check_prime_inert_gap.py` without `-O`.
Below divide $R,S,W$ by the corresponding powers of $c=L/p^k$
with exponents $q-1,n-q,n-1$ respectively. This preserves all the
stated characters. The displays are exact reductions of actual
coefficients; the interpretation as signs of kernels is **conditional**
on a square not yet rejected by the selected markers.

* $q=1\,313\,357\equiv5\bmod24$, $n=1\,724\,906\,609\,449$:
  $p=3,23$ have full digits and $V=1,14$ respectively. The triples
  are $(2,2,1),(15,14,3)$. Hence the two required $M$ signs are
  $(-,+),(+,-)$; neither absolute support can be empty since
  $\pm1$ each has constant sign across these primes. Both require
  $(J/p)=-1$. At 17 the triple $(2,13,9)$ gives both $P$ signs
  negative. At the split prime 47 the two lower and upper half-products
  after monic normalization are $(15,38;37,8)$, giving both $D$ signs
  negative. Thus all seven **absolute** squareclasses listed in `1
  would be nontrivial, i.e. $J,D_0,|M_0|$ of rank three.
* $q=1\,312\,673\equiv17\bmod24$, $n=1\,723\,110\,404\,929$:
  $V=1,15$ at $3,23$ with triples $(2,2,1),(19,22,4)$. At 677 the
  triple $(152,1,152)$ gives both $P$ signs negative. Both $D_i$ are
  $5\bmod8$ by the split dyadic calculation. Again all seven would be
  nontrivial. Both degrees have $H=2^{40}$.
* **Independently**, the normalized whole products at Band 2 are
  $38\bmod227$ ($k=5$) and $44\bmod883$ ($k=4$), respectively,
  both nonsquares. Neither example is a residual square candidate.
  In particular the two rank statements concern necessary signs
  before this independent rejection, not actually existing global
  square roots.

For the rational replay use $\operatorname{Res}(B_p,C_{(n-1)/2})=V$,
where $C_j(x+x^{-1})=\sum_{u=-j}^j x^u$. The sign is positive
since $(n-1)/2$ is even. For a leading digit $d$ use the monic
$G_d=d\sum_{j=1}^d X^{j-1}/j$ and the geometric polynomial for all
nonidentity roots. At 47 split $\Phi_q$ by its gcd with
$\sum_{u=1}^{q-1}(u/q)X^u-t$ for $t^2=q$ in the prime field, as in
[#480](https://github.com/porarrirr/yamamura-conjecture/pull/480).
Evaluate $G_d$ on each half and $\prod_{G_d(\alpha)=0}(X-\alpha^q)$
on the same halves for the upper product, using multiplicities.
The dropped $d$-powers have even exponents. Direct checks at
$q=5,29,41$ multiply the actual normalized polynomial over both
orientations in the cyclotomic quotient modulo 8 and modulo 3.

### A compatible abstract depth model for the selected signs only

For the first example take three distinct auxiliary primes $a',b',c'$
all $1\bmod q^2$, all $1$ modulo every odd first-band prime, and
$1,5,1\bmod8$, respectively. Specify their symbols at $3,23,17,47$
to be, in that order,
$$
 a':(-,-,+,+),\qquad b':(+,+,+,-),\qquad c':(-,+,-,+).
$$
The four marker primes are outside the first band, so CRT and Dirichlet's
theorem allow the choices. Give $a,b$ the following **synthetic** split
depths at $a',b',c'$ respectively:
$$
 ((3,0),(1,0)),\qquad ((1,1),(0,0)),\qquad ((2,0),(0,0)).
$$
Then $S=a'$, $T=U=(a')^2b'c'$ and, in squareclasses,
$$
 J=a',\quad (D_0,D_1)=(b',a'b'),\quad
 (M_0,M_1)=(c',a'c'),\quad (P_0,P_1)=(b'c',a'b'c').
$$
These meet the displayed first-band, dyadic and four selected character
conditions while all rational total depths are even. This does not
match all local units, the independent Band-2 obstruction, or the
harmonic coefficients. The next unresolved step is to exclude such
jointly compatible supports **using the actual norms at every residual
root**, not to find more signs conditional on their existence.
