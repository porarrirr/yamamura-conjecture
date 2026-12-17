# Odd valuations at the top of an arbitrary odd square

Mathematical research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
[Lean](../../Yamamura/Research/TopOddOrder.lean) ·
[Integer checks](../../Yamamura/Research/check_top_odd_order.py).

Let $m$ be odd, $n=m^2$, $L_n=\operatorname{lcm}(1,\ldots,n)$ and
$F_n(X)=1+\sum_{j=1}^n X^j/j$. For $1<d\mid n$ put
$$
 R_d=\operatorname{Res}(\Phi_d,L_n F_n).
$$
These are positive integers by nonvanishing and conjugate pairing. See
[ActualBinaryResultant](../../Yamamura/Research/ActualBinaryResultant.lean)
and [the conductor product](../../Yamamura/Research/TruncatedLogConductorProduct.lean).
Write $D(B)=\{d>1:d\mid n,\ n/d\le B\}$. Define
$$
 P(B)=\{p\le n:p\text{ prime},\ v_p(R_d)\text{ odd for some } d\in D(B)\}.
$$

**Support theorem (paper candidate).** No zero hypothesis is needed for
this bound. Put $L=\log m$ and
$\ell=\log L$. Uniformly for all sufficiently large odd $m$ and integers
$1\le B\le L$,
$$
 \sum_{p\in P(B)}\log p
 \ll m\,\frac{B^{3/2}\log(2B)\ell^8}{L}.                                    \tag{1}
$$
In particular this is $o(m)$ for $B\le L^{2/3-\epsilon}$, for any fixed
$0<\epsilon<2/3$. For $B=1$ the bound is $O(m(\log\log m)^8/\log m)$.

**Consequence assuming RH and quadratic Dirichlet GRH.** In this latter
range, deleting the valuation coordinates
at every prime $\le n$ preserves **all** squareclass relations among the
$R_d$ with $d\in D(B)$. Every nonsquare product of them has odd valuations
above $n$ of total logarithmic weight at least $c m$, with $c>0$ absolute.
If the full product is square, each such product requires at least this
weight of shared odd valuations with its complement. The theorem is
pointwise in $m$, with no exceptional roots and no restriction on the
largest prime factor.

[PR #966](https://github.com/porarrirr/yamamura-conjecture/blob/2f315afb73873f83237e7e792b9e85cd86d7923a/research/strategies/large-conductor-support.md)
and [PR #970](https://github.com/porarrirr/yamamura-conjecture/blob/8836ef6a5fbf98b242929a110c00eb75a35dcfae/research/strategies/upper-frequency.md)
give stronger estimates without GRH in their large-factor settings and
count even valuations as well. Here we use odd valuations to restrict
the order independently at many primes. Sections 1–4 are unconditional.
Section 2 gives a related reciprocal-order estimate. The proof of (1)
uses its group decomposition and primewise bounds, together with a
Heilbronn sum estimate and an upper-bound sieve. The two finite arithmetic
lemmas in §3 have Lean proofs. The zero assumptions first enter in §5.
Section 6 is a separate unconditional calculation at a 136-bit degree.

## 1. From an odd valuation to a restricted order

Primes dividing $n$ cost at most $\log n$. For $p\le n$ prime to $n$ and
$d\in D(B)$, put $f=\operatorname{ord}_d(p)$ and $F=\operatorname{ord}_n(p)$.
Every prime over $p$ in $\mathbb Q(\zeta_d)$ has residue degree $f$.
Indeed the primitive roots in characteristic $p$ have Frobenius orbits of
that size and $\mathbb Z[\zeta_d]$ is the full ring of integers.
The norm formula gives $f\mid v_p(R_d)$. Thus an odd valuation forces $f$
odd. It also forces a primitive $d$-th root to be a zero of the reduction.

Take the largest $p^e\le n$ and $k=\lfloor n/p^e\rfloor<p$. Only the
terms with denominators divisible by $p^e$ survive in $L_nF_n$ modulo $p$.
After a unit scalar and Frobenius the resulting polynomial is
$\sum_{j=1}^k X^j/j$. Removing $X$ gives $f\le k-1<n/p$.
The reduction of unit groups from $n$ to $d$ has kernel of size
$\varphi(n)/\varphi(d)\le n/d$, so $F/f\le B$. In particular
$$
 pF < B n.                                                               \tag{2}
$$

Let $R=\operatorname{rad}(m)$, $W=n/R$, $k_0=\omega(m)$, and let $u$
be the product of the primes of $m$ absent from $d$. Then $u^2\mid n/d$
and $u\le\sqrt B$. For each such squarefree $u\mid R$ form the subgroup
$G_u$ of units modulo $n$ whose reduction modulo every $r\mid R$ with
$r\nmid u$ has odd order. Call those primes $r$ restricted. The prime $p$
belongs to $G_u$ since its order at every restricted prime divides $f$.
We use both (2) and membership in $G_u$ below.

## 2. A reciprocal-order estimate without GRH

For $x$ a unit modulo $n$ write $F(x)$ for its order. We show
$$
 \frac{m}{\varphi(n)}\sum_{x\in G_u}\frac1{F(x)}
       \ll \frac{2^{\omega(u)}}{\ell}
       \qquad(u\mid R,\ u\le\sqrt\ell).                                 \tag{3}
$$
This normalization uses **all** units in the denominator.

For each $r^a\parallel m$, the unit group modulo $r^{2a}$ is cyclic and
splits into factors of orders $r-1$ and $r^{2a-1}$. Hence the whole group
is a direct product of the units modulo $R$ and a cyclic group of order $W$.
Fix an allowed class $y$ modulo $R$, with order $g$, and put
$\gamma=(W,g)$, $t=g/\gamma$. As the cyclic component $z$ varies, the
order of the pair is $g\operatorname{ord}(z^g)$. The power map has fibers
of size $\gamma$ above its image. Thus
$$
 \sum_{x\mapsto y}\frac1{F(x)}
 =\frac1t\sum_{j\mid W/\gamma}\frac{\varphi(j)}j
 \le \frac{\tau(W/\gamma)}t.                                             \tag{4}
$$
Put $e=\sum_{r\ {\rm restricted}}(v_2(r-1)-1)$. Choose $y$ uniformly
among the allowed classes. Its components are independent, uniform in the
odd-order subgroups at restricted primes and unrestricted elsewhere.
The proportion of allowed classes is $2^{-k_0+\omega(u)-e}$.
Since $\varphi(n)=W\varphi(R)$, the left side of (3) is bounded by
$2^{\omega(u)}\mathbb E Z$, where
$$
 Z=\frac Rm\,2^{-e-k_0}\frac{\tau(W/\gamma)}t
 \le \min\left\{\frac1t,\ (m/R)^{-1/3},\ \frac{2^{-e}}{\tau(g)}\right\}.   \tag{5}
$$
For the first two bounds use $\tau(W)=\prod_{r^a\parallel m}2a$ and
$a\le 2^{a-1}\le r^{2(a-1)/3}$. For the last bound, if $j=v_r(\gamma)$,
$$
 (j+1)(2a-j)\le a(a+1)\le 2r^{a-1}.
$$
The second inequality follows by induction since $(a+2)/a\le3$.
Multiply over $r$, then use $\tau(g)\le\tau(\gamma)\tau(t)\le\tau(\gamma)t$.

**Many prime factors.** If $k_0\ge\ell/4$, consider $Z>4/k_0$.
Then $t<k_0$ and $2^e\tau(g)<k_0/4$. Since $\gamma\mid W$ and
$\tau(\gamma)\le\tau(g)$, the support of $\gamma$ has at most
$\log_2 k_0$ elements from $k_0$ choices and its exponents are $\le k_0$.
There are at most $\exp(O(\log^2 k_0))$ possibilities for $g=\gamma t$.
For fixed such $g$, the odd part of $r-1$ divides $g$ at no more than
$(e+1)\tau(g)\le 2^e\tau(g)<k_0/4$ restricted primes. Indeed specifying
this odd part and $v_2(r-1)\in[1,e+1]$ determines $r$.
At each remaining restricted prime the chance of order dividing $g$
is at most $1/3$, by cyclicity and odd order. There are at least $k_0/2$
of these primes for large $m$, since $\omega(u)=O(\log\ell)$.
Independence and the union bound give $\mathbb E Z\ll1/k_0$.

**Few prime factors.** Suppose $k_0<\ell/4$. By (5) we need only deal
with $m/R\le\ell^3$, $t\le\ell$ and $2^e\le\ell$. Write the prime
factors in increasing order $r_1,\ldots,r_{k_0}$. There is some $i$ with
$$
 r_i>\ell^{10}\prod_{j<i}r_j.
$$
Otherwise iterating the reverse bounds gives
$R\le\ell^{10(2^{k_0}-1)}=\exp(o(L))$, whereas $R\ge m/\ell^3$.
This $r_i$ is restricted. For any fixed integer $1\le t\le\ell$, the
local order must divide $Wt$ because $g\mid Wt$. As $W=R(m/R)^2$,
$$
 \gcd(r_i-1,Wt)\le \ell^7\prod_{j<i}r_j<r_i/\ell^3.
$$
The odd subgroup has size at least $(r_i-1)/(2\ell)$, so this event has
probability $O(1/\ell^2)$. Sum over $t\le\ell$. This proves (3).

## 3. An unconditional count with two restrictions on the order

For a fixed $u\mid R$, $u\le\sqrt B$, we will count primes $p$ that
could occur in §1 for any of the allowed $d$ giving this $u$. It is
enough to give the bound
$$
             \ll B\,2^{\omega(u)}m\,\frac{\ell^8}{L^2}.                   \tag{6}
$$
Primes dividing $n$ have already been put aside. The notation of §2
will now be used with $y=p\bmod R$ and $g=\operatorname{ord}_R(p)$.
Set
$$
 h=\gcd(F,W),\qquad Q=n/h,\qquad J=m/R.
$$
By the product decomposition of §2, $F$ is the lcm of $g$ and a divisor
of $W$. Thus $\gamma\mid h$, $F=ht$ and $F/g=h/\gamma$.

We need the second restriction
$$
 p < Q\min\left(\frac B t,\frac{2B^2\gamma^2}{h}\right).                 \tag{7}
$$
The first entry is (2). For the second, put
$g'=\operatorname{ord}_{\operatorname{rad}(d)}(p)$ and $w=f/g'$.
The Cauchy matrix calculation in §6 applies to any odd $d$ prime to $p$
with this choice of $g'$. It gives $w^2<2k\le2n/p$.
As $g'\mid g$ and $F\le B f$, this implies $pF^2<2B^2g^2n$.

**Compression.** The data $(y,h,\lfloor ph/n\rfloor)$ determine $p$ for $pF<Bn$.
More generally take two units $x_1,x_2$ with equal residues modulo $R$,
and positive exponents annihilating them modulo $n$ with the same gcd
$h$ with $W$. Let $K$ be the lcm of the exponents. Then $(K,W)=h$
and $n\mid x_1^K-x_2^K$. For distinct units and each $r\mid n$,
lifting the exponent gives $v_r(x_1-x_2)+v_r(K)\ge v_r(n)$.
Also $R\mid x_1-x_2$ and $n=RW$, so we can replace $K$ by $h$ in
the inequality. Therefore $x_1\equiv x_2\pmod Q$. At each $r$ this
argument only needs equality of the $r$-components of the residues
modulo $R$ to obtain equality modulo the $r$-part of $Q$.

The Lean theorems `compress` and `count` prove the congruence and count for
any factorization $n=RW$ with every prime of $n$ dividing $R$.
Here there are at most $B$ choices of the last entry by (2).
There are $\varphi(R)2^{-k_0+\omega(u)-e}$ allowed $y$.
Summing over $h\mid W$ costs at most
$$
 B\,2^{\omega(u)} R\,2^{-k_0-e}\tau(W)
 \le B\,2^{\omega(u)}m\,2^{-e}J^{-1/3},
$$
by the calculation in (5). We are done if $J>L^{12}$ or $2^e>L^4$.
Assume the reverse inequalities throughout. Any bound saving $L^{-4}$
against the unrestricted count of these triples is now more than sufficient.

### Small h

Put $U=\exp(L/\ell^2)$. First take $h<U$.

* Suppose every prime $r\mid R$ satisfies $r\le U^4$. For a uniform
  divisor of $W$ the events $r\mid h$ are independent, each of probability
  at least $1/2$. With $v_r^*=\log r/\log U\le4$, the probability of
  $h<U$ is at most
  $$
      \exp(1)\prod_{r\mid R}(1+\exp(-v_r^*))/2
      \le \exp(1-c\log R/\log U).
  $$
  This follows by applying Markov to the exponential of the negative
  sum of the $v_r^*$ over primes in $h$. It is $O(\exp(-c'\ell^2))$
  since $J\le L^{12}$. Sum by compression.
* Otherwise fix $r\mid R$ with $r>U^4$. It occurs just once in $m$, is
  restricted and does not divide $h$. If $t\le L^{10}$, then $g\le UL^{10}$,
  so at most $O(U^2L^{20})$ residues are possible at $r$, by summing
  the number of roots of $X^i=1$ for $i\le UL^{10}$. This is a negligible
  fraction of the $(r-1)/2^{v_2(r-1)}\ge(r-1)/(2L^4)$ allowed residues.
* For the same large $r$ and $t>L^{10}$, (7) gives $p<Q/L^9$.
  Fix $h$ and the allowed residues except at $r$. Compression gives
  at most one progression modulo $Q/r^2$. In that progression the
  condition on $p\bmod r^2$ is membership in the $(r-1)$-st roots
  of unity, since $r\nmid F$. For an interval of $N_0\le r^2$ consecutive
  positions in any progression of step coprime to $r$, the number of
  these roots is
  $$
       \frac{(r-1)N_0}{r^2}+O(r^{7/8}\log r).
  $$
  Indeed they are $x^r\bmod r^2$ for $1\le x<r$. For frequencies prime
  to $r$, use [Heath-Brown and Konyagin, Q. J. Math. 51 (2000)](https://doi.org/10.1093/qjmath/51.2.221)
  on the complete Heilbronn sum, dropping its last term. For nonzero
  multiples of $r$ the sum is $-1$. Complete the interval by Fourier
  inversion, whose normalized absolute coefficient sum is $O(\log r)$
  by summing geometric series. Here $N_0\le r^2/L^9+1$, so the result
  is $O(r/L^9)$, saving at least $L^4$ against the allowed residues.
  This handles all small $h$.

### Large h and free coordinates

For $h\ge U$ put
$$
 H=\prod_{r\parallel m,\ r\mid h}r.
$$
Then $h/H\le J^3$ since $2a-1\le3(a-1)$ for $a\ge2$. In particular
$\log H\ge L/(2\ell^2)$. Each prime of $H$ occurs just once in $Q$.
Fix $h$ and the allowed components outside $H$. The remaining candidates
lie in at most one progression of step $D=Q/H$, with $(D,H)=1$.
Let $\mathcal A$ be the product of the allowed local subgroups modulo $H$.
Its size is $H^{1-o(1)}$ uniformly: the unit factor is at least
$H2^{-\omega(H)}$, and the additional loss is at most
$2^{\omega(H)}L^4$.

We record the elementary completion bound used twice below. For a subgroup
$\mathcal B$ of the units modulo squarefree $H$, an interval of $N_0$
terms in a progression of step coprime to $H$ meets $\mathcal B$ in
$$
 \frac{N_0|\mathcal B|}{H}+O(\sqrt H\,\tau(H)\log(2H)).
$$
Indeed the indicator is an average of Dirichlet characters. At additive
frequency $j$ their complete sums are bounded by $\sqrt{H\gcd(j,H)}$
by CRT and the ordinary prime Gauss sum bound (at zero local frequency
use the trivial bound). For the nonconstant frequencies sum
$\sqrt{\gcd(j,H)}/j$ up to $H/2$, grouping by divisors of $H$.
This gives the displayed estimate after splitting off full periods.
It also applies with error $H^{1/2+o(1)}$ to sums of subgroup indicators
of absolute coefficient sum $H^{o(1)}$.

The candidates with $p<Q/L^4$ now cost at most
$|\mathcal A|/L^4+O(H^{1/2+o(1)})$ in each progression. For all others,
(7) gives
$$
        t\le L^5,\qquad \gamma\ge \exp(0.4L/\ell^2).
$$
We next show that unless a negligible set of residues occurs, $\gamma$
has sufficiently many distinct prime factors.

### A restriction on the support of γ

Put $s=\omega(\gamma)$. Consider the case $2^s<L/\ell^6$. Write the
primes of $\gamma$ as $r_1<\cdots<r_s$. There exists $i$ with
$$
 r_i>\exp(\ell^3)\prod_{j<i}r_j.
$$
Otherwise $\log\operatorname{rad}(\gamma)\le(2^s-1)\ell^3<L/\ell^3$.
But $\gamma\mid W=RJ^2$, so this contradicts the lower bound for
$\gamma$ for large $m$. The exceptional prime $r_i$ is restricted.
For fixed $\gamma,t$, the chance among allowed $y$ that the local order
divides $\gamma t$ at $r_i$ is at most
$$
 \frac{2L^4\gcd(r_i-1,\gamma t)}{r_i-1}
 \le \frac{2L^4 J^2 L^5\prod_{j<i}r_j}{r_i-1}
 \ll L^{33}\exp(-\ell^3).
$$
There are at most $\exp(O(\ell^2))$ possibilities for $\gamma,t$:
choose $O(\ell)$ primes from $k_0=O(L)$ and their exponents of size
$O(L)$, then $t\le L^5$. Thus this case saves more than $L^4$ by
compression, even if all $h\mid W$ are allowed for each exceptional $y$.

## 4. Sieving the remaining large orders

It remains to count primes with $h\ge U$, $t\le L^5$ and
$2^{\omega(\gamma)}\ge L/\ell^6$. Fix $h$ and the components outside $H$
as in §3. Let $\mathcal E\subseteq\mathcal A$ consist of the free
components for which the order $g$ of the **whole** class $y$ satisfies
$$
 \gamma=(g,W)\mid h,\qquad g/\gamma\le L^5,\qquad
 2^{\omega(\gamma)}\ge L/\ell^6.
$$
There are at most $\tau(h)L^5=H^{o(1)}$ possible $g$, since
$h\le H L^{36}$. For a fixed $g$ impose exact order by Möbius inversion
over $j\mid g$. The requirement that the whole order divide $j$ either
fails at a fixed component or gives the subgroup of $\mathcal A$ killed
by $j$. Each inversion thus has absolute coefficient sum at most
$\tau(g)=H^{o(1)}$. These estimates use only the elementary divisor
bound $\tau(v)=v^{o(1)}$ and $\log L=o(\log H)$.

Use the progression of step $D$ in $0<p<BQ$. For any positive integer
$a$ prime to $n$, imposing divisibility by $a$ leaves a progression of
$BH/a+O(1)$ terms with step $aD$ prime to $H$. By the completion bound,
the count of its terms with residue in $\mathcal E$ is
$$
             B|\mathcal E|/a+O(H^{1/2+o(1)}).
$$
Here the terms are integers, prior to testing primality.

For completeness use Selberg weights with $z=H^{1/20}$ and squarefree
indices $d\le z$ coprime to $n$. Put
$G=\sum_{j\le z,(j,n)=1}\mu^2(j)/\varphi(j)$ and define $\lambda_d$ by
$$
 \frac{\lambda_d}{d}
   =\sum_{d\mid j,\ j\le z,\ (j,n)=1}
           \frac{\mu(j/d)\mu(j)}{\varphi(j)G}.
$$
Then $\lambda_1=1$, $|\lambda_d|\le d$, and Möbius inversion and $\gcd(d,b)=\sum_{j\mid d,\ j\mid b}\varphi(j)$ give
$$
 \sum_{d,b}\frac{\lambda_d\lambda_b}{\operatorname{lcm}(d,b)}
 =\sum_j\varphi(j)\left(\sum_{j\mid d}\lambda_d/d\right)^2=1/G.
$$
For each prime above $z$ the square of the divisor sum of the weights
is one. Expanding it over the eligible integers bounds the prime count
by $B|\mathcal E|/G+O(H^{7/10+o(1)})$, including the cost of primes
up to $z$. Indeed the summed errors cost $O(z^4 H^{1/2+o(1)})$.
Grouping reciprocals by their radical shows
$$
 G\ge\sum_{j\le z,(j,n)=1}1/j\ge\frac{\varphi(n)}n\sum_{j\le z}1/j.
$$
The second inequality follows by splitting off all factors supported
on primes of $n$ in the unrestricted harmonic sum. Thus $1/G\ll
(R/\varphi(R))\ell^2/L$.

For each $h$ and each fixed choice outside $H$, the error term is
$\ll |\mathcal A| L^{-4}$, so the total of errors is harmless by the
initial count of triples. For the main term, sum $|\mathcal E|$ first
over the fixed components and then over $h$. A given allowed $y$ can
occur at most $\tau(W/\gamma)$ times. By the primewise calculation in
(5),
$$
 \frac Rm 2^{-k_0}\tau(W/\gamma)\le\frac1{\tau(\gamma)}
                      \le\frac{\ell^6}{L}.
$$
There are at most $\varphi(R)2^{-k_0+\omega(u)}$ allowed $y$. The total
main term is consequently
$$
 \ll B\frac{R}{\varphi(R)}\frac{\ell^2}{L}
       \varphi(R)2^{\omega(u)}\frac mR\frac{\ell^6}L,
$$
as asserted in (6). Finally multiply by $\log n=2L$, sum over $u$
using $\sum_{u\le\sqrt B}2^{\omega(u)}\le\sum_{u\le\sqrt B}\tau(u)
\ll\sqrt B\log(2B)$, and restore primes of $n$. This proves (1)
without a zero hypothesis.


## 5. Moving relations past the degree

Assume RH and GRH for primitive quadratic Dirichlet characters. For fixed nonnegative smooth $w$ supported in $(1/2,3)$, a principal or quadratic
character $\chi$ modulo $q$ and $X\ge1$ we use
$$
 \sum_{a\ge1}\Lambda(a)\chi(a)w(a/X)
 =\mathbf1_{\chi\ {\rm principal}} X\int w
      +O_w(\sqrt X\log(2q)).                                              \tag{8}
$$
Here $\Lambda$ is von Mangoldt's function. For the primitive inducing
character, Mellin inversion gives an integral on $\Re s=2$ of
$-L'/L(s,\chi)$ times $X^s\widehat w(s)$, where
$\widehat w(s)=\int_0^\infty w(v)v^{s-1}\,dv$. Move to $\Re s=1/4$.
The pole of zeta gives the main term. Zeros on the critical line contribute
$O_w(\sqrt X\log(2q))$ in absolute sum. For detail, in each unit interval
near height $T$ there are $O(\log(2q(2+|T|)))$ zeros with multiplicities:
take the real part of the completed logarithmic derivative at $2+iT$,
using the functional equation and Hadamard product to write the zero
terms as a sum of positive Poisson kernels. The gamma term is bounded by
Stirling and the Euler product is absolutely convergent there.
Subtracting the two completed logarithmic derivatives at $2+iT$ and
$1/4+iT$ gives the same logarithmic bound on the new line, since the
near zeros have horizontal distance at least $1/4$ and distant differences
decay quadratically. Horizontal contours can be taken at distance
$\gg1/\log(2q(2+|T|))$ from zero ordinates in successive unit intervals,
costing at most the square of that logarithm. Rapid decay of $\widehat w$
by integration by parts removes these sides and bounds the new vertical
integral. The imprimitive correction is $O_w(\log(2q))$, as the powers
of each removed prime in $(X/2,3X)$ have total weight $O(\log p)$.
See also [Assing, analytic number theory notes, Theorem 8 and p. 88](https://www.math.uni-bonn.de/people/assing/lectures/analytic_nt.pdf#page=88)
for the corresponding sharp-cutoff explicit formula.

For a positive integer $z$ put $b(z)=\prod_{v_p(z)\ {\rm odd}}p$ and
$\lambda(z)=\sum_{p>n,\ v_p(z)\ {\rm odd}}\log p$.
For a subset $S\subseteq D(B)$ put $V=\prod_{d\in S}R_d$.
Throughout $(3n/4,9n/10)$ every $R_d$ is a square unit modulo the test
prime $p$. In fact the only surviving term of the cleared polynomial
is a nonzero scalar times $X^p$, and $\Phi_d$ has constant term one
and even degree. Thus $b(V)$ has character $+1$ at all these primes.
If $V$ is nonsquare, apply (8) to the primitive quadratic character of
$b(V)$ of conductor $\le4b(V)$ and to the trivial character, using a
fixed nonzero positive-integral weight inside $(3/4,9/10)$.
The difference comes only from higher prime powers, of weight
$O(\sqrt n\log^2 n)$. Hence $\log b(V)\ge c_0m$ for some absolute
$c_0>0$ and large $m$. By (1), when $B\le L^{2/3-\epsilon}$,
$$
    V\notin\mathbb Q^{\times2}\quad\Longrightarrow\quad
        \lambda(V)\ge c_0m/2.                                            \tag{9}
$$
This is the claimed preservation of relations. If the full product is
square, the complement has the same valuation parities at every prime.

There is also an alternative that does not require first knowing whether
$V$ is square. Let $S$ be nonempty and $A=\prod_{d\in S}\Phi_d(-2)$.
Under the same hypotheses,
$$
               \max(\lambda(V),\lambda(A))\gg m.                         \tag{10}
$$
Indeed the odd-index independence argument in
[PR #979, §1](https://github.com/porarrirr/yamamura-conjecture/blob/9687be2f5e55956d17bd6287bf2e6e8751bf066e/research/strategies/odd-atom-transfer.md)
uses [Granville, Theorem 1](https://arxiv.org/pdf/1212.6306#page=2):
at the largest $d$ a characteristic odd valuation in $(2^d+1)/3$
survives in $\Phi_d(-2)$ and is absent from all smaller factors.
If $V$ is square, each prime $p$ in $(2n/5,9n/20)$ not dividing $A$
sees $A$ as a square unit. This follows by reducing $L_nF_n$ to a unit
scalar times $(X(X+2))^p$ inside the resultant. Every prime $p\le n$
dividing $A$ either divides $n$ or has $\operatorname{ord}_p(-2)=d$
for some $d\in S$, by separability. In the latter case $p=1+jd$ with
$j\le B$. Thus all these primes together cost $O((1+B^2)\log n)$,
including those at even valuations. Apply (8) to the primitive character
of $b(A)>1$ as above, allowing this extra discarded weight.
It gives $\log b(A)\gg m$ and then $\lambda(A)\gg m$.
When $V$ is nonsquare, (9) already applies. This proves (10).

Neither (9) nor (10) makes a nonempty actual product nonsquare by itself.
In particular, a large auxiliary product is compatible with trivial
actual parity. The first missing step at a prescribed residual root
is to exclude all such trivialities or cancellations with the other
conductors so that the **full** product is nonsquare.

## 6. A 136-bit degree with no large prime factor

Take
$$
 m=3^{14}5^{10}7^8=269\,266\,254\,630\,556\,640\,625,\qquad
 6\cdot2^{133}\le n=m^2<7\cdot2^{133}.
$$
There are 50 divisors $d$ with $b=n/d\le2500$. Each still contains
$3,5,7$. The test proves that the valuation parity matrix of these
50 actual resultants, **retaining only primes above $n$**, has rank 50.
It also gives rank 51 on adding the full product **before** deleting
coordinates. This is one nonresidual example. The value 2500 in this
finite test does not use the asymptotic range of (1).

### Exhaustive list of possible small-prime twists

Include $3,5,7$ directly. At $p=2$ the leading digit is 1, so each
resultant is odd. At another prime $p\le n$ of odd valuation, keep the
notation $f,F,k$ from §1. The order $g$ modulo $105$ is 1 or 3 since
the odd parts of $2,4,6$ are $1,1,3$. Thus $F$ divides
$W=3^{27}5^{19}7^{15}$ by the direct product in §2. Since $f$ is
a multiple of $g$, the quotient $F/f$ divides $F/g$. It also divides
$b$ because $\varphi(n)/\varphi(d)=b$. Define
$$
 s=\max\{b\le2500:b\mid F/g\}.
$$
We have $F/f\le s$. In particular $p<s n/F$.

Here is an additional bound to shorten the search, using the Cauchy
matrix argument of [#79](https://github.com/porarrirr/yamamura-conjecture/pull/79)
and [#167](https://github.com/porarrirr/yamamura-conjecture/pull/167).
For any odd conductor in §1 let $g'=\operatorname{ord}_{\operatorname{rad}(d)}(p)$,
$w=f/g'$ and let $\xi$ be a primitive $d$-th root where the finite
logarithm vanishes. Then $\xi^w\in\mathbb F_{p^{g'}}$: at each $r^a\parallel d$ the
order of $p^{g'}$ is $r^{\max(0,a-v_r(p^{g'}-1))}$ by lifting the exponent.
Their product is $w$, so $d\mid w(p^{g'}-1)$. The degree of $\xi$ over
$\mathbb F_{p^{g'}}$ is $w$. Group the powers by their residue classes
modulo $w$. Each row of length $l$ beginning at $i\in[1,w]$ gives
$$
 \sum_{j=0}^{l-1}\frac{(\xi^w)^j}{i+jw}=0
$$
independently by linear independence. Write $k=aw+c$ with $0\le c<w$.
We have $k\ge f+1>w$. The $c$ rows of length $a+1$ cannot number
$a+1$ or more, and the $w-c$ rows of length $a$ cannot number $a$ or
more. Otherwise $l$ rows form a nonsingular Cauchy matrix on the
nonzero vector starting with 1. All denominators lie in $[1,k]$ with
$k<p$, and the row and column parameters are separately distinct modulo
$p$. Thus $w\le 2a-1$, implying $w^2<2k$ as used in §3.
For the present example $g'=g$ and $F/f\le s$, giving
$$
                     pF^2<2(gs)^2n.                                     \tag{11}
$$

For each of the 8,960 divisors $F$ of $W$, set $z=n/F$. There are three
possible residues modulo 105, with unique lifts $t$ of order dividing
3 modulo $n$. Use 1 at 3 and 5, and lift $x=1,2,4$ at 7 by
$x^{7^{15}}\bmod 7^{16}$. Combine by CRT. Keep $g\mid F$.
Applying the congruence of §3 with exponent $F$ at both $p$ and $t$
gives $p\equiv t\bmod z$. The script scans these progressions to
$\min(sz,2(gs)^2z/F)$ inclusive. It retains only odd integers $\ge3$
passing Fermat base 2 and having exact order $F$ modulo $n$.
It scans 314,794 entries and retains 4,081 distinct integers including
$3,5,7$. No primality assumption on survivors is used. Any extra
composite only adds another test column.

### Two independent rank certificates

Use sieved primes $q$ with $jq^6\le n<(j+1)q^6$ for $j=1,2$ in increasing
order. These primes exceed 3. The reductions from §5 apply with $q^6$
in place of $q$ by iterated Frobenius. Encode negative Legendre symbols
by 1 and positive ones by 0. Discard a row containing a zero entry.

| $j$ | Columns | Rows used | Rows discarded | Last prime | Rank |
|---:|---|---:|---:|---:|---:|
| 1 | possible twists | 4,082 | 0 | 5,816,927 | 4,081 |
| 2 | 50 upper conductors and the full product | 51 | 0 | 5,377,843 | 51 |

If a nonempty product of the 50 upper classes is square after deletion,
its squarefree part consists of primes on the candidate list.
Every first-band row sees the actual product as a square unit. Full
rank on the candidate list forces that squarefree part to be one.
On second-band rows the symbol of $\Phi_d(-2)$ is that of
$\prod_{j\mid105}((-2)^{d/j}-1)$ when all factors are nonzero:
in the cyclotomic formula, division and multiplication then give
identical quadratic symbols. The extra column is $3(1+2^n)$, the symbol
for the full product. Rank 51 contradicts any nonempty upper relation
and shows that the full product is outside the upper span. The first-band
candidate list was proved exhaustive only for the upper 50, so no
above-degree conclusion about the extra column is inferred.

### Checks and scope

The independent small tests use all odd $3\le m\le101$ for (4) and the compression in §3,
giving 143,346 units and 140 sums over choices of $m,u$. They compute
29 exact integer resultants for all odd $3\le m\le25$, $1<d\mid m^2$,
$m^2/d\le49$, $\varphi(d)\le110$, and check the order restrictions away
from $m$ at every prime up to $n$, including (7) at odd valuations. This includes eight odd valuations.
The integer tests use CPython 3.12.16 and SymPy 1.14.0.

~~~sh
lake exe cache get
lake build Yamamura.Research.TopOddOrder
lake env leanchecker --verbose Yamamura.Research.TopOddOrder
python3 Yamamura/Research/check_top_odd_order.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/top-odd.json
~~~

The Lean module proves the finite congruence and counting step. The
analytic theorem, the application to resultants, and the exact integer
tests have no Lean verification here. The full conjecture remains open.
