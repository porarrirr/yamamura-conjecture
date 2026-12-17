# A conditional power saving independent of the multiplier

Refs [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871),
[#984](https://github.com/porarrirr/yamamura-conjecture/pull/984),
[#1012](https://github.com/porarrirr/yamamura-conjecture/pull/1012).
This is a paper argument under **GRH for Dedekind zeta functions**,
including Kummer extensions. The [separate logarithmic bound](uniform-tower-signs.md)
does not use this assumption. No zero hypothesis is added to Lean.

Fix an odd integer $b>1$. Write $m_t=cb^t$, $n_t=m_t^2$, where $c$ is
**any** positive odd integer. Uniformly in $c$ and the starting integer
$u\ge0$, among $u<t\le u+H$ all but
$$
                   O_b(H^{1-1/3000})
$$
indices have $\gg_b H^{1/125}/(\log H)^3$ different primes satisfying
[Detects](../../Yamamura/Research/OddSquareCriterion.lean) at $m_t$.
The same exceptional count bounds the multiplicity of any prescribed
rational discriminant squareclass, uniformly in the class. The latter
exceptional set can depend on the class. Neither assertion eliminates
every remaining index.

The new case is a multiplier with arbitrarily many prime factors.
For restricted $\omega(c)$ the powers in both #984 and #1012 are better.
We use the following [fixed version of #984](https://github.com/porarrirr/yamamura-conjecture/blob/5445f8098ea357bbad0ae26e9f684bfe47e6cd24/research/strategies/geometric-band-power-saving.md),
cited below as G. We only need the ordinary sequence, with $g=b^2$,
$A=c^2$, $\lambda=g$, $\Lambda=10/9$ and no division of exponents.
In both cases we discard $O_b(\log H)$ initial indices to guarantee
positive band exponents.

## 1. The alternative

Put $Y=H^{0.008}$, $z=Y^{0.025}$ and set
$$
       M(c)=\sum_{\substack{z\le r\le Y\\r\ {\rm prime},\ r\nmid c}}\frac1r.
$$
Fix a sufficiently small absolute constant $\epsilon>0$, chosen in §3.
If $M(c)\ge\epsilon$ we use these missing factors to vary the signs.
If $M(c)<\epsilon$ we find primes where $2^{n_t}=1$ identically and the
second-band character is always negative. This alternative uses only
primes at fixed powers of $H$. No upper bound on $c$ occurs.

## 2. Many missing factors

Cover $[0.0002,0.008]$ by a fixed finite set of open intervals
$(0.01604\lambda',0.0161\lambda')$ with $0.012\le\lambda'\le0.5$.
Such a cover exists by compactness, since every point lies in one of
these intervals. For some $P=H^{\lambda'}$ the missing primes in
$(P^{0.01604},P^{0.0161})$ have reciprocal sum bounded below.

By [Kurlberg–Pomerance, Theorem 23](https://kurlberg.github.io/eprints/rsa.pdf#page=15)
under GRH, we may require $\operatorname{ord}_r(g)>r/\log r$ at a
cost $o_b(1)$ in this sum. Indeed the number failing up to $x$ is
$O_b(x\log\log x/(\log x)^2)$ by the theorem with $y=\log x$,
and dyadic summation over the indicated fixed powers suffices.
Partition the remaining primes into 35 disjoint sets, each carrying
reciprocal sum bounded below. Greedy partitioning works since the
maximum individual weight tends to zero.

Use products $R$ of one prime from each set. The argument of G §2
works with disjoint sets in place of equal-length subintervals.
They give a triply well-factorable indicator at level $P^{0.597}$
because $37\cdot0.0161<0.597$. For any three capacities with this
product, the sum of the integer numbers of slots of size $P^{0.0161}$
they can hold is at least 35. Disjointness makes the convolution exact.
[Maynard, Theorem 1.1](https://arxiv.org/pdf/2006.07088#page=2)
then supplies $\gg_b P/\log P$ pairs $P<p\le2P$, $R\mid p-1$,
with bounded multiplicity. Discard the primes with $r^2\mid p-1$
or $2^{(p-1)/r}=1\bmod p$ for some $r\mid R$, exactly as in G §2.
For the latter condition one can use GRH directly in
$\mathbb Q(\zeta_r,2^{1/r})$. Complete splitting costs
$O(P/(r(r-1)\log P)+P^{1/2}r^2\log P)$ per $r$ by effective
Chebotarev, with degree $r(r-1)$ and log discriminant $O(r^2\log r)$.
Summing over $r$ loses $o(P/\log P)$.

Thus G (3) holds with $R_p$ coprime to $c$. There is one further
change in the proof of G (4). At a coordinate $r_i$ let
$j_i=(r_i-1)/\operatorname{ord}_{r_i}(g)\le\log r_i$.
For the step $U$ in that proof and the lcm $l$ of the earlier
coordinate orders of $g^U$, the index increment is
$$
 \gcd(r_i-1,j_i U l)
 \le (\log r_i)\gcd\left(r_i-1,
    \varphi(S_p)\varphi(S_{p'})\prod_{j<i}(r_j-1)\right).
$$
This follows by taking the lcm with the order
$(r_i-1)/\gcd(r_i-1,j_iU)$. The fixed 70 logarithmic losses are
$P^{o(1)}$. The reverse harmonic summation of G §3 still gives
$\sum_{p,p'}[G_{p,p'}:K_{p,p'}]\le P^{2+o(1)}$.

Now G §§4–6, with the singleton exponent set and $\nu=0.0307$,
apply without further loss. The period is at most $4P^2\le4H$,
which is the only comparison needed when completing the interval
Fourier sums. In the unsigned estimate the nonresonant cost
$P^{1.2}/H$ is still $\le P^{-0.8}$. Outside
$O_b(H P^{-0.0307+o(1)})$ indices the second-band primes of
**each** sign number $\gg_b P/(\log P)^2$. For a prescribed squareclass
one may twist each sign as in G §6 to disagree locally with that class.
All these second-band values are nonzero because $R_p$ divides
the order of 2 and is coprime to $n_t$. The exponent comparisons
$0.012\cdot0.0307>1/3000$ and $0.012>1/125$ give the claims.

## 3. Few missing factors

We construct $\gg Y/(\log Y)^2$ primes $Y<p\le2Y$ such that
$$
 p\equiv7\bmod72,\quad 2\text{ is a cube modulo }p,\quad
 s=(p-1)/6\text{ is squarefree},\qquad s\mid c.                      \tag{8}
$$
The cubic condition is important. The congruence $7\bmod24$ alone
forces a factor 3 into $p-1$ which need not divide $c$.

First impose the two conditions on $p$ and require $s$ to be
divisible by a prime $r_0$ in $(Y^{0.04},Y^{0.05}]$, with no prime
divisor below $z$. The congruence gives $s\equiv1\bmod12$.
Let $F=\mathbb Q(\zeta_{72},\sqrt[3]{2})$. This Galois field has degree
72 since the real cube root generates a non-Galois cubic field,
hence does not belong to the abelian cyclotomic field. The conditions
on $p$ prescribe a single central element of its Galois group,
acting by 7 on the cyclotomic part and trivially on the splitting
field of $X^3-2$. Indeed 7 fixes $\zeta_3$, and the two fields
intersect in $\mathbb Q(\zeta_3)$ by the degrees. For $p\equiv1\bmod3$
a single cube root modulo $p$ gives complete splitting of the cubic.

For squarefree $d\le Y^{0.12}$ supported on primes in $[5,z)$, the
condition $dr_0\mid s$ prescribes identity on $\mathbb Q(\zeta_{dr_0})$.
This field and $F$ are disjoint by their disjoint finite ramification
and the discriminant bound of Minkowski. Their compositum has degree
$72\varphi(dr_0)$ and log discriminant $O(dr_0\log Y)$ by the
discriminant inequality for composita. Thus the count for each
$(r_0,d)$ is
$$
 \frac{\operatorname{Li}(2Y)-\operatorname{Li}(Y)}
 {72(r_0-1)\varphi(d)}+O(Y^{1/2}dr_0\log^2Y)
$$
by [effective Chebotarev under GRH](https://www.mathtube.org/sites/default/files/lecture-extra-files/Chebotarev_Talks%20KO.pdf#page=13).
Even this coarse remainder sums to $O(Y^{0.84}\log^2Y)$.
Apply the [linear lower sieve](https://tigerweb.towson.edu/akumchev/distributionofprimesnotes.pdf#page=107)
to pairs $(p,r_0)$ with level $Y^{0.12}$ and sieving limit $z$.
The dimension is one by the local densities $1/(r-1)$ and Mertens'
product, and the level ratio $0.12/0.025=4.8$ exceeds 2. The main
unsifted mass is $\asymp Y/\log Y$ by the sum of $1/(r_0-1)$ over
the interval. This gives $\gg Y/(\log Y)^2$ primes since one $s$
admits only boundedly many such $r_0$.

Remove squares $r^2\mid s$ with $r\ge z$ at cost $O(Y/z+\sqrt Y)$.
If a missing prime $r\nmid c$ divides a remaining $s$, write $s=rk$.
Here $z\le r\le Y$ and $M=Y/r\gg Y^{0.04}$. Indeed either $r=r_0$
or $r_0\mid k$. The numbers $k\le M$ and $6rk+1=p$ both have no
prime factors below $M^{0.01}$. The number of such $k$ is
$O(M/(\log M)^2)$ uniformly in $r$.

For detail, apply the upper sieve to $k(6rk+1)$ on $[1,M]$ using
primes $5\le l<M^{0.01}$. None is $r$ and exactly two residue classes
are excluded per prime. The density product is $\asymp1/(\log M)^2$.
The [fundamental lemma of sieve theory](https://pub.math.leidenuniv.nl/~evertsejh/Fundamental%20Lemma.pdf)
at level $M^{1/3}$ gives this upper bound, since the remainder for
each squarefree $d$ is at most $2^{\omega(d)}$ and their sum up to
that level is $O(M^{1/3}\log M)$. Equivalently one may sieve to a
smaller fixed power of $M$ if a larger level ratio is required.

Summing the loss over missing primes gives at most
$C\epsilon Y/(\log Y)^2$ with absolute $C$. Take $\epsilon$ small
compared with the preceding lower bound. This proves (8).

Since $p\equiv7\bmod8$, 2 is a square. It is also a cube and
$6\mid p-1$, so $2^s=1\bmod p$. Thus $2^{n_t}=1$ for **every** $t$.
The second-band character is $(6/p)=-1$ since $p\equiv7\bmod12$.
Use the unsigned second moment G (9) at scale $Y$ with this set of
primes. Its proof counts possible partners among all integers and
applies to any subset. The mean is $\gg_b Y/(\log Y)^3$ and the
mean square deviation is $O_b(Y^{1.9})$ since $H\ge Y^2$.
Thus only $O_b(HY^{-0.1}(\log Y)^6)$ indices can miss half the
mean, and each prime contributes weight at most one.

For the prescribed squareclass use the larger of two subsets.
Use a smooth bump inside the first band $(0,\log 2)$ if the
valuation of the prescribed class is odd or its unit part is
nonsquare, and inside the second band $(\log 2,\log 3)$ otherwise.
The local comparison in §4 of the logarithmic argument applies.
At least half the primes take the same bump and the identical
unsigned estimate works. As $0.008\cdot0.1>1/3000$, this proves
the remaining case.

The dichotomy does not give an effective last exceptional exponent.
It makes no assertion that the possible exceptional exponents of
different progressions are disjoint.

## 4. Checking the fixed signs

Run `python3 Yamamura/Research/check_band_pools.py` with CPython 3.12.16
and the standard library. Take all primes $p<10^6$ satisfying the
congruence, cube and squarefreeness conditions in (8). There are 992.
The least common multiple $c$ of their $s$ has 9,105 bits and is
coprime to 6. The test checks $2^s=1$ and $(6/p)=-1$ separately
for each prime, then counts the hits for $b=3$ and $1\le t\le128$
using integer powers. There are 4,085 pairs $(t,p)$, with 18 to 49
distinct primes per index. The multiplier was constructed from the
pool, so this checks the sign and band argument only. It does not
test the sieve lower bound or the asymptotic exceptional count.
