# Odd valuations through the degree for arbitrary odd roots

[Issue #871](https://github.com/porarrirr/yamamura-conjecture/issues/871) ·
[Finite Lean steps](../../Yamamura/Research/OddOrderSupport.lean)

## Claim and scope

Let $m$ be odd, $n=m^2$, $A=\operatorname{lcm}(1,\ldots,n)F_n$ and
$R_d=\operatorname{Res}(\Phi_d,A)$ for $1<d\mid n$. The polynomial always
has the original degree. Put $L=\log m$ and $1\le B\le L$. For all
sufficiently large $m$, without a zero hypothesis, the following is a
paper bound on the **union**:
$$
 \sum_{\substack{p\le n\text{ prime}\\
   \exists d\mid n,\ d\ge n/B,\ v_p(R_d)\text{ odd}}}\log p
 \ll \frac{m B}{L}.                                                    \tag{1}
$$
This gives $o(m)$ throughout $B=o(L)$.
There is no bound on
$\omega(m)$. At $B=1$ the estimate is $O(m/\log m)$.

Compare [#982 §§1–4](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md)
with loss $B^{3/2}\log(2B)(\log L)^8$. We use its Cauchy argument and
the mixed-modulus sieve of
[#998 §2a](https://github.com/porarrirr/yamamura-conjecture/blob/6cd241a80c37e0ab42f026aa48ebc5eeff568b1b/research/strategies/lifted-order-sieve.md).
The new steps are to change modulus before sieving, bound successive
prime factors of a random gcd by scanning the intervening primes, and
average the Cauchy restriction over a uniform divisor. Keeping a factor
$\varphi(M)/M$ in this last average pays for **all** the omitted parts.
An independent argument in
[#1001](https://github.com/porarrirr/yamamura-conjecture/blob/066066343dc120c3be7303088f26d5f67a011891/research/strategies/tame-lcm.md)
uses the lcm of the surviving orders and gives a bound with a
$(\log L)^{10}$ loss.

## 1. One order for each omitted part

Discard $p\mid m$ at total cost $\le L$. Write $m=uM$, where $u$ takes
the entire prime powers of $m$ at primes absent from $d$.
Put $N=M^2$, $b=N/d$, so $u^2 b\le B$. Write $F=\operatorname{ord}_N(p)$,
$f=\operatorname{ord}_d(p)$ and $g=\operatorname{ord}_{\operatorname{rad}(M)}(p)$.
The unramified residue degree $f$ divides $v_p(R_d)$ by taking the
cyclotomic norm, hence $f$ is odd. Since $N,d$ have the same primes,
lifting gives $f\mid F\mid bf$. In particular $F$ is odd.

For clarity, let $p^a\le n<p^{a+1}$, $k=\lfloor n/p^a\rfloor <p$.
Modulo $p$, $A$ is a unit times the $p^a$-th power of
$\sum_{i=1}^k X^i/i$. A primitive $d$-th root $\xi$ annihilates this
sum. Removing $X$ gives $f<k$. As in #982 §6, put $w=f/g$.
Lifting at each prime of $d$ shows $d\mid w(p^g-1)$, so $\xi^w$
belongs to $\mathbb F_{p^g}$ and $\xi$ has degree $w$ over this field.
Group the terms by their indices modulo $w$. Each row starting at
$i\in[1,w]$ of length $l$ annihilates the vector
$((\xi^w)^j)_{0\le j<l}$ by the coefficients $1/(i+jw)$.
There are fewer than $l$ rows of this length, by the Cauchy determinant
(all denominators are in $[1,k]$). The two possible lengths are
$\lfloor k/w\rfloor$ and one more. Hence $w\le2\lfloor k/w\rfloor-1$
and $w^2<2k$.

Thus every prime considered for the given $u$ satisfies
$$
 F\text{ odd},\qquad pF<BN,\qquad p(F/g)^2<2B^2N.                       \tag{2}
$$
Indeed $bn\le BN$ and $b^2 n\le B^2 N$. No union over $b$ is needed.
The Lean declaration `cover` verifies the change of modulus and the
first two conditions given odd $f$ and $pf<n$.

## 2. Counting primes with both cutoffs

Let $R=\operatorname{rad}(M)$, $J=M/R$, $W=N/R=RJ^2$.
The unit group modulo $N$ splits as the units modulo $R$ times a cyclic
group of order $W$. For a unit $x$, write $y=x\bmod R$, $g=\operatorname{ord}(y)$,
$\gamma=(g,W)$, $t=g/\gamma$. If $z$ is the cyclic coordinate, then
$j=\operatorname{ord}(z^g)$ and $F=gj$. For each $j\mid W/\gamma$ there
are $\gamma\varphi(j)$ choices of $z$. Odd $F$ means exactly that $y$
has odd order.

We use the following version of #998 §2a. The weight in (2) is at most
$$
 O\left(\frac{BN}{\varphi(N)}
 \sum_{x\in(\mathbb Z/N)^\times,\ F\text{ odd}}
 \frac{1}{F}\min(1,2Bg/j) + M^{1-\delta}\right)                       \tag{3}
$$
for an absolute $\delta>0$. Here are details to specify the analytic input.
Partition by all local orders modulo $r$ and $r^{2a}$, $r^a\parallel M$.
Both $F$ and $g$ are constant per class, so the integer interval ends
at $T=BN\min(1,2Bg/j)/F$. If the order at $r$ is $f_r$, specify the
largest $i\le2a$ with $x^{f_r}=1\bmod r^i$. This determines the lifted
order by LTE. Subtract the test at $i+1$ if $i<2a$, then use Möbius
inversion for exact order. The total number of terms over all classes
is $M^{o(1)}$ by the divisor bound applied to
$2^{\omega(M)}\tau(N)\prod_{r\mid M}\tau(r-1)^2$.
Each tests a subgroup $U$ modulo $Q\mid N$ of size $\le\prod f_r\le M$.

For any dilation coprime to $N$ the interval discrepancy of this test
is $O(M^{1-\beta})$ with absolute $\beta>0$. For $|U|\le M^{1/2}$
use complete periods and the trivial bound. Otherwise group nonzero
Fourier frequencies by additive conductor $D$. For $Q/D\le M^{1/4}$
the image subgroup has size $>M^{1/4}\ge D^{1/8}$. Apply
[Bourgain, remark (2) after Corollary 3](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2007.01.019.pdf#page=3)
at a primitive frequency, giving $O(|U|D^{-c})$ after restoring the
kernel, with $D>M^{1/4}$. The normalized interval coefficients have
total absolute sum $O(\log(2Q))$. For $Q/D>M^{1/4}$ those at conductor
$D$ have total $O((D/Q)\log(2D))$ by the geometric sum formula. Use
$|U|\le M$ and $\tau(Q)=M^{o(1)}$.

For class density $\rho$ among **all** residues and $(e,N)=1$ this counts
multiples of $e$ up to $T$ as $\rho T/e$ with power-saving error.
Use the Selberg square weights of #998 §2 with squarefree indices
$h\le Z=M^{\beta/10}$ coprime to $N$, $|\lambda_h|\le h$, $\lambda_1=1$.
Their main term is $\rho T/G$ with
$G=\sum_{h\le Z,(h,N)=1}\mu^2(h)/\varphi(h)\ge (\varphi(N)/N)\log Z$
by grouping reciprocals by radical and removing the primes of $N$.
The total error is $O(Z^4 M^{1-\beta+o(1)})$. Include primes up to $Z$
separately and weight by $O(\log M)$ to obtain (3).

## 3. Bounding the prime factors of the shared part of the order

Take $y$ uniformly in the odd-order subgroup modulo $R$. Its components
are independent, uniform in cyclic groups of orders
$h_r=(r-1)/2^{v_2(r-1)}$. Put $e=\sum_{r\mid R}(v_2(r-1)-1)$,
$s=\omega(\gamma)$, and $r_* = \max_{r\mid R} r$. We claim there is a
nonnegative random variable $X$ with $\mathbb E X\ll 1$ such that
$$
 \log(2\gamma r_*) \ll
  2^s(1+e+\log J+\log t+X).                                          \tag{4}
$$
It matters here that $s$ counts just primes in $\gamma$, however many
other primes occur in $R$.

Fix a trial integer $t\ge1$ without conditioning on the value of the
random order. Scan primes of $R$ in increasing order. Imagine marking
the primes of $\gamma$. After $i$ marked primes with product $P_i$
($P_0=1$), put $T_i=tJ^2P_i$. Until and **including** the next mark,
the local order must divide $T_i$ on the event that this path and $t$
are correct. Indeed it divides $g=t\gamma$, its prime factors are
smaller than the current prime $r$, and $\gamma\mid RJ^2$.
The fraction passing at $r$ is
$$
 a_r=\gcd(h_r,T_i)/h_r .
$$
This formula tests only a necessary condition. We sum over possible
paths, without assuming independence of the marks.

From a fixed prefix of marks, give each possible next mark weight equal
to the product of the $a_r$ in its segment, including the endpoint.
At most $(e+1)\tau(T_i)$ endpoints have $a_r=1$, since $h_r$ and
$v_2(r-1)$ determine $r$. Every other endpoint has $a_r\le1/2$.
If the product before a trial is $P$, the decrease is $P(1-a_r)$,
so the sum of weights at endpoints with $a_r\le 1/A$ is at most
$1/(A-1)$ for $A>1$ by telescoping (`rare_prefix`).
In particular the total outgoing weight is bounded by
$$
 1+(e+1)\tau(T_i)\le 1+(e+1)tJ^2 2^i=:K_i .
$$
Products of segment weights give the probabilities of passing all
indicated local tests for a fixed prefix, since the segments are disjoint.
Thus the sum over all prefixes of length $i$ is at most
$H_i=\prod_{l<i}K_l$.

For $x\ge0$ take $A_i=1+\exp(x)(1+t)^2(i+1)^2H_i$.
The probability of any trial at stage $i$ with $a_r\le1/A_i$ on
the true path for this $t$ is at most $H_i/(A_i-1)$: allow that
trial as an endpoint whether marked or not. This also covers the
unmarked tail. Summing over $i\ge0,t\ge1$ costs $O(\exp(-x))$.
Take $X$ to be the infimum of $x\ge0$ for which the true path has
no such bad trial. The tail bound proves the claimed expectation.
Using $x=X+1$, at every trial
$$
 r\le 1+2^{1+e}T_i A_i,\qquad
 \log r\le \log P_i+C(i+1)^2(1+e+\log J+\log t+X).
$$
At a mark, add this inequality to $\log P_i$ to bound $\log P_{i+1}$.
Division by $2^{i+1}$ and summation uses
$\sum_{i\ge0}(i+1)^2/2^{i+1}<\infty$. The same estimate at the last
trial bounds $\log r_*$. Since $\gamma\le J^2P_s$, this proves (4).

### Recovering the density of units

We strengthen (4) to
$$
 \frac{R}{\varphi(R)}\log(2\gamma r_*) \ll 2^s V^2,\qquad
 V=1+e+\log J+\log t+X .                                               \tag{4a}
$$
In fact every prime scanned at stage $i$ satisfies
$h_r/\gcd(h_r,T_i)\le A_i$ with $x=X+1$. Specifying this quotient,
the gcd and $v_2(r-1)$ determines $r$. Thus the number of primes scanned
at that stage is at most
$$
 (e+1) A_i\tau(T_i)\le \exp(C_1(i+1)^2 V).
$$
Take $C_1\ge1$ and let $b$ be the last index $0\le i\le s$ with
$\log P_i\le 2C_1(i+1)^4 V$. Index zero qualifies. At any later stage,
every scanned prime exceeds $P_i^{1/i}$ by the increasing order of
the scan. Its logarithm is at least $2C_1(i+1)^3 V$. Thus the sum
of the reciprocals of all primes scanned after stage $b$ is bounded by
an absolute constant, and so is their Euler product.

Through stage $b$ there are at most $H=\lceil(b+1)\exp(C_1(b+1)^2 V)\rceil$
primes. Their product of $r/(r-1)$ is $O(\log(2H))=O((b+1)^2 V)$:
the primes above $H$ contribute a bounded factor and the rest satisfy
the elementary Mertens upper bound. For instance,
$\sum_{r\le H}\log(r)/r\ll\log(2H)$ follows by counting prime factors
of $H!$, using $\lfloor H/r\rfloor\ge H/(2r)$. Consequently replacing
$r^{-1}$ in the Euler factors by $r^{-1-1/\log(2H)}$ changes the
product by a bounded factor, and the new product is at most
$\zeta(1+1/\log(2H))\le1+\log(2H)$.

Restart the doubling recurrence at $b$. Then
$\log P_s\ll 2^{s-b}(b+1)^4 V$, using
$\sum_{i\ge b}2^{b-i}(i+1)^2\ll (b+1)^2$.
Also $\log r_*\le\log P_s+C(s+1)^2 V$, since the final trial has
$P_i\le P_s$. This gives the same bound for $\log(2\gamma r_*)$.
Multiplying by the Euler product proves (4a) since
$(b+1)^6/2^b$ is bounded. The exponential tail above gives
$\mathbb E X^2\ll1$.

## 4. Using the second cutoff

Write $D=W/\gamma$ and $l=\log M$. Given $y$, let $j$ now be a
**uniform divisor** of $D$. We have
$$
 \mathbb E_{j\mid D}\min(1,2Bg/j)
 \ll \frac{\log(2\gamma r_*)+\log J+\log t}{l}.                        \tag{5}
$$
If $\log g\ge l/8$ the right hand side suffices trivially. Otherwise
$\log D\ge 7l/8$ since $W\ge M$. Exponents in the random divisor are
independent and uniform. Thus $\log j$ has mean $(\log D)/2$ and
variance at most
$$
 \sum_{r^c\parallel D}(c\log r)^2
 \le (\log r_*+2\log J)\log D
$$
by $D\mid RJ^2$. Chebyshev bounds the probability of $\log j< l/4$
by $O((\log r_*+2\log J)/l)$. On the complement the integrand is at
most $2B\exp(-l/8)\ll1/l$ since $B\le L$ and $M\ge m/\sqrt L$.
This is where the Cauchy restriction is needed.

Now sum (3) over $z$ first. The multiplicity divided by $F$ is
$\gamma\varphi(j)/(gj)\le1/t$. The number of allowed $y$ is
$\varphi(R)2^{-\omega(R)-e}$ and $\varphi(N)=W\varphi(R)$.
After dividing the main term by $BM$, it is at most a constant times
$$
 \mathbb E_y\left[
 \frac{\tau(D)}{J\,2^{\omega(R)+e} t}
 \mathbb E_{j\mid D}\min(1,2Bg/j)\right].
$$
We need the saving from each distinct prime in $\gamma$ **and**
some decay in $J$. For $r^a\parallel M$, its contribution to
$2^s\tau(D)/2^{\omega(R)}$ is at most $a$ if $r\nmid\gamma$,
and $2a-1$ otherwise. For $r\ge5$ these are at most
$3^{a-1}\le r^{3(a-1)/4}$. For $r=3$ the ratio
$(2a-1)/3^{3(a-1)/4}$ is bounded absolutely, and occurs only once.
Consequently $2^s\tau(D)/2^{\omega(R)}\ll J^{3/4}$. Combining
(4a) and (5) gives a bound
$$
 \ll \frac{\varphi(R)}{Rl}\mathbb E_y
 \frac{V^2}{J^{1/4}2^e t}\ll \frac{\varphi(M)}{Ml}.
$$
Here $R/\varphi(R)\ll (b+1)^2 V\ll 2^s V$ by the product estimate in §3, to handle the
$\log J+\log t$ term in (5). No independence of $X,s,t$ was used.
The error $M^{1-\delta}$ in (3) is absorbed since $M/\varphi(M)\ll\log M$.
Thus (2) costs $O(B\varphi(M)/\log M)$. Finally
$$
 \sum_{u\mid m,\ (u,m/u)=1}\varphi(m/u)
 =\prod_{r^a\parallel m}(1+\varphi(r^a))\le m.
$$
The inequality also follows from the sum over all divisors.
For the actual $u\le\sqrt B$ we have $\log M\asymp L$. This proves (1).

## 5. What this leaves for a square full product

Assume RH and quadratic Dirichlet GRH only in this section. For any
nonsquare product $V$ of the indicated upper factors, let $b(V)$ denote
the product of primes of odd valuation. All factors are positive by
conjugate pairing and nonvanishing. As in #982 §5, $\log b(V)\gg m$:
on primes in $(3n/4,9n/10)$ the reduction of $A$ is a unit times a
monomial, so every factor is a square unit. The quadratic character
of $b(V)$ therefore agrees with the principal one on this interval.
A fixed smooth nonzero nonnegative weight supported inside it gives
$n\ll m\log(4b(V))+m\log^2 n$ by the smoothed explicit formula,
including the prime powers.

Write $c_0m$ for this lower bound and $C m B/L$ for the upper bound
in (1). Take $0<\kappa\le\min(1,c_0/(2C))$. For **every**
$B\le\kappa\log m$, deleting all coordinates $p\le n$ leaves weight
at least $c_0m/2$ for every such nonsquare product. Hence deletion
preserves every squareclass relation among these upper conductors. One may also delete $p>n$ with
$p\operatorname{ord}_n(p)\le n\exp(c\sqrt L)$, $0<c<\sqrt{\log2}$,
by #998 §1. Every nonsquare subproduct still has weight $\gg m$
outside the deletion. If the full product is square, its complement
must match that support prime for prime.

The first unresolved step for #871 is excluding this sharing, including
the alternative that all the selected upper factors are squares.
The argument supplies no lower bound on the rank before deletion.
It makes no claim that the residual set is empty.

## Verification

```sh
lake build Yamamura.Research.OddOrderSupport
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/odd-check.json
```

The Lean results are the finite implications in §§1 and 3.
The analytic estimates and their application to resultants are paper
arguments. The graph records them as a candidate outside the route.
