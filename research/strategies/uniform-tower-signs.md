# A uniform second-band bound for all geometric progressions of odd roots

Paper proof candidate for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871)
and [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1).
The analytic estimates and the asymptotic conclusion below have not been formalized.

Fix any odd integer $b>1$. For **arbitrary** positive odd $c$ and integers $u\ge0$,
let $g=b^2$, $m=cb^t$, $n=m^2$, $u<t\le u+H$. Uniformly in $c,u$ one has

$$
 \#\{t:\ \nexists p,\ \operatorname{Detects}(cb^t,p)\}
       \ll_b H/\log\log H.                                            \tag{1}
$$

Section 6 also bounds the reciprocal of one plus the number of distinct witnesses on average.
In particular (1) bounds the number of [residual roots](../../Yamamura/Research/OddSquareReduction.lean).
For every successful index, [Detects.tower](../../Yamamura/Research/OddSquareCriterion.lean)
also gives nonsquareness and the symmetric group at every $(cb^tp^j)^2$, $j\ge0$.
For **each** $a\in\mathbb Q^\times$, the same bound holds for the number of $t$
with $[\operatorname{disc}(F_n)]=[a]$, uniformly also in $a$.

[The power saving of #984](https://github.com/porarrirr/yamamura-conjecture/blob/5445f8098ea357bbad0ae26e9f684bfe47e6cd24/research/strategies/geometric-band-power-saving.md)
is stronger when $\omega(c)\le H^{1/125}$. Here there is no restriction on $\omega(c)$.
We use the following two paper arguments from [#972](https://github.com/porarrirr/yamamura-conjecture/pull/972),
both at commit 5d310499fbdb2530d773b62bb494cb2cd6aeae8e:

* [E, §§4–5, logarithmic separation and phase counting](https://github.com/porarrirr/yamamura-conjecture/blob/5d310499fbdb2530d773b62bb494cb2cd6aeae8e/research/strategies/effective-towers.md).
* [I, §§1,3,6, inverse signs, subgroup discrepancy and first-band comparison](https://github.com/porarrirr/yamamura-conjecture/blob/5d310499fbdb2530d773b62bb494cb2cd6aeae8e/research/strategies/inverse-towers.md).

I gives the numerator loss $(\log\log\log H)^2$ for squareclass multiplicity
and restricts the analogous residual count to $c=1$ or a prime power.
We replace the singular primes altogether, keep small prime factors in the orders,
and condition on a short common period when almost every large prime divides $c$.
There is no estimate for the first useful numerical threshold here.

Under GRH for Dedekind zeta functions, a [separate argument](tower-power-dichotomy.md)
gives a power saving for arbitrary $c$. Sections 1–7 here are unconditional.

## 1. Two different prime pools

The positive-base supply for inactive orders uses the Mersenne
construction of [#302](https://github.com/porarrirr/yamamura-conjecture/pull/302),
[#188](https://github.com/porarrirr/yamamura-conjecture/pull/188)
and [#545](https://github.com/porarrirr/yamamura-conjecture/pull/545).
Here it replaces the singular primes in the count.

Write $R=\lfloor(\log H)^{1/10^7}\rfloor$. All estimates below are for sufficiently
large $H$ in terms of $b$. Take squarefree $1<d\le R$ whose prime factors $q$
are above a large fixed $B>3b$. Exclude $d$ if for some $q\mid d$ and
$\epsilon=\pm1$ we have $\operatorname{ord}_q(2\epsilon)\mid d/q$.
Every prime divisor $p$ of $\Phi_d(2\epsilon)$ then has
$\operatorname{ord}_p(2\epsilon)=d$. Indeed $p=2$ is impossible, a divisor
$p\mid d$ is excluded by $\Phi_{pe}(X)\equiv\Phi_e(X)^{p-1}\pmod p$
for $p\nmid e$, and otherwise separability of $X^d-1$ gives the order.
The cyclotomic values are positive, greater than 1 by the distances to the
primitive roots, and bounded above by $3^d$. Every pool prime satisfies
$p\ge d+1>B>b$, so it does not divide $g$ in the separation argument.

Call a prime factor of $d$ active if it does **not** divide $c$.
If $d\mid c$, take the pool of prime divisors of $\Phi_d(2)$. Then $2^n=1$
modulo every member. The expansion
$\Phi_d(X)=\prod_{e\mid d}(1-X^e)^{\mu(d/e)}$
gives $\Phi_d(2)\equiv 1-2\mu(d)\equiv3\bmod4$, while
$\Phi_d(2)\equiv\Phi_d(-1)=1\bmod3$ since $d>1$ is odd.
The latter evaluation follows also by substituting $-1$ in the expansion.
Hence $\Phi_d(2)\equiv7\bmod12$. The Jacobi symbol of 3 is negative,
and 2 is a square at each member by its odd order. Select once and for all
one $p$ with $(6/p)=-1$. Put $I_d(t)=1$.

If $d\nmid c$, take the prime divisors of $\Phi_d(-2)$. Each has
$\operatorname{ord}_p(2)=2d$ as $d$ is odd. No such $p$ gives $2^n=-1$
since $d\nmid n$. Write $C_i=(1+2^i)/3$ for odd $i$ and set

$$
 J_d(t)=\left(\frac{C_n}{\Phi_d(-2)}\right),\qquad I_d(t)=(1-J_d(t))/2.
$$

When $I_d=1$, choose the least member with $(3(1+2^n)/p)=-1$.
These choices exist since $3(1+2^n)=9C_n$ and $p\ge5$.
All pools are disjoint by the two different orders of 2 and oddness of $d$.
The indicator $I_{d,p}$ that $p$ is selected has period dividing
$\operatorname{lcm}_{q\mid d,\ q\nmid c}(q-1)$, with empty lcm 1.
Indeed $n\bmod d$ is identically 0 at inactive factors. In particular the
period divides $\varphi(d)$ and is at most $R$.

### Inverse signs with weaker exclusions

Write $d=rwh$ with $r$ the largest active prime, $w$ the product of the other
active primes and $h=\gcd(d,c)$. Only $d\nmid c$ is in view. For coprime $i,k$,
let $S_k(i)$ be $+1$ when $k=1$ or the least positive inverse of $i$ modulo
$k$ is $\le k/2$, and $-1$ otherwise. We need only the following dependence:

$$
 J_d(t)=\epsilon_d\prod_{e\mid w} S_{re}(n) S_e(n),
 \qquad \epsilon_d\in\{1,-1\}\text{ independent of }t.                \tag{2}
$$

In I (3) the stronger pairwise condition $q\nmid q'-1$ was imposed.
Here is why the weaker exclusion above suffices. For $e\mid wh$ the ratio
$C_{re}/C_e$ has all its prime factors of $-2$-order divisible by $r$.
Indeed a factor also dividing $C_e$ would have to be $r$ by the geometric
sum modulo that factor, whereas $r\mid C_e$ is excluded. The prime 3
does not enter since $3\nmid d$. Thus the ratio is coprime to $C_n$.
Möbius inversion writes $\Phi_d(-2)$ as the product of these ratios to
powers $\pm1$. For $h_e=\gcd(e,n)=1$ the Jacobi contribution is
$S_{re}(n)S_e(n)$ by I (2). For $h_e>1$, each $k=e/h_e,re/h_e$ is coprime to
$C_{h_e}$, again by the order exclusion. Writing
$C_{h_e k}=C_{h_e} R_k$ with $R_i=(1-(-2^{h_e})^i)/(1+2^{h_e})$,
we have $R_k\equiv k\bmod C_{h_e}$ and $R_k\equiv1\bmod4$.
I (2) gives $(R_{n/h_e}/R_k)=1$ since $\gcd(n/h_e,k)=1$.
Reciprocity gives $(C_n/R_k)=(k/C_{h_e})$. The ratio therefore contributes
$(r/C_{h_e})$, which is constant. This proves (2).

## 2. Retaining a positive fraction of the harmonic mass

Fix $\delta=10^{-3}$, $\lambda=\delta/100$ and $\eta=10^{-10}$.
Take a set $\mathcal Q$ of primes $B<q\le R^\eta$, initially all of them.
Let $D$ be their random squarefree product, selecting each independently
with probability $1/(q+1)$. Write
$$
 Z_{\mathcal Q}=\prod_{q\in\mathcal Q}(1+1/q),
 \qquad \Pr(D=d)=1/(d Z_{\mathcal Q})\quad(d\mid\prod_{q\in\mathcal Q}q).
$$
Only sets with $Z_{\mathcal Q}\asymp_b\log R$ will be used.

Suppose the probability of selecting an active prime larger than $Y$ is
at least $1/3$. Keep the outcomes having largest active prime $r>Y$,
$w\le r^\delta$, $D\le R$, satisfying §1's exclusions and
$$
  \operatorname{ord}_r(g)\ge r^{0.49},\qquad
  \sum_{q\mid D}1/q \le 10^{-3}.                                     \tag{3}
$$
The retained set $\mathcal D$ has $M=\sum_{d\in\mathcal D}1/d\gg_b \log R$.

Indeed, condition on the largest selected active prime $r>Y$.
The smaller active selections remain independent. Selecting none in
$(r^\lambda,r)$ costs a probability at least $\lambda/2$ by Mertens'
product formula, taking $B$ large enough. Among those $\le r^\lambda$,
the expected sum of logs is $\le\lambda\log r+O(1)$ by Mertens'
logarithmic estimate, independently of this restriction.
Thus $w\le r^\delta$ has conditional probability at least $\lambda/4$.
The unconditional probability of $D>R$ is $\le\eta+o(1)$ by the same
logarithmic estimate. The remaining deletions have probability tending to
zero with $B$, uniformly over $\mathcal Q$. For the reciprocal sum this
is Markov's inequality with expectation $\le\sum_{j>B}j^{-2}$.
Primes $x<q\le2x$ with $\operatorname{ord}_q(g)<q^{0.49}$ divide
$\prod_{j\le(2x)^{0.49}}(g^j-1)$ and number $O_b(x^{0.98})$ by logs.
Their reciprocal sum above $B$ is $O_b(B^{-0.02})$. Finally, for either
sign the deletion probability for §1 is at most
$$
 \sum_{q>B,\ q\ \mathrm{prime}}
     \frac{1}{q\,\operatorname{ord}_q(\pm2)}=o_{B\to\infty}(1).
$$
This follows since the simultaneous divisibility event is impossible
for unavailable or nonsquarefree orders, and otherwise bounded by the
reciprocal of the required product. The tail estimate follows by the
same dyadic argument for orders below $q^{0.49}$ and a convergent
power sum for the rest. Choose $B$ once in terms of $b$, so all
these deletions combined cost less than $\lambda/24$. This proves the mass claim.

We will also use a set $\mathcal D_0$ of orders built solely out of
inactive primes. If $Z_0=\prod_{q\in\mathcal Q,\ q\mid c}(1+1/q)$
tends to infinity, apply the preceding unconditional deletion estimates
to these selections alone. Removing $D=1$ costs $1/Z_0$.
This gives admissible $d>1$ with $M_0=\sum_{d\in\mathcal D_0}1/d\gg Z_0$.

## 3. Conditional centering at the largest active prime

Let $\mathbb E_*$ denote the uniform mean over a common period.
For $\mathcal D$ as in §2 and $Y$ sufficiently large,
$$
  \Pr_*\left(\sum_{d\in\mathcal D}I_d(t)/d < M/4\right)
          \ll_b Y^{-0.005}.                                         \tag{4}
$$
The proof uses the coset discrepancy in I §3. On a multiplicative
coset in $\mathbb F_r^\times$ of size $\ge r^{0.48}$ the normalized
interval discrepancy is $O(r^{-0.04})$. As in I this follows from the
[Heath-Brown–Konyagin bound](https://arxiv.org/pdf/1401.6611#page=10)
on additive energy and the elementary second moment for large subgroups.

Define $f$ of period 1 to be $+1$ on the first half and $-1$ on the second.
For $e\mid w$, the Chinese remainder formula gives
$$
 S_{re}(n)=f((w/e)x+\alpha_e),\quad
 x=\frac{(wn)^{-1}\bmod r}{r},\quad
 \alpha_e=\frac{(rn)^{-1}\bmod e}{e},
$$
with $\alpha_1=0$. Define $B_d(t)$ by replacing the product in (2)
with its integral over $0\le x<1$, leaving $\alpha_e,S_e(n),\epsilon_d$
as given by $t$. This depends only on $n\bmod w$.
One has $|B_d|\le 2\sum_{e\mid w,e>1}1/e<1/100$ by (3).
Indeed $f(wx)$ has mean zero on each interval of length $1/w$ starting
at a multiple of $1/w$, while the other factors have at most
$2\sum_{e\mid w,e>1}w/e$ jumps in total. Keeping this conditional integral,
instead of requiring it to tend to zero, allows small prime factors.

Consider two orders from $\mathcal D$, with $r\ge r'$. Unless
$\gcd(r-1,r'-1)>r^{0.006}$, condition $t$ modulo
$$
 T=\operatorname{lcm}_{q\mid wr'w'}(q-1).
$$
This freezes $J_{d'}, B_{d'}, B_d$ and every shift in the integrand for $d$.
Indeed the equality $r=r'$ was excluded by the gcd condition.
The varying $x$ is uniform on representatives of a multiplicative coset
divided by $r$, of size
$$
 \operatorname{ord}_r(g^T)\ge
 \frac{r^{0.49}}{ww'\gcd(r-1,r'-1)}\ge r^{0.482}.
$$
Here one may average over any sufficiently divisible common period.
There are $O(w)$ intervals of constancy by (3). The conditional mean of
$J_d-B_d$ is therefore $O(r^{-0.039})$. The mean product of the two
centered variables has the same bound.

Under weights $1/(Md)$ the probability of the largest active prime being
$r$ is $O_b(1/r)$ by §2. For independent draws with $r\ge r'$ and
$A<r\le 2A$, the mass violating the gcd condition is bounded by
$$
 \ll_b \sum_{A^{0.006}<j\le2A}
   \left(\sum_{1\le k\le2A/j}\frac1{1+kj}\right)^2
 \ll_b A^{-0.006}\log^2(2A).
$$
Summing dyadically from $Y$ upward costs $O_b(Y^{-0.005})$,
independently of the upper scale. Expanding the second moment of
$\sum_d(J_d-B_d)/(Md)$ gives this bound. Since $|B_d|<1/100$,
Chebyshev proves (4). For an interval of $H$ consecutive exponents
the same argument adds $O_b(R^2/H)$ because each product has period
at most $R^2$.

## 4. Phase counts

At each candidate prime use the phase interval $J_p=[\log_p2,\log_p3)$
and put $Z_p(t)=1_{J_p}(\{\log_p n\})/|J_p|$.
For the squareclass statement alone replace $J_p$ by $[0,\log_p2)$
if $v_p(a)$ is odd or the $p$-adic unit of $a$ is nonsquare.
As in I §6, for odd square degrees the discriminant in the first band
is a square unit up to an even power of $p$, and at a selected second-band
hit it has nonsquare unit and even valuation. Thus any selected hit
rules out the indicated class. In either version discard $t\le4R$ once
to ensure $\lfloor\log_p n\rfloor\ge1$.

For a set of orders write
$$
 A(t)=\sum_{d,p} I_{d,p}(t)/d,\qquad
 E(t)=\sum_{d,p} I_{d,p}(t)(Z_p(t)-1)/d.
$$
Here $A$ is **not** normalized. The failure event, after the deletion,
implies $A+E=0$. Let $\mathbb E$ be the mean on the full interval.
Uniformly in all the data,
$$
 \mathbb E E^2 \ll_b \mathbb E A+R^{-7}.                              \tag{5}
$$
Moreover, on each class of a common period of all the $I_{d,p}$ of
length $\le R^2$, (5) holds with both expectations taken over that class.

To see this use E §§4–5 with $Q=(2R)^{1000}$, all candidate primes
$\le3^R$ and any progression modulus $\le R^2$.
The bound on $\log p$ changes only by a fixed factor,
and $R^2\exp(Q^{500})/H=o(R^{-300})$.
The resulting graph on primes has degree at most one, and on each such
progression the mean of $(Z_p-1)(Z_{p'}-1)$ is $O_b(R^{-12})$ for distinct
nonadjacent primes. Otherwise the absolute mean is $O_b(\min(d,d'))$
since $\log p\le d\log 3$. For the unconditional second moment first fix
a class modulo the pair period $\le R^2$ in each term separately.
For the conditional version all indicators are fixed at the outset.
There are $O(R^2)$ available primes in total so nonadjacent terms cost
$O_b(R^{-8})$ in all. Including the diagonal there are at most two
exceptional partners for each $p$. Bound $I_{d,p}I_{d',p'}\le I_{d,p}$
and use $\min(d,d')/(dd')\le1/d$ to obtain (5).

## 5. The two scales

Set $Y=(\log R)^{2000}$ and $Z=\log R$.
Start with all primes of §2. If
$\sum_{q\in\mathcal Q,\ q>Y,\ q\nmid c}1/q\ge1$, then the chance
of selecting such a prime exceeds $1/3$ by independence.
Use $\mathcal D$ alone. By (4) on the interval,
$A\ge M/4$ except for proportion $O_b(1/\log R)$.
Equation (5) gives $\Pr(|E|\ge M/4)\ll_b 1/M$, as $A\le M$.
This proves (1) in this case.

Otherwise **drop all active primes above $Z$**. Their reciprocal sum is
$O(1)$, since the sum between $Z$ and $Y=Z^{2000}$ is $O(1)$ by Mertens.
Thus $Z_{\mathcal Q}\asymp_b\log R$ still. Set
$$
 W=\prod_{q\in\mathcal Q,\ q\nmid c}(1+1/q)\ll\log Z,\qquad
 Z_0=Z_{\mathcal Q}/W\gg_b(\log R)/W.
$$
Use $\mathcal D_0$ in every case, so $A\ge M_0\gg_b(\log R)/W$.
If $W$ exceeds a sufficiently large constant, also use $\mathcal D$
with the new threshold $Y'=W^{2000}$. Indeed the chance of selecting
no active prime above $Y'$ is
$\prod_{q\in\mathcal Q,\ q\nmid c,\ q\le Y'}(1+1/q)/W\ll\log(2Y')/W$,
which is $<1/2$ for such $W$. This gives $M\gg_b\log R$ and by (4)
$A\ge M/4$ outside a proportion $O_b(W^{-10})$ of period classes.
For bounded $W$ use $\mathcal D_0$ alone. In either case
$$
             \mathbb E_*(1/A)\ll_b 1/\log R.                          \tag{6}
$$

All indicators now have common period dividing
$\operatorname{lcm}(1,\ldots,\lfloor Z\rfloor)\le R^2$
by the prime number theorem. In each class, $A$ is constant and (5)
bounds the probability of $E=-A$ by $O_b(1/A)$, since $M_0$ grows.
Each class occurs with proportion at most twice its complete-period
weight for large $H$. Summing by (6) completes the proof, as
$\log R\sim10^{-7}\log\log H$ and $R/H=o(1/\log R)$.

This leaves individual missed exponents unresolved, including when
$b=3,c=1$. It gives no finite reduction of the odd-square conjecture.


## 6. Multiplicity of witnesses

In fact let $N_t$ count **distinct** primes satisfying
$\operatorname{Detects}(cb^t,p)$. It suffices even to count only the
selected hits above. Then
$$
 \sum_{u<t\le u+H}\frac{1}{1+N_t}\ll_b\frac{H}{\log\log H}.             \tag{7}
$$
A witness is counted once even if we would like to use it for many
towers. In particular the number of indices with at most $K$ witnesses
is $O_b((K+1)H/\log\log H)$, uniformly in $K\ge0$. One can forbid
any $o(\log\log H)$ primes separately at each index and still have
a witness for a proportion tending to one.

For the second-band intervals put $W=A+E$. Each selected hit contributes
$$
   1/(d|J_p|)\le C=\log 3/\log(3/2),
$$
using $p\le3^d$. Different pools are disjoint. For a positive
reference level $a$ and $W\le C N_t$,
$$
 \frac1{1+N_t}\le\frac{(a-W)^2}{a^2}+\frac{2C}{a}.
$$
Indeed $a^2\le(a-W)^2+2a C N_t$. On the first scale, where $A\ge M/4$,
take $a=A(t)$ and use (5) with $\mathbb E A\le M$. The exceptional
proportion costs $O_b(1/\log R)$ as each summand is at most one.
On the other scale take $a=A$ separately on each period class.
By (5) the mean there is $O_b(1/A)$, so (6) suffices. In both
cases restore at most $4R$ initial indices at unit cost. This proves (7).
The same reasoning counts distinct primes excluding a given squareclass,
using the interval selected for that class in §4.

[The Lean file](../../Yamamura/Research/TowerMultiplicity.lean)
proves the pointwise inequality for any list of weights indexed by a
finite set of distinct witnesses (`reciprocal`), then sums over the
indices with at most $K$ witnesses (`few_hits`). It permits variable
reference levels. The choice of primes, dependence on the arithmetic
progression, and estimates (1)–(7) are on paper.

## 7. Finite checks

Run `python3 Yamamura/Research/check_band_pools.py` (CPython 3.12.16,
standard library). For the small-parameter check, keep all squarefree
$d\le1000$ with prime factors $>3$ satisfying §1's order exclusion.
The script verifies 293 two-pool identities and 145,902 inverse signs
for odd $1\le n<2d$ with $d\nmid n$, including 10,246 with a nontrivial gcd.
Thirteen orders fail the older pairwise condition, giving 7,544 of those tests.
For $b=3$, $1\le t\le128$, retained $d\le150$ and pool primes
$p\le5000$, count all $(t,p)$ giving second-band hits with negative sign.
There are 112 hits from the $-2$ pool for $c=1$, 109 from $-2$ and 35
from $+2$ for $c=385$, and 72 from $+2$ for $c$ the product of primes
from 5 through 149. The test counts all such primes, even when multiple
members of one pool work. It does not test the asymptotic estimates.
