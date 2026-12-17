# Keeping the prime scale large when the multiplier is unrestricted

Mathematical research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871#issuecomment-7801756765).
This is a paper candidate. We use the notation, Fourier normalization and
finite bounds in [the period argument](geometric-full-period.md), denoted
by F below. We also use a prime supply statement from
[the dichotomy in #1013](https://github.com/porarrirr/yamamura-conjecture/blob/c82215a26d5e9a8254d7b5a1b8df79d1c2917399/research/strategies/tower-power-dichotomy.md),
denoted by D. All references to D use that revision.

## 1. Claim, inputs and scales

Fix an odd integer $b>1$. For every positive odd **unrestricted** $c$,
every integer $u\ge0$ and every sufficiently large integer $H$, put
$m_t=cb^t$, $n_t=m_t^2$, $u<t\le u+H$. Subject to the inputs below,

* all but $O_b(H^{89/90})$ indices have $\gg_b H^{1/90}$ different primes
  satisfying [Detects](../../Yamamura/Research/OddSquareCriterion.lean),
  hence giving the nonsquare and symmetric-group conclusions at $m_t$
  and along their respective towers,
* the number of indices in any one prescribed rational discriminant
  squareclass is $O_b(H^{89/90})$, with a uniform constant.

This improves the exponent $1-1/3000$ in D for the unrestricted case.
F §1 retains the stronger exponent $4/5+\epsilon$ with its restriction
on $\omega(c)$. The new point here is to vary the **number of factors**
in a triply well-factorable weight. This keeps the prime scale above
$H^{0.47}$ in the variable-sign case. We work with one period per prime
and bound the multiplicities of $\varphi(p-1)$ directly.

Besides the Weil bound in F §2, the inputs are
[Maynard, Theorem 1.1](https://arxiv.org/pdf/2006.07088#page=2),
[Kurlberg–Pomerance, Theorems 2(3) and 23](https://arxiv.org/pdf/math/0405120)
under GRH including Kummer fields, and the following precise statement
from D §3, equation (8), whose sieve and effective Chebotarev argument
under Dedekind GRH remains a paper input. For a sufficiently small
fixed $\epsilon_0>0$ put
$$
 Y=H^{1/90}(\log H)^6,\quad z=Y^{1/40},\quad
 M=\sum_{z\le r\le Y,\ r\text{ prime},\ r\nmid c}1/r.
$$
If $M<\epsilon_0$, there are $\gg Y/(\log Y)^2$ primes $Y<p\le2Y$
with $p\equiv7\pmod{72}$, 2 a cube modulo $p$ and $(p-1)/6$
squarefree and dividing $c$. D's proof of (8) is in the variable $Y$
alone, with $z=Y^{1/40}$. Its choice of $Y$ in terms of $H$ for the
other case is not required here. No Poisson–Dirichlet input is needed
in this supplement.

## 2. Fixed signs and the unsigned moment

For $X=Y$ or $H^{0.47}<X\le H^{1/2}$ and any set of $N$ primes
in $(X,2X]$, use the weights in F §6 with a fixed bump inside either
$(0,\log 2)$ or $(\log 2,\log 3)$. On an interval $I$ of at most $H$
consecutive indices the mean parameter is $\mu\asymp N/\log X$ and
$$
 \frac1H\sum_{t\in I}\left|\sum_p w_p(t)-\mu\right|^2\ll_b N\log H. \tag{8}
$$
For each $1\le |h|\le X^{1/10}$ the frequencies
$h\log(b^2)/\log p$ are monotone with gaps $\gg_b 1/(X\log^2 X)$
on the real line. Their total range is $O_b(1+|h|/\log^2 X)$.
Consequently any arc of length $1/H$ has occupancy
$O_b(1+|h|/\log^2 X)$ after reduction modulo one. Apply F (3)
and sum the normalized $L^2$ norms over $h$. The sum of
$$
 \frac1{\log X}(1+|h|/\log X)^{-A}(1+|h|/\log^2 X)^{1/2}
$$
is bounded for $A\ge 4$. Increase $A$ so the omitted tail is
$O(X^{-2})$ per prime. This proves (8). We may always discard the
first $O_b(\log H)$ positive indices to ensure positive band exponents.

If $M<\epsilon_0$ use the input in §1. These primes have 2 a square
and a cube, whence $2^{(p-1)/6}=1\bmod p$. Thus $2^{n_t}=1\bmod p$
and $(6/p)=-1$ identically. In the second band each active prime is
a detector. For a target squarefree integer representative $a\ne0$,
use the first band if $p\mid a$ or $(a/p)=-1$, and the second band
otherwise. In the first band the cleared polynomial reduces to a nonzero
scalar times $X^{p^e}$, so the full product $V_{n_t}$ is a square unit
modulo $p$. In the second it is a nonsquare unit by F §6.
Either choice excludes the target at positive weight. Retain the larger
of these two sets, so $N\gg Y/(\log Y)^2$ in both applications.
Equation (8) bounds the number of indices with weight below $\mu/2$
by $O_b(H(\log H)^3/N)\ll_b H^{89/90}$. Also $\mu\gg_b H^{1/90}$.

## 3. A variable number of missing factors

Suppose $M\ge\epsilon_0$. All exponents $x=\log r/\log H$ in this
sum belong to $[1/3600,0.0112]$ for large $H$. For each point $x$ put
$$
 a=\lfloor0.298/x\rfloor-2,\qquad \lambda=(a+2)x/0.598 .
$$
Then $24\le a\le1070$, $0.47<\lambda<1/2$ and
$a x/\lambda=0.598a/(a+2)\ge0.552$. Thus an open neighbourhood
of $x$ consists of $y$ satisfying, with this same $a,\lambda$,
$$
                 0.551<ay/\lambda,\qquad (a+2)y/\lambda<0.599 .           \tag{9}
$$
Take a fixed finite subcover. In one neighbourhood the missing primes
have reciprocal mass bounded below. Set $P=H^\lambda$ and partition
these primes into $a$ disjoint groups, each still of mass bounded below.
This is possible by greedily accumulating equal small positive amounts
because $a$ is bounded and each prime contributes at most $1/z$.

Let $R$ run through products of one prime in each group. They are
squarefree with $R>P^{0.551}$, and their indicator is triply
well-factorable at level $P^{0.599}$. In fact each prime is at most
$P^w$ with $w=0.599/(a+2)$. For three capacities $Q_i\ge1$ of
product $P^{0.599}$ the sum of $\lfloor\log_P Q_i/w\rfloor$ is at
least $a$. Assign the groups accordingly. Their three product
indicators convolve to the desired indicator by unique factorization,
using the unit mass at 1 for an empty allocation.
Maynard's theorem at $P$ and $2P$, with residue 1, gives
$\gg_b P/\log P$ pairs $(p,R)$ with $P<p\le 2P$, $R\mid p-1$,
since $\sum_R 1/\varphi(R)\gg 1$. The multiplicity per prime is bounded
by an absolute constant since every selected factor is at least $z$.

Discard primes with any $r^2\mid p-1$ for $r\mid R$, at cost
$O(P/z)$. Fix $\eta=10^{-4}$. By Kurlberg–Pomerance we may require
$$
 \operatorname{ord}^*(b^2,p-1)>P^{1-\eta},\qquad
 \operatorname{ord}_p(2)\ge p/\log(2P)
$$
at cost $o_b(P/\log P)$, using Theorem 23 up to $2P$ with
$y=\log(2P)$. Each $r\mid R$ exceeds $\log(2P)$, so $R$ divides the
order of 2. Keep one $R$ for each remaining prime. We have
$(R,bc)=1$ and $(R,k)=1$, $k=(p-1)/R$.

## 4. A period of low multiplicity

Put $T_p=\varphi(p-1)$. Discard $o(P/\log P)$ more primes so
that each period occurs at most $P^{o(1)}$ times. Here are the details.
For $B=(\log P)^{1/5}$ remove all integers $n\le2P$ with
$\Omega(n)>B$ or with a prime $l\mid n$ having $\Omega(l-1)>B$,
where $\Omega$ counts prime factors with multiplicity. The Euler product
and Mertens' estimate give
$$
 \sum_{m\le2P}\frac{(3/2)^{\Omega(m)}}m
 \le\prod_{l\le2P,\ l\text{ prime}}(1-3/(2l))^{-1}
 \ll(\log P)^{3/2}.
$$
Counting multiples of the bad $l$ and bounding the first bad set by
the same sum gives total loss $O(P(2/3)^B(\log P)^{3/2})$.
For a surviving $n=p-1$, $T=\varphi(n)$ has
$\Omega(T)\le B+B^2$. To recover $n$ from $T$, specify the number
$j\le B$ of its distinct prime factors and allocate the prime factors of
$T$ to $2j$ labelled slots, two for each $l^e\Vert n$, representing
$l-1$ and $l^{e-1}$. These products determine $l,e$, even at $l=2$.
There are at most $B(2B)^{B+B^2}=P^{o(1)}$ choices.

By F **gcd_sum** and the divisor bound this gives
$$
                      \sum_{p,p'}\gcd(T_p,T_{p'})\le P^{2+o(1)}.          \tag{10}
$$

## 5. The signs and the shifted grids

For each retained prime put $v=\varphi(k)$,
$l=\operatorname{ord}_R((b^2)^v)$, $j=\varphi(R)/l$.
As in F §2, $vl\ge\operatorname{ord}^*(b^2,p-1)$, so $j\le2P^\eta$.
The sign $F_p(t)=\chi_p(3(1+2^{n_t}))$ has period $vl$ after the initial
cutoff and never vanishes. Its expansion with period $T_p=jvl$
just inserts zero coefficients. We claim
$$
              \max_a |C_p(a)|^2\le P^{-0.025+2\eta+o(1)}.                 \tag{11}
$$

Use F §3 with $D=1$ and the following changes for the composite $R$.
Split into classes modulo $v$. Modulo $R$ the exponent lies in one
coset of a cyclic subgroup of index $j$ in $(\mathbb Z/R)^\times$.
Its Fourier character extends to the finite abelian group (extend by
one generator at a time, taking a root of the already assigned value
at the first power in the old group). The coset expansion costs $j$.
Extend ambient characters by zero on nonunits. The full-ring function
is $f(y)=\chi_p(3(1+A\xi^y))$, where $A^k=1$ and $\xi$ has order $R$.

Take prime multipliers in $(P^{0.025},2P^{0.025}]$ coprime to $p-1$.
There are $s=P^{0.025+o(1)}$ of them. A pair of distinct multipliers
$i,h$ has correlation $O(P^{0.525})$ on the full ring. Substitution
of $X=U^k$ for $\xi^y$ has multiplicity $k$, and the two factors
$1+A X^i$, $1+A X^h$ have a simple root not shared by the other
factor, by F §3. Weil gives the bound after division by $k$.
Cauchy–Schwarz as there bounds the squared normalized coefficient by
$$
 j^2(R/\varphi(R))^2\left(1/s+O(P^{0.525}/R)\right).
$$
This proves (11) since $R>P^{0.551}$. Extending characters by zero
causes no loss because we take the squared norm on the whole ring.

For a fixed Fourier mode of the weights, the difference frequencies of
a pair of primes run through a translate of the grid of denominator
$D'=\operatorname{lcm}(T_p,T_{p'})$, each with multiplicity
$\gcd(T_p,T_{p'})$. Since $D'\le4P^2\le4H$, the sum of the absolute
normalized kernels of F (3) over this translated grid without multiplicity
is $O(\log H)$, uniformly in the shift. This follows by counting in
arcs of length $1/H$. Equations (10) and (11) therefore give
$$
 \frac1H\sum_{t\in I}\left|\sum_p w_p(t)\sigma_p F_p(t)\right|^2
 \ll_b P^{2-0.025+2\eta+o(1)}
$$
for arbitrary fixed signs, after summing the norms over the weight
modes as in F §6. No pairwise assumption on the orders is needed.
The unsigned error is smaller by (8). Here $\mu\asymp_b P/(\log P)^2$,
so F §6 gives at most $H P^{-0.025+2\eta+o(1)}$ exceptions up to a
constant. Since $0.47(0.025-2\eta)>1/90$, this suffices for both
claims. For the prescribed class use exactly the twists in F §6.

The estimate gives no effective final exceptional index. In particular,
an arbitrary multiplier cannot be chosen separately for each index in
the count. The proof of the supplied prime estimates and their use in
this argument have not been formalized.

## 6. Composite-period control

Run the [same script as F](../../Yamamura/Research/check_full_period.py)
with CPython 3.12.16 and SymPy 1.14.0 using
`python3 Yamamura/Research/check_full_period.py`. For each $5\le p\le8192$
prime take every odd prime $r$ occurring exactly once in $p-1$ that
divides the order of 2 and is coprime to $bc$. Use their product $R$
if at least two occur. Check $T_p=v\varphi(R)$, $vl\mid T_p$, the
period of the exponent starting at $t=14$, and the unit and nonvanishing
conditions at each step of that cycle.

| $b,c$ | primes retained | maximum factors of $R$ | steps checked | largest multiplicity of $T_p$ |
|:---|---:|---:|---:|---:|
| 3,1 | 361 | 3 | 55968 | 9 |
| 5,21 | 164 | 2 | 29014 | 5 |
| 7,11 | 379 | 4 | 54549 | 7 |

These small products test the period identities. They do not implement
the asymptotic selection (9) or certify an estimate on primes.
