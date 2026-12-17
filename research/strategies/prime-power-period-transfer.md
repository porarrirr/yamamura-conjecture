# Independent conductor blocks at every prescribed height

Mathematical research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
[Lean reduction](../../Yamamura/Research/ConductorPeriodShift.lean) ·
[Full-product criterion](../../Yamamura/Research/ConductorHeight.lean) ·
[Exact checks](../../Yamamura/Research/check_conductor_period_shift.py).

Write $A_n=\operatorname{lcm}(1,\ldots,n)(1+\sum_{i=1}^n X^i/i)$ and
$R_d(n)=\operatorname{Res}(\Phi_d,A_n)$. For odd $d>1$ these are positive
integers by [nonvanishing](../../Yamamura/Research/ActualBinaryResultant.lean)
and conjugate pairing. A set of indices is independent if every nonempty
subset gives a nonsquare product in $\mathbb Q$. When $n=m^2$ with $m$
odd, the [full product](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
over $1<d\mid n$ represents the discriminant squareclass.

## 1. Pointwise result

Fix an odd prime $q$, a positive odd $C$ coprime to $q$, and $0<\epsilon<1$.
Put $n=Cq^K$. The following is a **paper proof candidate**, with no
zero hypothesis in §§1–4. For **every** sufficiently large $K$, every
interval of $\lceil K^\epsilon\rceil$ consecutive integers in $[1,K]$
contains $r\gg_{q,C,\epsilon}\log\log K$ consecutive exponents $j$
such that **all** $v q^j$, $v\mid C$, in this rectangle are independent.
They remain independent jointly with all odd $1<d\mid n$ up to
$Y=(\log\log n)^{1/5}$.

More precisely, with $h$ the first exponent of the initial rectangle
constructed below, there is a single $1\le T\le K^{\epsilon/3}$ such that
one can take
$$
 v q^{h+i+t_{v,i}},\qquad v\mid C,\quad 0\le i<r,
 \qquad t_{v,i}\ge0,\quad T\mid t_{v,i},\quad h+i+t_{v,i}\le K.          \tag{1}
$$
Every such choice works, including a separate prescribed interval of
length $\lceil K^\epsilon\rceil$ for each of the $r\tau(C)$ indices.
One representative is selected per pair $(v,i)$. Independence of the
union of *all* representatives would be a different assertion.

For example, if $m=cq^a$, $c$ odd and $q\nmid c$, take $C=c^2$, $K=2a$.
This includes each sufficiently large height still in the residual set
for these fixed $c,q$. The result in
[#984 §7](https://github.com/porarrirr/yamamura-conjecture/blob/5445f8098ea357bbad0ae26e9f684bfe47e6cd24/research/strategies/geometric-band-power-saving.md)
has a longer run at the very top with exceptional heights. Here the
location can move within the given interval, and there are no exceptional
heights beyond the threshold. The threshold is not computed.

## 2. Small probes for a prescribed degree

The following supply estimate uses arbitrary large integers $n$. Set
$$
 H=\log n,\quad L=\log H,\quad W=\log L,\quad A=256,\qquad
 V=A L/W,\quad P=\exp V.
$$
For every integer $M\ge2$ with $\log M\le L^{0.42}$ and every unit class
$b\bmod M$, there are at least $P^{1-o(1)}$ primes satisfying
$$
 P<p<2P,\qquad p\equiv b\bmod M,\qquad
 2p^e<n<3p^e\quad\text{for some integer }e\ge1.                       \tag{2}
$$
The $o(1)$ is uniform. The point of $P=H^{o(1)}$ is to fit a growing
number of periods in §4. We adapt the reciprocal-log phase from
[#944 §2](https://github.com/porarrirr/yamamura-conjecture/blob/df946139b8c5a6eb5abf576ea8f37591c325f211/research/strategies/short-window-binary-rank.md).
Here the derivative order must grow.

Take fixed nonnegative, nonzero smooth weights $g,\psi$ bounded by 1,
compactly supported respectively in $(1,2)$ and $(-1/100,1/100)$.
Use $Z=\log(n/(5/2))$ and periodize
$w(x)=\sum_{a\in\mathbb Z}\psi(V(x-a))$.
A positive weight $g(y/P)w(Z/\log y)$ implies
$|Z-e\log y|<0.02$ for some $e\ge1$, which gives the band.
The Fourier coefficients of $w$ are $V^{-1}\widehat\psi(h/V)$.
Their absolute sum is bounded, the constant coefficient is $\asymp1/V$,
and the tail past $|h|=P$ has absolute sum $O(P^{-4})$.

**Constant frequency.** With von Mangoldt weights the smoothed sum in
the progression, before multiplying by the constant coefficient, is
$$
 \frac{P}{\varphi(M)}\left(\int g-
 \overline{\chi(b)}P^{\beta-1}\int g(x)x^{\beta-1}\,dx\right)
 +O_g(P\exp(-c\sqrt V)).                                             \tag{3}
$$
The second term inside parentheses is present only for a possible
exceptional real character. See
[analytic number theory notes, (11.4) and Proposition 11.1](https://www.homepages.ucl.ac.uk/~ucahpet/IANTnotes2018.pdf#page=81).
Here $\log M=o(\sqrt V)$. For clarity, at most one character modulo
$M$ needs to be retained with $1-\beta<c_0/\log(2M)$, for a sufficiently
small absolute $c_0$. Indeed for two distinct quadratic characters use
the product of the four $L$-functions for $1,\chi_1,\chi_2,\chi_1\chi_2$
modulo $M$. Its negative logarithmic derivative at $\sigma>1$ is
nonnegative by the Euler coefficients. By the real part of the standard
logarithmic derivative formula it is at most
$$
 \frac1{\sigma-1}-\frac1{\sigma-\beta_1}-\frac1{\sigma-\beta_2}
       +O(\log(2M)).
$$
Removed Euler factors cost $O(\log(2M))$. Taking
$\sigma=1+4c_0/\log(2M)$ gives a contradiction. Other real zero terms
this far from 1 are absorbed in the error.

Even in the unfavorable class, $x>1$ on the support and
$1-P^{\beta-1}\gg\min(1,V(1-\beta))\gg M^{-1}$ by
[Corollary 10.5](https://www.homepages.ucl.ac.uk/~ucahpet/IANTnotes2018.pdf#page=79)
applied to the primitive inducing character. Thus (3) is
$\gg_g P/M^2$. A lower bound suffices, so there is no need to discard
any prescribed modulus.

**Nonconstant frequencies.** Write $\mathrm e(x)=\exp(2\pi i x)$.
Uniformly in real $\alpha$, $1\le |h|\le P$,
$$
 \sum_y \Lambda(y)g(y/P)\mathrm e(hZ/\log y+\alpha y)
       \ll P\exp(-L^{0.6}).                                         \tag{4}
$$
Here are the derivative and bilinear details. Put
$k=\lceil8W/A\rceil$ and $D=2^k\le 2L^{8\log(2)/A}$. For large $n$,
$k\ge3$. On $x\asymp N$ with $\sqrt P/2\le N\le2P$, consider
$f_b(x)=hZ/\log(bx)+\alpha b x$ or a difference $f_b-f_{b'}$,
where $b,b'$ are distinct positive integers $\ll\sqrt P$ in the
difference, and all products are in $(P,2P]$. We have
$$
 f_b^{(k)}(x)=(-1)^k hZ x^{-k}Q_k(\log(bx)),\qquad
 Q_1(s)=s^{-2},\quad Q_{k+1}=k Q_k-Q_k'.
$$
The coefficients in inverse powers are nonnegative, with lowest term
$(k-1)!s^{-2}$ and degree $k+1$ in $1/s$. Their sum increases by a
factor at most $2k+1$ per step. Thus $Q_k,-Q_k'$ are bounded above by
$\exp(O(k\log(k+1)))$ for $s\ge1$ and below respectively by
$(k-1)!s^{-2},\,2(k-1)!s^{-3}$. For the difference both bounds pick
up the same factor $|\log(b/b')|\gg P^{-1/2}$ by the mean value
theorem applied to $Q_k$. In either case the derivative has constant
sign. After conjugation as needed it lies between $\lambda$ and $B$
with
$$
 \log(\lambda N^k),\ \log(B N^k)=L+o(L),\qquad
 B/\lambda\le\exp(O(k\log(k+1)+\log V))\le N^{0.01}.
$$
In particular the loss $P^{1/2}$ in the lower bound for differences
does **not** enter the ratio.

On a subinterval of length $U\ge N^{0.9}$ use
[Arias de Reyna, (1), p. 1](https://arxiv.org/pdf/2407.02094#page=1).
The absolute unweighted sum divided by $U$ is at most
$$
 11\max\left\{(B/(\lambda U))^{2/D},\,
              (B^2/\lambda)^{1/(D-2)},\,(\lambda U^k)^{-2/D}\right\}.
$$
Since $(4-o(1))L\le k\log N\le(8+o(1))L$, we have
$B^2/\lambda\le\exp(-2L)$ and $\lambda U^k\ge\exp(0.1L)$.
Also $\log N/D\gg L^{1-8\log(2)/A}/W$. The unnormalized bound is
$O(N\exp(-L^{0.8}))$ on all subintervals, using the trivial estimate
when $U<N^{0.9}$.

Use Vaughan's identity with cutoff $P^{1/8}$ in both truncations,
$$
 \Lambda=\mu_{\le}*\log+\Lambda_{\le}
 -\mu_{\le}*1*\Lambda_{\le}+\mu_{>}*(1*\Lambda_{>}).
$$
First prove the estimate with a sharp subinterval of $(P,2P]$.
The short term vanishes. In the first and third terms group the
short variables into $b\le P^{1/4}$. Their coefficients are bounded
by $1$ or $\sum_{d\mid b}\Lambda(d)=\log b$. Use the single phase
estimate at scale $P/b$ and partial summation for the log weight.
In the last term split dyadically with $m\asymp N$, $l\asymp J$,
$N\ge J\gg P^{1/8}$ and $NJ\asymp P$, interchanging variables as
needed. Both coefficients are $O(V)$. Cauchy–Schwarz in $m$ followed
by expansion bounds the squared sum by
$$
 O\left(V^4N^2(J+J^2\exp(-L^{0.8}))\right).
$$
The first term is the diagonal. Off the diagonal the allowed $m$
form an interval for each $l,l'$, so the difference estimate applies.
Summing blocks and partial summation for $g$ give (4).

Detect the progression by the average of $M$ additive characters.
The nonconstant frequencies cost $O(P\exp(-L^{0.6}))$ by (4), whereas
the constant term contributes $\gg P/(VM^2)$. The contribution of
proper prime powers is $O(\sqrt P\,V^2)$. Dividing by $O(V)$ proves (2).

## 3. Prescribing rows, including the small conductors

Put $B_d=\Phi_d(-2)$ for odd $d>1$. These are positive odd integers,
with $\log B_d\le\varphi(d)\log3$ by the complex product. For every
odd $d>3$ choose a prime $\ell_d$ of order $2d$ for 2 with odd
valuation in $2^{2d}-1$. This is
[Granville, Theorem 1](https://arxiv.org/pdf/1212.6306#page=2)
with $(r,s)=(2,1)$ and index $2d$, also treated in
[#994](https://github.com/porarrirr/yamamura-conjecture/pull/994).
Then $-2$ has order $d$ modulo $\ell_d$, so the odd valuation occurs
in $B_d$ and $\ell_d\mid B_b$ implies $d\mid b$. For $d=3$ take
$\ell_3=3$ since $B_3=3$.

Let $\mathcal B$ be all odd $1<b\le Y$. First, all $R_b(n)$ for
$b\in\mathcal B$ are independent. In increasing order, the parity
matrix $(v_{\ell_d}(B_b))_{b,d\in\mathcal B}$ is lower triangular with
unit diagonal. The column at 3 may have entries below the diagonal.
By quadratic reciprocity and CRT with $p\equiv1\bmod 4$, prescribe
the signs of the $B_b$ arbitrarily by varying $p$ modulo these primes
and fixing it to 1 at the other odd prime factors. Use (2) with
$M=4\prod_{b\in\mathcal B}B_b$ since $\log M=O(Y^2)$. For a prime
in (2), [AtomTransfer.residue](../../Yamamura/Research/AtomTransfer.lean)
gives a nonzero scalar $c_p$ with
$$
 R_d(n)\equiv c_p^{\varphi(d)} B_d\pmod p\quad(d>2).                  \tag{5}
$$
These signs therefore apply to the actual integers. A diagonal
sign matrix proves the assertion, without requiring $b\mid n$.

Now take
$$
 h=\lfloor\log_q Y\rfloor+1,\qquad
 r=\lfloor c_*W\rfloor,\qquad
 c_*=\min\{1/(10\log q),\epsilon/(8A\tau(C))\},
 \qquad \mathcal D=\{v q^{h+i}: v\mid C,\ 0\le i<r\}.
$$
Each $d\in\mathcal D$ exceeds $Y$. Its chosen prime $\ell_d\ge 2d+1$
is prime to $2qC$ for large $K$. It divides none of the $B_b$ for
$b\in\mathcal B$. It divides no other $B_{d'}$ for $d'\in\mathcal D$
either, since $\ell_d\nmid d'$ and the roots of $\Phi_{d'}$ in this
characteristic have exact order $d'$. For
$$
 M=8q\prod_{b\in\mathcal B} B_b\prod_{d\in\mathcal D} B_d
$$
we have $\log M\ll_{q,C}Y^2+q^{h+r}\ll_{q,C}L^{0.4}$.
Indeed $\sum_{v\mid C}\varphi(v)=C$. Start with the class $-1\bmod M$.
Reciprocity makes every symbol $(B_d/p)$ and $(B_b/p)$ positive.
For each $d\in\mathcal D$ change the class at just $\ell_d$ by a
nonsquare multiplier. By (2) choose a prime $p_d$ in the new class.
It has just the desired negative entry at $d$, and is positive on
the entire small set. It also satisfies $p_d\equiv-1\bmod q$ and
$p_d\equiv7\bmod8$. Thus $q\nmid p_d-1$. Since $-2$ is a nonsquare
at $p_d$, its order is even. No $B_j$ for **any** odd $j>1$ vanishes
there, even outside the selected sets.

## 4. Transferring the tests without changing the degree

Take $T=\operatorname{lcm}_{d\in\mathcal D}\operatorname{ord}_{p_d-1}(q)$.
We have $1\le T\le(2P)^{r\tau(C)}\le K^{\epsilon/3}$ eventually, since
$\log H=\log K+O_{q,C}(1)$. For each probe $p_d$ and each $d'\in\mathcal D$,
$$
 B_{d' q^t}=\Phi_{d'}((-2)^{q^t})\equiv B_{d'}\pmod{p_d}
 \qquad (t\ge0,\ T\mid t).
$$
This uses $q\mid d'$ for cyclotomic substitution. The prime, degree,
and band exponent are unchanged. Hence the same rows isolate all
translated columns in (1) and annihilate every small column in sign
bits. A product involving any translated column is detected by the
corresponding row, even with arbitrary small columns added. Products
of small columns alone were settled in §3. This proves joint
independence. For an interval beginning at $a$, take the least
multiple $t$ of $T$ with $t\ge\max(0,a-h)$. Then
$h+t+r-1<a+\lceil K^\epsilon\rceil$ for large $K$ since
$h+r+T=o(K^\epsilon)$. The same calculation works separately for
each column.

One further restriction concerns the **whole** product. In the CRT
construction the rows for $\mathcal D$ are positive on $v q^j>1$
for $v\mid C$, $0\le j<h$, even when $v q^j>Y$, if these extra
indices are included in the modulus. Their additional log cost is
$O_C(q^h)$ and their indices are prime to each private $\ell_d$,
with smaller $q$-part. Make this choice. At a selected probe the
full product has sign
$$
 \left(\frac{(2^{Cq^K}+1)/3}{p_d}\right),
$$
by factoring $X^{Cq^K}-1$ and using (5). If $K\equiv j\bmod
\operatorname{ord}_{p_d-1}(q)$ for $h\le j<h+r$, the sign is the
one at height $j$, where all factors are prescribed. It is negative
whenever the exponent of $q$ in $d$ is at most $j$. Thus a residual
height must avoid these particular residues for every such probe.
This is a restriction on the height, not a covering of all heights.

**Formal scope.** In [ConductorPeriodShift](../../Yamamura/Research/ConductorPeriodShift.lean)
the input rows are explicit hypotheses. The theorem `mixed` proves
injectivity and independence for individual shifts satisfying every
row period. The common-shift theorems give the crude interval bound
$P_0^{|\mathcal D|}$ for any integer upper bound $P_0$ on the primes.
Theorem `window_obstruction` adds the endpoint divisibility and keeps
the exact number of conductors. If the discriminant is square, then
for **each** nonempty subset of the independent set the product over
its complement in all $1<d\mid n$ must be nonsquare. A single square
complement suffices for the symmetric group by
`Independent.symmetric_of_deletion`. In [ConductorHeight](../../Yamamura/Research/ConductorHeight.lean),
`Row.detects_of_height` verifies the full-product step for **any** odd
index $s\equiv m^2\bmod(p-1)$, provided the row on all $1<d\mid s$
has exactly one negative entry. The second-band hypothesis refers to
$m^2$, so $s$ need not be in that band. The analytic supply, CRT,
and simultaneous addition of the small columns are paper arguments.

## 5. Where cancellation must take place

We give a separate paper argument for the upper part of the exponent
interval. Suppress the small columns adjoined in §3. Fix
$0<\delta\le 1/2$ and $0<\eta<\delta$, and take
$J=\lceil(1-\delta+\eta)K\rceil$. For the mass assertion below use the
following **external input** only in this section:

* All nontrivial zeros of primitive real quadratic Dirichlet $L$-functions
  have real part at most $1-\delta$.

For $\delta=1/32$ this is the reported zero-free half-plane of
[Cureton–Thorner, Corollary 1.2](https://hexagonmath.org/pdf/2610.00200v2#page=3)
over $\mathbb Q$. For $\delta=1/2$ it is quadratic Dirichlet GRH.
Neither input is imported in Lean.

**Small primes, unconditionally.** The union of primes $p\le n$
dividing any $R_{v q^j}$ with $v\mid C$ and $J\le j\le K$ has log
weight $O_{q,C}(K^2(1+q^{K-J}))=o(n^\delta)$. Primes dividing $Cq$
cost only $O_{q,C}(1)$. Otherwise, with $p^e\le n<p^{e+1}$ and
$k=\lfloor n/p^e\rfloor$, reduction of $A_n$ is a unit times
$(\sum_{i=1}^k X^i/i)^{p^e}$ since only multiples of $p^e$ survive.
A common root with $\Phi_{v q^j}$ has order $v q^j$. Its degree over
$\mathbb F_p$ is a multiple of $f=\operatorname{ord}_{q^J}(p)$,
at most $k-1$ after removing $X$. Hence $p<n/f$. Write
$f=s q^b$ with $s=\operatorname{ord}_q(p)\mid q-1$ and $0\le b<J$.
Lifting the exponent gives $p^s\equiv1\bmod q^{J-b}$. This has at
most $s$ residue classes by simple-root lifting. For each $(s,b)$
the number of possibilities is thus at most
$s(n/(s q^J)+1)$. Summing and multiplying by $\log n$ proves the bound.

**Log weight above the degree.** Any nonsquare product of such upper
columns has odd valuations at $p>n$ of total log weight $\gg n^\delta$.
To see this, let $z>1$ be its positive squarefree part. At each prime
$n/2<p<n$, the same reduction has $k=1$. All resultants are square
units since the degree of $\Phi_d$ is even and its constant coefficient
is 1. Thus the primitive character of $\mathbb Q(\sqrt z)$, of conductor
$D_z\le4z$, takes value 1 throughout this prime interval. For a fixed
nonnegative nonzero smooth weight $g_1$ compactly supported in $(1/2,1)$,
the prime number theorem and removal of prime powers give
$$
 n\int g_1+o(n)=\sum_a\Lambda(a)\chi(a)g_1(a/n)
       \ll_{g_1} n^{1-\delta}\log(2D_z).
$$
For the bound use the smooth explicit formula as in
[#982 §5](https://github.com/porarrirr/yamamura-conjecture/blob/1b4ea3251e5e0e25044f9a55ff6aa57c7a1a4d66/research/strategies/top-odd-order.md).
More explicitly, move the Mellin integral of $-L'/L$ from 2 to $-1/2$.
On the latter line the functional equation and absolute convergence at
$3/2$ give $O(\log(2D_z(2+|t|)))$ for the logarithmic derivative.
The residue at 0 costs $O_{g_1}(1)$. In each unit height interval the
$O(\log(2D_z(2+|t|)))$ nontrivial zeros contribute with
$|n^\rho|\le n^{1-\delta}$ and a rapidly decreasing Mellin transform.
Horizontal sides can be chosen at inverse-log distance from zero
ordinates, using the same local count and the partial fraction formula.
This gives the stated bound including the boundary exponent.
Therefore $\log z\gg n^\delta$. Subtract the preceding small-prime bound.

In particular each interval from §1 lying in $[J,K]$ contains a block
of $r\tau(C)$ columns independent on valuation coordinates **above $n$**.
If the full product is square, every nonempty subset of the block needs
that much log weight of shared odd valuations with its own complement.
The primes can depend on the subset.

**Location of the remaining primes, unconditionally.** For $p>n$ dividing
$R_d$, $d=v q^j$ as above, we also have
$$
 p^{(q-1)\varphi(C)}\equiv1
 \pmod {q^{\max(0,j-\lceil\log_q\sqrt n\rceil+1)}}.                    \tag{6}
$$
Indeed let $a=(q-1)\varphi(C)$, $w=\operatorname{ord}_d(p^a)$.
As $p^a\equiv1\bmod vq$, lifting gives
$w=q^{\max(0,j-v_q(p^a-1))}$. For a common root $x$ of $F_n$ and
$\Phi_d$ modulo $p$, the $w$ conjugates under the $a$-th power of
Frobenius have common $w$-th power $y=x^w\ne1$, since $w\mid d/q$.
If $w>1$, put $l=n/w$. Reduce $F_n$ modulo $X^w-y$. The remainder
vanishes at all $w$ points, so for $1\le i<w$,
$$
 \sum_{b=0}^{l-1} \frac{y^b}{i+bw}=0.
$$
After clearing denominators in the variable $i$ the numerator is
nonzero at 0, and its leading coefficient vanishes since $y^l=1$.
Thus $w-1\le l-2$, or $w^2<n$. This also holds for $w=1$, proving
(6). This uses the degree drop of
[#811](https://github.com/porarrirr/yamamura-conjecture/pull/811)
on a subgroup of Frobenius. For $C=1,\ q=3$ and **odd** valuation
we can replace $p^2$ by $p$ in (6), since the residue degree divides
the valuation by the ideal norm formula and is even if $p\equiv2\bmod3$.

## 6. Exact finite control

At $n=3^{44358}$ (70,306 bits) the six primes in the
[checker](../../Yamamura/Research/check_conductor_period_shift.py)
are in the second band. The entries below are the signs for
$d=3^i$, $1\le i\le6$, and **also** for $d=3^{44352+i}$.
The order column is modulo $p-1$.

| $p$ | $e$ | order of 3 | six signs | full |
| ---: | ---: | ---: | :---: | :---: |
| 644837 | 3643 | 198 | −++++− | + |
| 495791 | 3716 | 4032 | +−+++− | + |
| 5987 | 5603 | 24 | ++−++− | + |
| 3527 | 5966 | 168 | +++−+− | + |
| 1931 | 6441 | 16 | ++++−− | + |
| 47 | 12657 | 11 | +−−+−+ | − |

The first five rows implement the Lean hypotheses for the first five
columns, and all five are blind to the full product. The sixth row
has odd weight and raises the rank to six. The common period is 44352.
All 64 choices of low or high representative per column have rank six.
The full sign is tested directly by $(1-(-2)^n)/3$ modulo each prime.
This is a third-quarter square, **outside the residual set** by $p=47$.

**Kernel-checked family.** Theorem `ternary_height` uses
$2\cdot47^{12657}\le 3^{44358}<3\cdot47^{12657}$ and
$3^{44358}\equiv 3^6\pmod{46}$. The negative Euler test is on
$3(2^{729}+1)$ modulo 47. This differs from the geometric sum by a
square factor of 9. By the existing `Detects.tower`, theorem
`ternary_symmetric` gives a nonsquare discriminant and the full symmetric
group at every degree $(3^{22179}\cdot47^a)^2$, $a\ge0$. It uses neither
the rank calculation nor any analytic estimate.

For the six high columns alone, independence above $n$ can be checked
without any zero assumption. Use
[#988 §1, (1)–(2)](https://github.com/porarrirr/yamamura-conjecture/blob/198bc37da42d237b3a547489c6c96d834df3cf32/research/strategies/ternary-conductor-rank.md)
with $B=3^5=243$. In detail, 2 and 3 have $k=1$. An odd valuation at
another $p\le n$ forces $p\equiv1\bmod3$ by the residue degree.
Put $f=\gcd(n,p-1)$, $u=n/f=3^i$, $p=1+af$ and
$w=d/\gcd(d,f)$. The fibre bound of #988 gives $k\ge2$ and
$w^2+w\le2k$. Since $ka<u$ and $u\le Bw$, this requires
$$
 a\ge2,\quad 2\mid a,\quad 3\nmid a,\quad 2a<u,\quad a(u+B)<2B^2.
$$
These imply $a<B$ and $u+B<B^2$. The enumeration gives 124 candidates.
Removing those with a proper prime divisor at most 50000 leaves 12
integers, without any assumption about their primality. At each prime
$5\le p\le359$ with $p^e\le n<2p^e$ the six actual resultants are
square units. No surviving integer vanishes there. The 12 rows of signs
on those 12 integers have rank 12. Thus a product of the high columns
supported in squareclass at primes $\le n$ would have trivial squareclass,
contradicting the second-band rank for every nonempty selection.
By (6), every such selection has an odd valuation at some
$p>n$, $p\equiv1\bmod 2\cdot3^{22175}$.

## 7. Reproduction and open step

Lean 4.36.0, pinned Mathlib, CPython 3.12.16 with assertions enabled.

~~~sh
lake exe cache get
lake build Yamamura.Research.ConductorHeight
python3 Yamamura/Research/check_conductor_period_shift.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
LEAN_NUM_THREADS=2 python3 scripts/verify.py --report .lake/period-shift.json
~~~

The mixed matrices and the support enumeration are external to Lean. The proof graph separates
the finite Lean reductions, candidate arguments and the check. No route
is selected. For the residual roots the first missing step even on
$C=1$ is to show that at least one parity vector of the selected
upper block (a nonempty subset) differs from the parity vector of
its complement in the full divisor set. Repeated columns are not ruled
out by the rank argument. In particular none of the conclusions about
large $K$ treats $K=2$ with a moving prime $q$.
