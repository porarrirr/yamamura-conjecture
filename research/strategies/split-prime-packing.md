# Packing valuations at primes split in a prime-power subfield

A paper proof candidate for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871)
and [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870).
The finite volume inequality used in §4 has a separate Lean proof.
All polynomials below use the same degree $n$ and constant term one.
No zero hypothesis or restriction on the number of prime factors is used.

## 1. Statement and comparison

Let $n$ be odd, $D=q^a\mid n$ an odd prime power with $a\ge1$,
$N=\varphi(D)$, $f=\varphi(N)$, and $W=2^{\omega(N)}$.
Write $G=\operatorname{Gal}(K/\mathbb Q)$, $K=\mathbb Q(\zeta_D)$.
For $D\mid d\mid n$ let
$$
 L=\operatorname{lcm}(1,\ldots,n),\quad A(X)=L(1+\sum_{j=1}^n X^j/j),
 \qquad z_d=N_{\mathbb Q(\zeta_d)/K} A(\zeta_d),\quad
 R_d=|N_{K/\mathbb Q}z_d|.
$$
Thus $R_d$ is exactly the absolute value of the integer cyclotomic
resultant in the repository. Use compatible roots $\zeta_d$.
For $p\equiv1\bmod D$ choose a place $P_p$ of $K$ over $p$.
Fix a generator $g$ of the cyclic group $G$ and a primitive $N$th
root $\xi$. For any nonempty set $\mathcal D$ of $s$ divisors $d>3$
satisfying $D\mid d\mid n$, use the matrix
$$
 C_{p,d}=\sum_{j=0}^{N-1} v_{P_p}(g^j z_d)\xi^j
       \quad(p\equiv1\bmod D,\ d\in\mathcal D).
$$
Only finitely many rows are nonzero. Changing $P_p$ just multiplies
a row by a unit. Since $\xi^{N/2}=-1$, this matrix uses differences
between conjugate depths. Let $h$ be its rank over $\mathbb Q(\xi)$.

**Theorem.** Under the explicit three size tests in §2,
$$
 (1+n)^h\ \ge\ \prod_{d\in\mathcal D}
                  \left(1+\left\lfloor\frac{n}{64sWd}\right\rfloor\right).
                                                                    \tag{1}
$$
Consequently, uniformly as $n\to\infty$ through odd numbers,
$$
              h\ge \sum_{d\in\mathcal D}\frac{\log(n/d)}{\log n}-o(s).
                                                                    \tag{2}
$$
A nonzero $h$ by $h$ minor matches $h$ distinct conductors to $h$
distinct rational primes with $C_{p,d}\ne0$. Each matched prime
divides $R_d$ and the signed depths in $K$ differ at some conjugate
pair. The conductors and the places need not be prescribed in advance.

**Corollary for every sufficiently large odd square.** Let $n=m^2$,
write $q^e$ for the largest of the exact prime powers in $m$, and
take $D=q^{\lceil e/2\rceil}$. At least
$$
                          (1/6-o(1))\,\tau(n)                      \tag{3}
$$
distinct rational primes congruent to $1\bmod D$ can be matched as
above to distinct conductors. Here $\tau$ counts all positive divisors.
The modulus satisfies $D\ge \sqrt{q^e}\ge m^{1/(2\omega(m))}$
and tends to infinity. The bound also applies to a prescribed
residual root once it is large enough. It counts prime divisors of
the actual conductor product, with no assertion on their parity or
their position relative to the degree.

Indeed, eventually $D>3$ and we may take $d=Du$ for **every**
$u\mid n/D$. Then $s=\tau(n/D)\ge 2\tau(n)/3$, since
$\lceil e/2\rceil\le(2e+1)/3$ for every $e\ge1$.
Pairing $u$ with $(n/D)/u$ gives a mean of
$\tfrac12\log(n/D)\ge\tfrac14\log n$ for $\log(n/d)$.
This proves (3). For example at $n=3^{2e}$ the same calculation
gives $h\ge (9/32-o(1))\tau(n)$ as $e\to\infty$.

The faithful projection and two layers are studied in
[#885](https://github.com/porarrirr/yamamura-conjecture/blob/c8eccdd30715316ac3640e877f415d57bcf408e2/research/strategies/split-signed-depth-independence.md).
At a prime square its two-prime theorem is stronger than (3).
Here we use all layers over a common prime-power subfield and pack
their short products. The first-band difference is related to
[#897](https://github.com/porarrirr/yamamura-conjecture/blob/7976cf259c6cfd41d958361c323be35058cc4b31/research/strategies/fully-split-surplus.md).
The second band will prove that this difference is nonzero even
when the first-band root of unity equals one.

## 2. A short product cannot be a root of unity

Let $P_j$ be the product of primes $p>3$ with
$n/(j+1)<p\le n/j$ and $p\nmid n$. The size tests are
$$
 \log P_1-\log 2\ \ge n/3,\qquad
 \log P_2>\log 2+(3\log3)n/128,\qquad
 \log(L(1+\sum_{i=1}^n1/i))\le 2n .                                \tag{4}
$$
They hold for all sufficiently large $n$ by the prime number theorem.
All $z_d$ are nonzero under (4), since $A(X)$ reduces to $(L/p)X^p$
at $p\mid P_1$. In particular $\log R_d\le 2n\varphi(d)$.

For $U=\sum_{\sigma\in G}u_\sigma\sigma\in\mathbb Z[G]$ use
$x^U=\prod_\sigma(\sigma x)^{u_\sigma}$,
$\|U\|_1=\sum_\sigma|u_\sigma|$ and augmentation $\sum u_\sigma$.
Let $\sigma_2$ send $\zeta_D$ to $\zeta_D^2$.
Consider augmentation-zero elements $U_d$, not all zero, with
$$
           \sum_d [\mathbb Q(\zeta_d):K]\|U_d\|_1\le n/64.          \tag{5}
$$
Put $\alpha=\prod_d z_d^{U_d}$. We claim
$$
                              \alpha^2\ne\sigma_2\alpha.             \tag{6}
$$

First use the auxiliary algebraic integers
$$
              y_d=N_{\mathbb Q(\zeta_d)/K}\big(\zeta_d(2+\zeta_d)\big).
$$
All their conjugates have absolute value at most
$3^{\varphi(d)/N}$. For every nonzero tuple of group-ring coefficients
$V_d$ we have
$$
                              \prod_d y_d^{V_d}\ne1.                \tag{7}
$$
In fact choose the largest $d_0$ with $V_{d_0}\ne0$.
By [Bang–Zsigmondy, e.g. Theorem 2.2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/00CB15A420148CB9BE84C79DA82DEB03/S0308210520000062a.pdf/bounding-the-maximal-size-of-independent-generating-sets-of-finite-groups.pdf#page=4)
there is a prime $\ell$ with $\operatorname{ord}_\ell(2)=2d_0$
since $2d_0>6$. As $d_0$ is odd, $-2$ has order exactly $d_0$
modulo $\ell$. This prime splits completely at $d_0$.
At a place taking $\zeta_{d_0}$ to $-2$, exactly one conjugate of
$\zeta_{d_0}(2+\zeta_{d_0})$ has positive depth. The conjugates
of $y_{d_0}$ partition these factors into the fibres over $G$,
so exactly one of those relative norms has positive depth there.
Translating the place selects any prescribed conjugate.
Since $\ell>d_0$, reduction preserves the orders of all roots of
orders $d<d_0$ being used. None can reduce to $-2$. This proves (7)
without requiring the primitive prime to occur to odd depth.

Set $V_d=(2-\sigma_2)U_d$. At least one $V_d$ is nonzero, since
permutation of coefficients preserves their absolute sum.
If (6) failed, clear positive and negative parts of the relation
$\prod z_d^{V_d}=1$ **before** any reduction. At $p\mid P_2$,
$$
               A(X)\equiv (L/(2p))\,X^p(2+X^p)\pmod p .
$$
Here $p^2>n$ because $p>3$ and $n<3p$. Accordingly
$z_d\equiv(L/(2p))^{\varphi(d)/N}\sigma_p y_d\pmod{pO_K}$.
This follows by taking the product over the fibre; the restriction
of the automorphism at $p$ commutes with that product. Divisibility
descends to $O_K$ by integrality of the quotient by $p$. The scalar
cancels by zero augmentation for each $d$ separately. Removing
$\sigma_p$, we obtain
$$
             P_2 O_K\ \ni\
             \prod_d y_d^{V_d^+}-\prod_d y_d^{V_d^-}\ne0,
$$
where $V_d=V_d^+-V_d^-$ coefficientwise. This argument includes
zero residues of individual factors. Each conjugate of the difference
has absolute value at most $2\cdot3^{3n/128}$ since the mass of each
side is half the total and $\|V_d\|_1\le3\|U_d\|_1$.
Taking norms contradicts (4). This proves (6).

## 3. A quantitative separation in the space of valuations

Additionally suppose the $U_d$ are multiples of
$$
 \Delta=\prod_{\ell\mid N,\ \ell\ {\rm prime}}(1-g^{N/\ell}).
$$
Each $\Delta$-product is anti-invariant under complex conjugation
in the multiplicative sense, so all complex absolute values of
$\alpha$ are one. At $q$ there is a unique place. At every other
nonsplit prime the decomposition group contains a subgroup of prime
order $\ell$, necessarily generated by $g^{N/\ell}$. The corresponding
difference kills its entire valuation vector. Thus the divisor of
$\alpha$ is supported on split primes only.

At $p\mid P_1$, the reduction of $z_d$ is a power of $L/p$ times
the $p$th power of the relative norm of $\zeta_d$. The latter norm
is a root of unity of odd order in $K$, hence belongs to $\mu_D$.
The scalars again disappear, and $\sigma_2$ squares this root.
Consequently $\eta=\alpha^2-\sigma_2\alpha$ vanishes modulo $p$
at all places over each such prime. It is nonzero by §2.
If $I$ is the denominator ideal of $\alpha$, then
$(\eta)I^2\sigma_2 I$ is integral and contained in $P_1O_K$.
The conjugates of $\eta$ have modulus at most two. Thus
$$
 3\log\mathcal NI\ge N(\log P_1-\log 2)\ge Nn/3.
$$
Writing $\mathcal L(x)=(v_P(x)\log p)_{p\equiv1\bmod D,\ P\mid p}$,
we have proved
$$
                   \|\mathcal L(\alpha)\|_1=2\log\mathcal NI
                      \ge 2Nn/9.                                   \tag{8}
$$
The equality holds because conjugation negates the valuations.
The inequality remains a bound on **full** depths.

## 4. From short products to distinct rational primes

Let $H_d=\lfloor n/(64sWd)\rfloor$. For each $d$ choose any
$T_d=\sum_{i=0}^{f-1}t_{d,i}g^i$ with $0\le t_{d,i}\le H_d$ integers.
Use the points
$$
             \frac{9}{Nn}\,\mathcal L\left(\prod_d z_d^{\Delta T_d}\right).
$$
Two different choices give differences $U_d=\Delta(T_d-T'_d)$.
At least one $U_d\ne0$ by evaluating $g$ at $\xi$:
$\Delta(\xi)\ne0$, and a nonzero rational polynomial of degree
less than $f=\deg\Phi_N$ cannot vanish there.
Since $\|\Delta\|_1\le W$ and $f\le N$,
$$
 \sum_d\frac{\varphi(d)}{N}\|U_d\|_1
       \le\frac{Wf}{N}\sum_d d H_d\le n/64 .
$$
Thus distinct points have distance at least two by (8). Each
point has norm at most
$$
        \frac{9}{Nn}\sum_d W f H_d\log R_d
        \le\frac{18 W f}{N}\sum_d d H_d\le n .
$$
Here the split part of an integral element's valuation vector has
absolute sum bounded by the logarithm of its absolute norm.

These points lie in a real space of dimension at most $fh$.
To see this, drop the factor $\log p$ in each block, an invertible
real scaling on the finite support. Encode each row of $N$ values by
a polynomial modulo $X^N-1$. Applying $g$ to an element shifts its
row, acting by $X^{-1}$ in this encoding. Over $\mathbb Q$ the
Chinese remainder decomposition has factors $\mathbb Q(\zeta_j)$
for $j\mid N$. On every proper factor $\Delta$ vanishes, since
$j\mid N/\ell$ for some prime $\ell\mid N$. In the remaining
factor it is a nonzero scalar, and the image of the columns is in
the $\mathbb Q(\xi)$-span of the columns of $C$. This has rational
dimension $fh$. Taking the real span of rational vectors preserves
the dimension bound.

Disjoint open unit balls in this space lie in the ball of radius
$1+n$. Comparing their volumes gives
$\prod_d(1+H_d)^f\le (1+n)^{fh}$, proving (1).
Since $s\le\tau(n)$, $W\le\tau(N)$ and $N\le n$, both are $n^{o(1)}$
uniformly by the elementary divisor bound. For instance, for fixed
$\varepsilon>0$ use $a+1\le 2^a\le p^{\varepsilon a}$ at all
large primes and a constant times $p^{\varepsilon a}$ at each
remaining prime. Now $\log(1+H_d)\ge\log(n/d)-\log(64sW)$,
giving (2), including when some $H_d=0$.

[SplitPrimePacking.lean](../../Yamamura/Research/SplitPrimePacking.lean)
proves `unit_balls` and `box_bound`, including the cancellation of the
factor $f$ in the exponents. Take $E$ to be the real span of the
points with its induced sum norm, $R=n$. The arithmetic construction
of the points, the subspace bound and the asymptotic conclusions are
paper arguments.

## 5. An estimate for every fixed orientation in the two layers

Take $n=q^2$, $D=q$, $z=z_q$, $b=z_{q^2}$ and $t\in G$.
For a place $P$ put $s_P(x)=v_P(x)-v_{\bar P}(x)$ and write
$$
 C'_t=\tfrac12\sum_{p\equiv1\bmod q}\sum_{P\mid p}
               |s_P(z)-s_P(t b)|\log p .
$$
For $q$ large enough we have $W(1+q)\le n/64$.
Use $\alpha=(z/(t b))^\Delta$ in §3. The factor
$1-g^{N/2}$ takes the signed differences, and the remaining
product has coefficient sum in absolute value at most $W/2$.
Hence $\log\mathcal NI\le (W/2)C'_t$, giving, simultaneously for
every choice of $t$,
$$
  C'_t\ge \frac{2N}{3W}(\log P_1-\log2),\qquad
  C'_1\ge \frac{2N}{W}(\log P_1-\log2).                              \tag{9}
$$
For the latter bound use $\alpha-1$ in place of $\eta$. It is
nonzero by (6). The relative norm of $\zeta_{q^2}$ down to $K$
is $\zeta_q$, since the product of the $q$th roots of unity is
one. Thus the two roots occurring in the first band cancel, giving
$\alpha\equiv1$ after the scalars disappear. Only one denominator
ideal is needed.

At each conjugate pair truncate the absolute signed mismatch to
$\lfloor Y/p\rfloor$. The total clipped weight is at most
$$
 \frac{N}{2}\sum_{\substack{p\le Y\\p\equiv1\bmod q}}
     \frac{Y\log Y}{p}\le\frac{NY\log Y}{2q}(1+\log(Y/q))\quad(Y\ge q)
$$
by summing over integers $1+jq$. Thus for fixed $0<\varepsilon<1$
the lower bounds (9) survive up to $o(Nn/W)$ after subtracting
this clipped part for $Y=q^{3-\varepsilon}$. One needs larger
primes or higher multiplicities somewhere, even at the identity
orientation.

There are two important qualifications. First, (9) includes primes
that split modulo $q$ but not modulo $q^2$. The result in the last
section of #897 restricts to the smaller set $p\equiv1\bmod q^2$
and permits one exceptional orientation. We do not remove that
exception on the smaller set. Second, at a fixed prime the half sum
of absolute differences in $C'_t$ is congruent modulo two to
$v_p(R_qR_{q^2})$: group conjugate pairs and use $|x-y|\equiv x+y$
for integers. Under the square hypothesis this half sum may
therefore be a large even integer. Neither (9) nor (3) rules that out.

## 6. A growing cofactor, with arbitrary orientations

Take $Q=q^{2\nu}$, $\nu\ge1$, $D=Q$, and $n=BQ$ with $B$ odd,
$q\nmid B$. For each $v\mid B$ choose independently $t_v\in G$.
For a nonempty subset $S$ of the divisors of $B$ form
$$
 x=\prod_{v\in S} t_v z_{Qv},\qquad
 E=\mathcal N\big((x)((x)+(\bar x))^{-1}\big).
$$
Let $E_*$ be the part supported on $p\equiv1\bmod Q$.
As $\sum_{v\mid B}\varphi(v)=B$, for $W\le Q/64$ we may apply (5)
to $\alpha=x^\Delta$ with each nonzero coefficient $t_v\Delta$.
It is nonzero in the group ring since $\Delta(\xi)\ne0$.
As in (9), $\log\mathcal NI\le(W/2)\log E_*$. Consequently
$$
                      \log E_*\ge \frac{2N}{3W}(\log P_1-\log 2).   \tag{10}
$$
This is uniform in $B$, the subset and the rotations. Put
$V=\prod_{1<d\mid n,\ Q\nmid d} R_d$, using $R_d$ also for the
ordinary absolute cyclotomic resultant outside the selected group.
Then $\log V\le(1+o(1))n^2/q$ by the archimedean bound and
$\sum_{d\mid n/q}\varphi(d)=n/q$.
For $q\to\infty$, if $BW=o(q)$ then
$$
 \log\frac{E_*}{\gcd(E_*,V)}
                 \ \ge\ (1/3-o(1))\,\frac{n\varphi(Q)}{W}.          \tag{11}
$$
For example $B=b^2$ with $b\le q^{1/2-\varepsilon}$ suffices,
without bounding $\omega(q-1)$ or $\omega(b)$.
[PR #1020](https://github.com/porarrirr/yamamura-conjecture/pull/1020)
has a different dependence on a *fixed* bound on $\omega(q-1)$
when $b$ is fixed. Neither proof is needed for the other.

With all $v\mid B$ selected, the full product is $V$ times the
absolute norm of $x$. Passing to $E_*$ removes even depths at each
retained prime, so a square full product would make the integer in
(11) a square for every choice of rotations. Rotations are fixed
across primes. The unresolved step is to exclude simultaneous
pairing and repetition in these rational valuations.

## 7. An explicit range and reproducible examples

All three tests (4) hold for **every** $n\ge10^{12}$, which includes
the whole residual range of the repository. Here are details using the
elementary estimate in [§5 of #1009](https://github.com/porarrirr/yamamura-conjecture/blob/dbd7b31de9633278e2cae0765dd31cb4bf50d9bd/research/strategies/split-order-intersections.md).
Write $\theta(x)=\sum_{p\le x}\log p$ and
$\psi(x)=\sum_{p^j\le x,\ j\ge1}\log p$. For $F(x)=\log(\lfloor x\rfloor!)$ put
$$
 T(x)=F(x)-F(x/2)-F(x/3)-F(x/5)+F(x/30).
$$
The weight of $p^j$ in this sum is $w(\lfloor x/p^j\rfloor)$ with
$w(b)=b-\lfloor b/2\rfloor-\lfloor b/3\rfloor-\lfloor b/5\rfloor+\lfloor b/30\rfloor$.
Checking residues modulo 30 gives only 0 or 1, with 1 at $1,\ldots,5$.
Thus $\psi(x)-\psi(x/6)\le T(x)\le\psi(x)$.
Integrating $\log t$ bounds $|F(x)-x\log x+x|$ by $1+2\log x$
for $x\ge1$, and by 1 below 1. Consequently for $x\ge1$,
$$
 |T(x)-cx|\le 5(1+2\log x),\qquad
 c=\frac{\log 2}2+\frac{\log3}3+\frac{\log5}5-\frac{\log30}{30}
       \in(0.920,0.922).
$$
For the interval, expand $\log a$ at $t=(a-1)/(a+1)$ for $a=2,3,5$
using $2\sum_{i=0}^{15}t^{2i+1}/(2i+1)$ with error at most
$2t^{33}/(33(1-t^2))$. Iterating the bound at $x,x/6,\ldots$ gives
$$
 cx-5(1+2\log x)\le\psi(x)
 \le (6c/5)x+5(1+2\log x)(1+\log x/\log6).
$$
Since $\psi(x)-\theta(x)\le\sqrt{x}\log x$, we obtain
$0.919x\le\theta(x)\le\psi(x)\le1.108x$ for $x\ge10^{11}$
(the relative errors decrease there). Removing primes dividing $n$
costs at most $\log n$ in each band. Thus
$\log P_1\ge0.365n-\log n$ and
$\log P_2\ge(0.919/2-1.108/3)n-\log n>0.09n$.
Also $\log L=\psi(n)$ and $1+\sum_{i\le n}1/i\le2+\log n$,
proving (4).

For example let $n=3^K$, $K$ even and at least 32,
$a=\lceil K/4\rceil$, $D=3^a$, $s=K-a+1$, $W=4$. Let $b$ be
the least integer with $3^b\ge256s$ and put $r=K-a-b>0$.
For $d=3^j$, $a\le j<K-b$, we have $H_d\ge3^{K-j-b}$.
Multiplying and using $1+n<3^{K+1}$ in (1) yields
$$
                    h\ge 1+\left\lfloor\frac{r(r+1)}{2(K+1)}\right\rfloor .
$$

| $K$ | $a$ | $b$ | distinct rational primes guaranteed |
| ---: | ---: | ---: | ---: |
| 32 | 8 | 8 | 5 |
| 2432 | 608 | 12 | 676 |
| 44358 | 11090 | 15 | 12465 |

These numbers come from a bound for every such exponent. They
involve no calculation of a resultant of degree $3^K$ and make no
claim about whether a given root passes the second-band test.
In particular, [#1021](https://github.com/porarrirr/yamamura-conjecture/pull/1021)
studies ranks **in characteristic two**, with different ranges and
quantifiers. The bound (1) is in characteristic zero throughout.

The check below also tests the connection between the signed columns
and the actual full product at six specified pairs $(n,p)$.
For $n=81$ take $D=3$ and $(p,d)=(2791,9),(109,27),(163,81)$.
For $n=225$ take $D=5$ and $(p,d)=(71,5),(31,15),(61,15)$.
Compute all $R_j$ for $1<j\mid n$ over the integers. Each displayed
$p$ has depth one at the indicated $d$ and zero everywhere else.
Independently multiply the conjugates over $K$ modulo $\Phi_j$ for
$D\mid j\mid n$, express the result in the power basis of $K$, and
evaluate at all primitive $D$th roots modulo $p^2$. At each target
the resulting row has just one 1 and otherwise zeros. In particular
its projection at $\xi$ is nonzero. The two primes at $d=15$ have
the same row, illustrating why counting rows need not compute rank.
Both degrees are in the known prefix and below the range of (4).

Run from the repository root with Python 3.12.16, SymPy 1.14.0 and
the pinned Lean 4.36.0 toolchain.

~~~sh
python3 Yamamura/Research/check_split_prime_packing.py
lake build Yamamura.Research.SplitPrimePacking
python3 scripts/verify.py --report .lake/packing.json
~~~

## 8. Doubling the leading coefficient for ordinary rational valuations

For comparison, [#922, §§1–3](https://github.com/porarrirr/yamamura-conjecture/blob/e932865e74e85bdf2a23f41ea9ac687bbac67e21/research/strategies/pointwise-conductor-rank.md)
counts possible values on independent rows. Packing using (8) replaces
a radius of order $n^2$ in this count by one of order $n$. For
$D>3$ in §1, taking every multiple gives
$$
 h\ge \frac{\tau(n/D)}2\left(1-\frac{\log D}{\log n}\right)
                    -o(\tau(n/D)).
$$
For $D=3$ the same statement has an additional loss of at most 1
for the omitted conductor. In particular for any $n=q^K$ with
$K\to\infty$ and any fixed $0<\delta<1$ we can take
$D=q^{\lceil(1-\delta)K\rceil}$, obtaining at least
$(\delta^2/2-o(1))K$ different primes $p>n^{1-\delta}$ matched to
different conductors. The corresponding coefficient in #922 is
$\delta^2/4$.

There is also a version with no choice of subfield. For any nonempty
set $\mathcal T$ of $s$ divisors $d>1$ of the same odd $n\ge10^{12}$,
put
$$
 V=(v_p(R_d))_{p,\ d\in\mathcal T},\qquad
 r=\operatorname{rank}_{\mathbb Q} V,\qquad
 J_d=\left\lfloor\frac n{64s\varphi(d)\log n}\right\rfloor.
$$
Here all primes and the ordinary **rational** valuations are used.
Then
$$
        (1+n)^r\ \ge\ \prod_{d\in\mathcal T}(1+J_d).                \tag{12}
$$
Thus on taking all nontrivial divisors, including 3 whenever present,
$$
 r\ \ge\ \frac{\tau(n)}2-1-
            O\left(\frac{\tau(n)\log(2\tau(n)\log n)}{\log n}\right).
                                                                    \tag{13}
$$
As $\tau(n)\to\infty$ through odd squares, the lower bound is still
$(1/2-o(1))\tau(n)$ after removing all $p\mid n$. Indeed those rows
cost at most $\omega(n)=o(\tau(n))$ since $\tau(n)\ge3^{\omega(n)}$.
In particular a matching at this scale exists with no splitting
condition. These claims apply to the fixed polynomial of the repository.

For the proof take integers $0\le c_d\le J_d$ and the points
$$
 x(c)=\frac{8}{n}\left(\sum_d c_d v_p(R_d)\log p\right)_p
$$
in the sum norm. They have norm at most $n$, using (4). For two
different choices let $u_d=c_d-c'_d$, $B=\prod R_d^{u_d}$ and
$w=\sum_d\varphi(d)u_d$. We have
$\sum_d\varphi(d)|u_d|\le n/(64\log n)$. We prove
$$
                     \sum_p |v_p(B)|\log p\ \ge n/4.              \tag{14}
$$

If $w\ne0$, the integrand in
$$
 A(z)/L=1+\int_0^1 (1-x^n)\frac{z}{1-xz}\,dx,\qquad z^n=1,\ z\ne1
$$
has real part at least $-1/(1+x)$. Thus
$1-\log2\le |A(z)/L|\le 2+\log n$.
It follows that $|\log B-w\log L|\le n/64$.
Use $\log L\ge\log P_1\ge n/3$ and the triangle inequality to get (14).

Suppose $w=0$. We first show $B\ne1$. An equality would give, by
clearing the relation and reducing at each $p\mid P_2$ as in §2,
$$
 \prod_d\Phi_d(-2)^{u_d^+}\equiv
 \prod_d\Phi_d(-2)^{u_d^-}\pmod {P_2}.
$$
The scalar cancels because $w=0$, and the product of the primitive
$d$th roots is 1. Each side is positive and at most
$3^{n/(64\log n)}<P_2$ by (4), hence equality would hold in the
integers. For the largest active $d>3$ use the primitive prime in
§2 to contradict this. If the only active index is 3, already $w\ne0$.
This is the short-relation argument of #922.

Now every prime in $P_1$ is coprime to all $R_d$, and reduction
there gives $R_d\equiv(L/p)^{\varphi(d)}\pmod p$. In lowest terms
$B=b_1/b_2$ with $b_i>0$, so $P_1\mid b_1-b_2\ne0$. Therefore
$\log b_1+\log b_2\ge\log P_1\ge n/3$, proving (14) also in this case.
The new point is that the separation survives cancellation of arbitrary
common divisors between numerator and denominator.

The points are consequently separated by at least two. Their real
span has dimension at most $r$ by diagonal scaling, so §4 with $f=1$
gives (12). Use $\varphi(d)\le d$ and
$\prod_{d\mid n}d=n^{\tau(n)/2}$ to get (13).

### Why doubling the rank does not settle the parity question

An abstract matrix with *all* its columns independent and a zero
total modulo 2 is possible even with only entries 0 and 1. For any
odd number $k\ge3$ of columns take the identity plus the permutation
matrix of a single $k$-cycle. Its determinant has absolute value two,
each column contains a pair of ones, and every row sum is two.
In characteristic two its kernel is precisely the span of the all-ones
vector. A matching and even independence of every proper subset modulo
two are therefore consistent with the sole obstruction that matters
here. This is a linear algebra example only. No arithmetic realization
at a residual degree is asserted.
