# Odd valuation support on conductors containing a majority of the primes

Research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
[Lean](../../Yamamura/Research/OddOrderMajority.lean) ·
[integer checks](../../Yamamura/Research/check_odd_order_majority.py).
The finite weighted count below is kernel-checkable. All asymptotic claims
and applications to the actual resultants are paper candidates.

## 1. A common exceptional set for many conductors

Let $m\ge3$ be odd, $n=m^2$, $L=\log m$, $k=\omega(m)$,
$R=\operatorname{rad}(m)$ and $W=n/R$. Write $F(x)=\operatorname{ord}_n(x)$
for units, and, with the same degree and constant term at every conductor,
$$
 V_d=\operatorname{Res}\left(\Phi_d,\operatorname{lcm}(1,\ldots,n)
      \left(1+\sum_{i=1}^n X^i/i\right)\right),\qquad 1<d\mid n .
$$
These are positive by nonvanishing and complex conjugation.
For each prime $p\nmid n$ define
$$
 M_p=\operatorname{lcm}\{d:1<d\mid n,\ v_p(V_d)\text{ odd}\}
$$
with empty lcm one. The union of primes dividing these conductors
matters even if no single conductor contains them all.

Fix $1/2<\rho\le1$. Put
$D=\log2-H(\rho)$ where $H(t)=-t\log t-(1-t)\log(1-t)$
with $0\log0=0$. Fix $a,c\ge0$ with
$$
                         c(a+c)<D .
$$
For some $\eta>0$, uniformly for all sufficiently large odd $m$,
$$
 \sum_{\substack{p\nmid n,\ p\ge n e^{-a\sqrt L}\\
                 p F(p)\le n e^{c\sqrt L}\\
                 \omega(M_p)\ge\rho k}}\log p
        \ll m e^{-\eta\sqrt L}.                                      \tag{1}
$$
For any fixed $b$ with $c/D<b$ and $b(a+c)<1$, the last
restriction can be dropped altogether when $k\le b\sqrt L$.
No zero hypothesis enters (1). In particular it applies to all odd
valuations on the union of conductors with $\omega(d)\ge\rho k$.
For $p\nmid n$, $F(p)\le (n/d)\operatorname{ord}_d(p)$ by reduction
of unit groups. Thus (1) also covers tests
$p\operatorname{ord}_d(p)\le d e^{c\sqrt L}$ at any divisor $d$,
even a different one from those witnessing the majority.

[PR #998 `1](https://github.com/porarrirr/yamamura-conjecture/blob/6cd241a80c37e0ab42f026aa48ebc5eeff568b1b/research/strategies/lifted-order-sieve.md)
treats $p>n$ and $n/d\le L$ with $c<\sqrt{\log2}$.
Here the admissible $c$ depends on the requested proportion, with the
same endpoint for $\rho=1,a=0$. There is no cofactor bound.
For $1/2<\rho<2/3$ all but an exponentially small proportion in $k$
of the columns qualify. For example $\rho=3/5$, $a=c=1/10$ work
since $D=0.0201355\ldots>0.02$.
[PR #973](https://github.com/porarrirr/yamamura-conjecture/blob/c1aa5fd5988a73d31e6ac2bb842a9304a4aa4f4d/research/strategies/granville-conductors.md)
uses a majority test to discard primes near the **root** $m$.
Here we combine the test with the lift compression in
[PR #982](top-odd-order.md) near and above the **degree** $n$.
For bounded $k$ the stronger full-range result of #998 `2a applies.

## 2. Finite count and proof of (1)

For a positive integer $T$ let $h(T)=\#\{v\mid W:v\le T\}$.
Take any set $S$ of positive integers prime to $n$ with
$F(x)\le T$, $xF(x)<Cn$, for positive integral $C$.
Suppose each $x$ has odd order modulo at least $s$ distinct primes
of $m$. For all integers $A\ge B\ge1$,
$$
 2^k |S| A^s B^{k-s}\le (A+B)^k R h(T) C.                            \tag{2}
$$
In Lean, `count` allows arbitrary positive annihilating exponents and
an arbitrary finite list of allowed gcds. Take $P$ to be the set of
primes of $m$. The finite theorem even permits a different odd
annihilating exponent at each successful coordinate of each $x$.

Indeed modulo each $r\mid R$ give residues with an odd annihilating
exponent weight $A$ and the others weight $B$. Of $z,-z$ at most
one can succeed, by raising both equations to the common odd product
of their exponents. The sum of weights is at most $r(A+B)/2$
including the zero residue (`local_sum`). Multiply across coordinates.
Each selected residue modulo $R$ has weight at least $A^s B^{k-s}$
and different residues have different coordinate vectors (`tail`).
For each residue there are at most $C h(T)$ lifts by
[TopOddOrder.count](../../Yamamura/Research/TopOddOrder.lean):
record $v=\gcd(F(x),W)$ and $\lfloor xv/n\rfloor$. Two entries with
the same residue and $v$ have the same $xv$ modulo $n$ by local
lifting of exponents. The quotient then determines $xv$, hence $x$.

Take $s=\lceil\rho k\rceil$. Optimizing (2) at $A/B=\rho/(1-\rho)$
by rational approximation, or taking a limit to infinity for $\rho=1$,
gives
$$
 |S|\le C R h(T)e^{-Dk}.                                             \tag{3}
$$
The application uses [#991, order_dvd](https://github.com/porarrirr/yamamura-conjecture/blob/4328b975a6a5e5f7bdfe06519f1a58c175cc91d9/Yamamura/Research/CyclotomicValuationOrder.lean):
for $r\mid d$ prime, $p\nmid n$, the order modulo $r$ divides
$v_p(V_d)$. For each $r\mid M_p$ choose one such odd valuation.
This proves the premise of (2) without taking a union over $d$.

An alternative bound needing no local successes is
$$
 |S|\le C h(T) T^{k+1}.                                              \tag{4}
$$
For each $1\le f\le T$, the polynomial $X^f-1$ has at most $f$
roots at each prime, hence at most $f^k$ residues modulo $R$.
Use the same compression on the union.

Take $C=\lfloor e^{c\sqrt L}\rfloor+1$ and
$T=\lceil e^{(a+c)\sqrt L}\rceil$. For $k\le b\sqrt L$, (4) and
$h(T)\le T$ give $\log |S|\le b(a+c)L+O(\sqrt L)$ for nonempty $S$.
Otherwise $h(T)=e^{o(k)}$ uniformly. Indeed for every fixed
$0<z<1$,
$$
 h(T)\le T^z\prod_{r\mid R,\ r\ {\rm prime}}(1-r^{-z})^{-1}
 \le T^z\exp(O_z(k^{1-z})),
$$
by $r_i\ge i+1$ for the ordered primes. Divide the logarithm by $k$
and let $z$ decrease to zero after taking the limsup. Thus (3) saves
$\exp((D-c/b-o(1))k)$ relative to $m$. Each $\log p=O(L)$, proving (1).

## 3. A wider interval below the degree

One can replace $(a\sqrt L,c\sqrt L,\eta\sqrt L)$ in (1) by
$$
 (a\sqrt{L\log L},\,c\sqrt{L/\log L},\,\eta\sqrt{L/\log L})
$$
whenever some $b>0$ satisfies
$$
 ab<1,\qquad 2a/b<1/2,\qquad H(2a/b)+c/b<D .                        \tag{5}
$$
This includes positive $a,c$ for every $\rho>1/2$.
For $k\le b\sqrt{L/\log L}$ use (4), giving exponent
$abL+o(L)$. Above that threshold $\log T/(k\log k)\le 2a/b+o(1)$.
For fixed $t>0$ set $z=t/\log k$. If $r^u\parallel m$,
$$
 r^{1-u}\sum_{j=0}^{2u-1} r^{-jz}
 \le r^{1-u}u(1+r^{-z})\le1+r^{-z}.
$$
Consequently
$$
 \frac{R}{m}h(T)\le T^z\prod_{r\mid R,\ r\ {\rm prime}}(1+r^{-z})
 \le \exp\big(k((2a/b)t+\log(1+e^{-t})+o(1))\big).
$$
For the last step discard the first $k/\log k$ primes at cost
$e^{o(k)}$ and use $r\ge k/\log k$ on the rest. Minimize over
fixed $t>0$ to obtain $H(2a/b)$ in the exponent per prime,
using a sufficiently large fixed $t$ if $a=0$. Now apply (3).
The factor $R/m$ pays for repeated prime powers here.

## 4. Rank and necessary cancellations

For this section assume RH and quadratic Dirichlet GRH, with the
smoothed explicit formula of [#982 `5](top-odd-order.md).
Use either window above. Delete the prime rows in that window
(the two inequalities on $p$ and $pF(p)$, with $p\nmid n$)
from the matrix $(v_p(V_d)\bmod 2)$. On the columns
$\omega(d)\ge\rho k$ this preserves **every** linear relation and
creates none. For the small-$k$ case in the corresponding proof,
the same holds on all columns. Indeed any nonsquare subproduct has
odd valuations of total log weight at least $c_0m$ for some absolute
$c_0>0$: at primes in $(3n/4,9n/10)$ all the resultants are square
units, and the explicit formula applied to the quadratic character
of the squarefree part gives this lower bound as in #982. The
discarded odd support has weight $o(m)$ by (1) or (5). This uses
the weight only on the columns in question.

For $1/2<\rho<2/3$ the loss in **full matrix rank** is at most
$$
                 \tau(n)\exp(-2(2/3-\rho)^2 k)                         \tag{6}
$$
and zero in the small-$k$ case. A uniform random divisor of $n$
includes each prime independently with probability $2u/(2u+1)\ge2/3$
for $r^u\parallel m$. Hoeffding's inequality gives (6) by counting
the omitted columns. Equivalently use the binomial generating function
with negative exponent and $D(\rho\Vert 2/3)\ge2(2/3-\rho)^2$,
which follows by two differentiations. In particular the rank loss
divided by $\tau(n)$ is exponentially small in $\sqrt L$ in (1),
or in $\sqrt{L/\log L}$ in (5), uniformly in $m$.

**A simultaneous consequence.** Let $k\to\infty$, $K=\log\tau(n)$,
$J=\log K$, and $\gamma<(5/3)\log2-\log3$. The rank lower bound
of [#973, Retaining only primes well above the root](https://github.com/porarrirr/yamamura-conjecture/blob/c1aa5fd5988a73d31e6ac2bb842a9304a4aa4f4d/research/strategies/granville-conductors.md#retaining-only-primes-well-above-the-root)
survives the **simultaneous** removal of $p\le m e^{\gamma k}$
and the chosen window. More precisely there is a collection of
$r$ independent conductors after these deletions with
$$
 \log r\ge K-\left(\frac{3\log3}{4}+o(1)\right)\frac K{J^2}.           \tag{7}
$$
Use the collection from that proof with caps $A=2$ and $L_{\rm cap}=1$.
Its condition (1) there reads
$\omega(d)\log2\ge(2/3)k\log2-\epsilon k$. Choose $\epsilon>0$
sufficiently small for both $(2/3)-\epsilon/\log2>\rho$ and
$\gamma<D(2/3\Vert1/2)-2\epsilon$. Each nonempty subproduct is
nonsquare by the second-band argument of #973 (using the primitive
odd valuation theorem there). The first-band weight is at least $c_0m$,
while the two deletions each cost $o(m)$ on these columns by #973 and
the present estimate. This argument uses the selected columns and
their log weight, not subtraction of rank estimates on different matrices.

In particular, if the full discriminant is square, the surviving rows
must supply at least $r$ **distinct shared primes**: choose a nonsingular
minor on the selected columns. Each of its prime rows is nonzero and
has even sum over all conductors by the full-product identity. Also
each nonempty subset of the selected columns shares odd valuations
of weight $\ge c_0m/2$ with its complement outside both deletions.
This does not contradict simultaneous cancellation. It gives no
pointwise nonsquareness of the full product and does not resolve #871.

## 5. Reproduction and scope

From the root, run

```sh
lake build Yamamura.Research.OddOrderMajority
python3 Yamamura/Research/check_odd_order_majority.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/majority.json
```

The [check](../../Yamamura/Research/check_odd_order_majority.py)
uses CPython 3.12.16 and its standard library. For all 99 odd
$3\le m\le199$ it exhausts integers $x\ge n/2$ prime to $n$ with
$xF(x)<6n$, checking 2,285 tags for injectivity within each root
and (2) at all $0\le s\le k$ for four weight pairs. For the product
of the first 120 primes congruent to 3 modulo 4 (1,055 bits), it
counts the 162 divisors of $W$ through 1,000 in two ways.
At $s=80$, $A=2$, $B=1$, $C=2$, $T=1000$, (2) bounds the count
by $0.362324m$ and the eligible conductors number more than half
of all divisors. These are tests of the finite estimate. They do not
count new symmetric groups or certify asymptotic constants.
