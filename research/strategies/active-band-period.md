# Small local squares and independent discriminant signs in a prescribed root interval

For [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871), write
$F_n=1+\sum_{j=1}^n X^j/j$, $A_n=\operatorname{lcm}(1,\ldots,n)F_n$,
$R_d(n)=\operatorname{Res}(\Phi_d,A_n)$ for $1<d\mid n$, and
$D_n=\operatorname{disc}(F_n)$. At an odd prime $p\le n$ the leading
digit is $b_p(n)=\lfloor n/p^{\lfloor\log_p n\rfloor}\rfloor$.
For a nonzero rational number of even $p$-valuation, its sign at $p$
means the Legendre symbol of its unit after removing the power of $p$.

## The pointwise limits of small-prime detection

Fix an integer $h\ge1$ and $0<\epsilon<1$. Put $X=\log T$ and
$J=[T,T(1+X^{-2})]$. Suppose $J^2$ lies in a strict third-quarter
block $(3\cdot2^{a-1},7\cdot2^{a-2})$. Every sufficiently large block
contains such intervals. There is a constant $c=c(h,\epsilon)>0$ such that
with
$$
 Z=c\sqrt{X\log X},\qquad
 Y=cX(\log X)^2/\log\log X,\qquad k=\lfloor cX/\log X\rfloor,
$$
one can select $k+1$ common second-band primes $p_1,\ldots,p_k,p_*$, each of size $X^{200+o(1)}$.
For **every** prescribed vector in $\{-1,+1\}^k$, at least
$\gg_{h,\epsilon} T^{1-\epsilon}$ distinct squarefree odd roots
$m\in J$ have all the following properties.

* $m$ has exactly $h$ prime factors. Each is comparable to $T^{1/h}$.
* Every one of the $3^h-1$ integer packets $R_d(m^2)$ is a square unit
  in $\mathbb Q_p$ at every prime $p\le Z$, and at every $Z<p\le Y$
  with $b_p(m^2)\le3$.
* The sign of the actual discriminant at $p_j$ is the prescribed entry.
  Its sign at $p_*$ is always negative. All these primes have even discriminant
  valuation. The common negative sign proves nonsquareness over $\mathbb Q$, hence
  the full symmetric Galois group for every selected degree.

In particular even the use of *all* local tests through $Z$, supplemented by
the first three leading bands through $Y$, misses these roots. Choosing
one root for each vector with exactly one negative entry gives $k$ independent
rational discriminant squareclasses, including when all roots must be prime.
The all-positive prescription at $p_1,\ldots,p_k$ also has this common negative witness.
The construction has no implication that a prescribed root with an unknown
global squareclass lies in any of these progressions.

The new estimates below compress the common period for all the admitted primes.
The $c\log T$ second-band condition of [#928](https://github.com/porarrirr/yamamura-conjecture/pull/928)
is compared at the same root scale. The semiprime study [#932](https://github.com/porarrirr/yamamura-conjecture/pull/932)
also treats the moving ramified places. Here the moving prime factors are
unrestricted as local places. [#934](https://github.com/porarrirr/yamamura-conjecture/pull/934)
constructs a larger rank for composite roots using positive odd valuations.
Here the entries are unit characters, and arbitrary sign patterns and prime
roots are included. The analytic construction is a paper proof candidate.

## 1. The local period

Let $e=\lfloor\log_p n\rfloor\ge1$ and $b=b_p(n)$. The polynomial
$p^e F_n$ has integral coefficients at $p$. Precisely the terms indexed
by $s p^e$ for $1\le s\le b$ survive reduction, giving $H_b(X)^{p^e}$ for
$H_b(X)=\sum_{s=1}^b X^s/s$ in $\mathbb F_p[X]$. Multiplying back by
$\operatorname{lcm}(1,\ldots,n)/p^e$ multiplies each resultant by a unit
raised to the even power $\varphi(d)$. Forming a resultant with a monic
polynomial commutes with reduction, including a degree drop in its second
argument. Raising $H_b$ to $p^e$ raises the resultant to $p^e$ and fixes
its value in $\mathbb F_p$.

For each possible digit $b$ and each distinct irreducible factor $G\ne X$
of $H_b$, include $p^{\deg G}-1$ in a common least common multiple. Include
$p$ as well when $H_b(1)=0$. If every prime factor $q$ of $m$ is $1$ modulo
this period, then every root $x$ of $H_b$ satisfies $x^q=x$. At the root
$x=1$ one also has $q=1$ in the coefficient field. For each $s\mid m^2$,
$G_s(x)=\sum_{i=0}^{s-1}x^i=1$. This follows from $x^s=x$ when $x\ne1$
and from $s=1$ in the field when $x=1$. Since $G_s=\prod_{1<d\mid s}\Phi_d$,
induction on divisors gives $\Phi_d(x)=1$ for each $d$ separately.
The resultant of $\Phi_d$ with $H_b$ is then $\operatorname{lc}(H_b)^{\varphi(d)}$,
including multiplicities and the root at zero. It is a nonzero square.
Hensel's lemma lifts the square unit at odd $p$. The fixed-point and
resultant steps, including descent from a splitting field, are checked in
[ActiveBandPeriod.lean](../../Yamamura/Research/ActiveBandPeriod.lean).

At $p=2$ the strict third quarter gives a separate mod-8 computation. Put
$V=2^{a-2}$. The reduction of $2^a F_n$ is
$P(X^V)$ with $P=4X+2X^2+4X^3+X^4+4X^5+6X^6$. Powering by $V$
permutes the primitive $d$-th roots. Write $P/X^4=1+2U$, where
$U=2X^{-3}+X^{-2}+2X^{-1}+2X+3X^2$. All prime factors of $d$ exceed
5. Hence the primitive-orbit trace of $X^j$ is $\mu(d)$ for
$0<|j|\le4$. The trace of $U$ is $10\mu(d)$. Modulo 2 the second
elementary symmetric sum is that of $X^{-2}+X^2$, whose exact value is
$2\mu(d)^2-\varphi(d)-\mu(d)$ by the trace-of-square identity.
Thus the norm is $1+20\mu(d)+4(2\mu(d)^2-\varphi(d)-\mu(d))\equiv1\pmod8$.
The norm of $X^4$ is 1 and the odd scaling unit has even exponent.
This is the calculation in [#932, section on the dyadic place](https://github.com/porarrirr/yamamura-conjecture/blob/394823ae039a92720e7a01ec501afcc6638fe787/research/strategies/ramified-semiprime-obstruction.md).
Its trace argument requires only the displayed condition on the prime factors.

## 2. Prime powers in a common interval

Here are details of the discrepancy and sieve estimates for the period size.
They use closed upper windows, so a boundary point does not invalidate them.
Let $t=2\log T$. In either of the following estimates let $W$ grow with
$T$, put $L=\log W$, and restrict to $W/L^3\ll u\le W$.
Work in a dyadic segment $u\le v<2u$. Truncation at $W$ only reduces
the upper bounds.

1. For $W=Y$, let $1\le a\le L^3+1$, let $s=\pm1$, and put $v=az+s$.
   For any interval on $\mathbb R/\mathbb Z$ of length $\le C/L$ the number
   of pairs of primes $z,v$ with $\{t/\log v\}$ in it is
   $\ll_C (a/\varphi(a))u/(aL^3)+O(W^{0.99})$, uniformly in the interval.
2. For $W=Z$ and $v=z$, the number of primes in such a strip is
   $\ll_C u/L^2+O(W^{0.99})$. This version will be used for strips at every
   fractional height, including near 1.

To see this, first count *integers* $z$ in any one residue class modulo
$d\le W^{0.002}$. Write $z=dj+r$ and put $N_0=u/(ad)$ in the first
case, $N_0=u/d$ in the second. Up to endpoint errors there are $N_0$
terms. For $1\le l\le W^{0.02}$ use the phase $f(j)=lt/\log v$.
On the dyadic segment its second derivative has constant sign and size
comparable to $lt/(N_0^2 L^2)$, and its third derivative has constant
sign and size comparable to $lt/(N_0^3 L^2)$. These follow by
differentiating $1/\log v$ with uniform comparison constants.

In the first regime $t=W^{1+o(1)}$. The second derivative test bounds
each exponential sum by $O(\sqrt{lt}/L+N_0 L/\sqrt{lt})=O(W^{0.53})$.
In the second $t=W^{2+o(1)}$. With $\lambda\asymp lt/(N_0^3L^2)$,
the third derivative bound is
$O(N_0\lambda^{1/6}+N_0^{1/2}\lambda^{-1/6})=O(W^{0.86})$.
Indeed $W^{0.997-o(1)}\le N_0\ll W$ in that regime. These are
the standard second and third derivative tests in [Elkies, *Exponential sums III*](https://people.math.harvard.edu/~elkies/M259.02/vdc.pdf).
Erdős–Turán with truncation $\lfloor W^{0.02}\rfloor$ therefore counts
each strip of length $\beta$ on each progression as
$\beta N_0+O(W^{0.981})$, allowing for the endpoint and logarithmic
losses. A strip crossing zero is split into two parts.

Apply the Selberg upper-bound sieve to the integers in the strip. Each
squarefree divisor $d$ requires $\rho(d)$ classes for divisibility of
$z(az+s)$, or of $z$ in the second case. In the pair case $a$ may be
assumed even since both primes exceed 2. Then $\rho(\ell)=2$ off $a$ and
$\rho(\ell)=1$ on $a$. The single-prime case has $\rho(\ell)=1$ throughout.
Multiplicity is given by CRT. Take sieve level parameter $R=W^{0.001}$.
For $d\le R^2$ the remainder is $O(\rho(d) W^{0.981})$. The total
Selberg error is $O(W^{0.981}\sum_{d\le R^2}6^{\omega(d)})=O(W^{0.99})$,
using $6^{\omega(d)}\ll_\eta d^\eta$ for fixed $\eta>0$.
The main term is $\beta u/a$ (or $\beta u$) divided by the squarefree
sieve denominator $G(R)$. To lower-bound it, restrict the Euler product
to $\ell\le R^{1/8}$ with local weight
$\rho(\ell)/(\ell-\rho(\ell))$. The expected $\log d$ under its
product weights is $\sum \rho(\ell)\log\ell/\ell\le(1/4)\log R+O(1)$,
so at least half the weight lies at $d\le R$ for large $R$.
Mertens' formula gives $G(R)\gg L^2\varphi(a)/a$ for pairs and
$G(R)\gg L$ for single primes. This proves both strip estimates.
The sieve with remainder $\sum_{d\le R^2}3^{\omega(d)}|r_d|$ is stated
in [Elkies, *Introductory sieve theory*, Selberg's theorem](https://people.math.harvard.edu/~elkies/M259.02/sieve.pdf).

## 3. Two uniform bounds on the common period

First consider every $p\le Z$, with all its leading digits for $n\in J^2$.
Put $v_p=p^{\{t/\log p\}}$. The relative width of the degree interval is
$O(X^{-2})$. Before crossing a power of $p$ the real leading coefficient
varies by $O(p X^{-2})<1$. If a power is crossed, the new digit is 1.
There are at most three digits and each is $O(v_p+1)$. For a digit $b$
the sum of degrees of the distinct nonzero-root factors of $H_b$ is at
most $b-1$. It follows that the log of the common period here, including
each $p$ if needed for the scalar at 1, is bounded by
$$
 C\sum_{3\le p\le Z}(1+v_p)\log p\ll Z^2/\log Z.
$$
For the last inequality, primes $p\le Z/(\log Z)^3$ cost
$O((Z/(\log Z)^3)^2)$ by Chebyshev. On the remaining dyadic segments
divide $[0,1)$ backwards from 1 into strips of width $1/\log Z$.
On strip $j$ starting with $j=0$, $v_p\le 2u e^{-j/2}$ for large
$Z$. The single-prime estimate of §2, multiplied by this bound and
$\log Z$, gives $O(u^2/\log Z+u Z^{0.99}\log Z)$ for the segment.
Geometric summation proves the claim.

For $Z<p\le Y$ only $b=2,3$ requires adding an order. For $b=1$
the only harmonic root is 0. If $b\in\{2,3\}$ somewhere on $J^2$,
some power $p^e$ lies between $T^2/4$ and $T^2(1+X^{-2})^2/2$,
with endpoints enlarged if necessary. Hence $\{t/\log p\}$ is within
$O(1/\log p)$ of zero on the circle. All roots of $H_2,H_3$ belong to
$\mathbb F_{p^2}$, so $p^2-1$ suffices. The only possible exceptional
scalar primes at $x=1$ are 3 and 11. Add both to the modulus.

For each of the two signs, let $M_\pm$ be the lcm of $p\pm1$ over these
active primes. Write $L=\log Y$. The contribution of primes
$\ell\le Y/L^3$ to $\log M_\pm$ at their first power is $O(Y/L^3)$.
All higher powers contribute $O(\sqrt Y\log^2 Y)$ in total.
A larger prime divisor $\ell$ forces $p=a\ell\mp1$ with $a\le L^3+1$.
In each dyadic segment the pair estimate of §2 applies with the same
$O(1/L)$ circle strip for every such $p$. Sum the estimates over
segments and $a$, counting duplicates on the upper side. The main
term uses $\sum_{a\le L^3+1}1/\varphi(a)\ll\log L$, which follows by
expanding $a/\varphi(a)=\sum_{d\mid a}\mu^2(d)/\varphi(d)$. Each
$\ell$ has weight at most $\log(2Y)$. This gives
$$
 \log(M_-M_+)\ll Y\log\log Y/(\log Y)^2 .
$$
The lcm of all $p^2-1$ divides $M_-M_+$. Combining the two estimates
and adding 2 gives an integer $M$ sufficient for §1 with
$\log M\ll Z^2/\log Z+Y\log\log Y/(\log Y)^2$. For any fixed
$\delta>0$, shrinking $c$ in the theorem therefore gives $M\le T^\delta$.
The estimates use power-saving remainders whose exponents are fixed
independently of $h$, $\epsilon$, and the placement of the interval.

## 4. Choosing independent test primes outside the period

We record the prime supply to specify exactly the analytic assumptions.
Put $A=\log(T^2/2)$, $e=\lfloor A/(200\log X)\rfloor$ and
$P=\exp(A/e)=X^{200+o(1)}$. On
$I=((5/4)^{-1/e}P,P]$, every $p$ is in band two at exponent $e$
for every $m\in J$. Its length $H$ is comparable to $P/e$ and
$H=P^{0.995+o(1)}$. Write $L=\log P$. There are $\gg H/L$
primes $p\in I$ for which a prime $\ell>P^{0.55}$ divides
$\operatorname{ord}_p(2)$.

Here is a single-large-factor proof of the assertion. Partition $I$ into
$O(H/P^{0.99})$ pieces of length at most $P^{0.99}$, including the final
piece. The maximal estimate of [Perelli–Pintz–Salerno, theorem on pp. 529–530](https://www.numdam.org/article/ASNSP_1984_4_11_4_529_0.pdf)
with base $P$ (the left endpoints are in $[P/2,P]$), $\theta=0.99$
and level exponent $0.48<\theta-1/2$
gives, summed over moduli up to $P^{0.47}$ on $I$, error $O_D(H/L^D)$
in the von Mangoldt count for every fixed $D$. When converting to prime
counts on $I$, $\log p=L+O(1/e)$, and prime powers in a single class
are bounded by $O(P^{1/2}L^2)$ over all $I$. Even summing this bound
over $P^{0.47}$ classes with one more log weight is $o(H)$. In
particular the total $\log(p-1)$ mass is $(1+o(1))H$.

Divisor powers $u^j\le P^{0.47}$, where $u$ is prime, contribute at most
$(0.47+o(1))H$ to this mass by the above estimate and
$\sum_{u^j\le z}\log u/\varphi(u^j)=\log z+O(1)$. The terms with
$j\ge2$ and $u^j>P^{0.47}$ cost $O(P^{1-0.47/2}L^2)=o(H)$ by counting
multiples in $[1,P]$. For the bound, sum the geometric tails over
$u\le P^{0.47/2}$ and use $\sum_{u>P^{0.47/2}}1/u^2\ll P^{-0.47/2}$
for the other bases. For $P^{0.47}<u\le P^{0.55}$ use the interval
Brun–Titchmarsh bound $2H/(\varphi(u)\log(H/u))$.
Mertens' formula with partial summation bounds the proportion by
$2\int_{0.47}^{0.55}dv/(0.994-v)+o(1)$. Its sum with $0.47$ is
less than $0.81$. Consequently a positive proportion of primes have
a factor $\ell>P^{0.55}$ of $p-1$. It is unique and simple. When
$\ell$ fails to divide $\operatorname{ord}_p(2)$, that order is at most
$P^{0.45}$. Such primes divide $\prod_{j\le P^{0.45}}(2^j-1)$
and number $O(P^{0.9})=o(H/L)$ by its logarithm. These steps are
the single-factor selection of [#228, §3](https://github.com/porarrirr/yamamura-conjecture/blob/ad37f3f48c86dad476a7ef81445db3202d481f1c/research/strategies/single-private-order-large-sieve.md)
with the short-interval input in place of endpoint Bombieri–Vinogradov.
The interval Brun–Titchmarsh bound is [Montgomery–Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf).

There are $O(X/L)$ candidate order factors dividing $M$. Each
supports at most $O(P^{0.45})$ values of $p$ by $\ell\mid p-1$.
Discarding all of them still leaves $\gg H/L$ eligible $p$.
Retain one per distinct $\ell$, so the available count is
$\gg H/(P^{0.45}L)>k+1$. For each of the $k+1$ chosen primes let
$t_j=(p_j-1)/\ell_j$. Every $t_j<P^{0.45}$ is coprime to
every selected $\ell_i$.

We need *both* strict signs from a single free coordinate. Prescribe
$m\equiv1\bmod t_j$. Using the decomposition of the cyclic group
generated by 2 into its $\ell_j$-part and complementary part, the value
of $2^{m^2}$ is $v\eta^{s^2}$ where $s=m\bmod\ell_j$,
$v\in\mathbb F_{p_j}^\times$ is fixed, and $\eta$ has order $\ell_j$.
For completeness, write $p=p_j$, $\ell=\ell_j$, and
$f(t)=\chi_p(3(1+v\eta^t))$. Let $R=32$ and
$B=(2R^2+1)\sqrt p+1$. Then
$$
 \left|\frac1\ell\sum_{s\bmod\ell}f(s^2)\right|
 \le \sqrt{2/R+2B/\ell}.
$$
Indeed averaging $f(a^2t)$ over $1\le a\le R$ preserves its
square-exponent mean. For $a\ne b$, the product of the two polynomials
$1+vU^{a^2}$ and $1+vU^{b^2}$ has a nonzero simple root, since their
degrees differ and each is separable for $p>R^2$. The Weil bound for
multiplicative characters, after averaging the characters cutting out
$\langle\eta\rangle$ in $\mathbb F_p^\times$, bounds the correlation
by $B$. A twist has support at zero and cannot cancel this simple
nonzero root. The mean square of the average is at most $1/R+B/\ell$.
Pullback by $s\mapsto s^2$ costs at most two, and Cauchy–Schwarz
gives the displayed inequality. At most two $s$ give zero. As
$\ell>P^{0.55}$ the mean has absolute value less than $1/3$ for
large $P$, and both signs occur at nonzero $s$. This is [#228, §2](https://github.com/porarrirr/yamamura-conjecture/blob/ad37f3f48c86dad476a7ef81445db3202d481f1c/research/strategies/single-private-order-large-sieve.md),
using the finite-field Weil character bound (Lidl–Niederreiter,
*Finite Fields*, Theorem 5.41). No splitting estimate for Kummer fields
or assumption of independence between finite fields enters this construction.

## 5. Realizing each pattern by actual degrees

Index the extra prime by $k+1$ and prescribe its sign to be negative.
Let $B_0=\operatorname{lcm}(M,t_1,\ldots,t_{k+1})$ and
$B=B_0\prod_{j=1}^{k+1}\ell_j$. Since $\log B\le\log M+(k+1)\log P$,
we can make $B\le T^\delta$ for any sufficiently small fixed
$\delta=\delta(h,\epsilon)>0$ by shrinking $c$. For a specified sign
vector, choose the first root factor $q_1\equiv1\bmod B_0$ and prescribe
its nonzero residue at every $\ell_j$ from §4. The remaining $h-1$
root factors are $1\bmod B$. All classes are reduced. For their product
$m$, $m\equiv1\bmod t_j$ and $m\bmod\ell_j=q_1\bmod\ell_j$.
At every selected band-two prime $p>3$,
$$
 \operatorname{Res}(G_n,p^e F_n)\equiv 2^{-(n-1)}(1+2^n)/3\pmod p.
$$
Indeed $H_2=X(1+X/2)$ and $G_n(-2)=(1+2^n)/3$. For odd square $n$,
$D_n=n\,\operatorname{lcm}(1,\ldots,n)^{-(n-1)}\operatorname{Res}(G_n,A_n)$.
The two external factors and the scaling units are squares. Each chosen
strict sign is therefore the character of the actual local squareclass.

Choose every $q_i$ in the interval with lower endpoint $U=T^{1/h}$ and
upper endpoint $U(1+X^{-2}/(2h))$. Its products lie in $J$ for large $T$.
[Thorner–Zaman, Theorem 1.1 and (1.2), (1.7)](https://arxiv.org/pdf/2108.10878)
supply $\gg_h U/(X^3 B^{3/2})$ primes in **each** of these classes.
In detail, take $x$ as the upper endpoint and $H_0=UX^{-2}/(2h)$.
In the theorem's notation its possible exceptional-zero factor satisfies
$\lambda\gg B^{-1/2}$. Hence $\lambda H_0/\varphi(B)\gg H_0/B^{3/2}$
exceeds $x^{32/37+\eta}$ for a fixed $\eta>0$ upon shrinking
$h\delta$. The relative error in that theorem is then below $1/2$ because
its exponential contains $\log x/(\log B+o(\log x))$ and the
implied constant depends only on the fixed saving parameter.
Dividing the weighted prime count by $\log x$ gives the assertion.
This retains the potential exceptional character. The constants in these bounds depend on the fixed integer $h$.

Exclude repeated primes and divide by at most $h!$ to count distinct
products. The resulting lower bound is
$\gg_h T/(X^{3h}B^{3h/2})\gg_{h,\epsilon}T^{1-\epsilon}$, after choosing
$\delta<\epsilon/(3h)$. Section 1 gives the individual packet conditions.
For the independence assertion, adjust each discriminant by the rational
square that makes it the integral full packet product. These integers
are units at all $p_j$. Every nonempty product of the discriminants corresponding to
the single-minus vectors then has a negative quadratic character at
one of the selected places.

## Verification and remaining problem

The general interval estimates, the prime selection and the passage from
the proposed progression to the local harmonic periods are on paper.
Lean verifies the all-conductor fixed-point implication and descent of
the resultant square. The exact arithmetic checker verifies four prime
and four semiprime roots in the same strict third-quarter interval,
one for each sign pair at $157,293$. Each has a negative sign at $3911$.
Their common small-prime modulus is $110880$.
For those roots it checked 480 separate packet values in 96 odd-prime
rows, plus 66 direct cyclotomic resultant controls and six mod-8 controls.
The finite cutoff in that replay is 13 for all bands and 127 for the
first three bands. The counts concern this single finite interval.

Run `python3 Yamamura/Research/check_active_band_period.py`,
`lake build Yamamura.Research.ActiveBandPeriod`, and
`python3 scripts/verify.py`. The first pointwise obligation for #870
and #871 remains to select a witness for a *given* residual root, whose
residues the CRT construction cannot choose.
