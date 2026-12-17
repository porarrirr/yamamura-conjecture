# A complete local test in a fourth band with two cancelling contacts

Mathematical research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871)
and [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870).
[Field identities in Lean](../../Yamamura/Research/PairedFourth.lean) ·
[Exact counts and digit checks](../../Yamamura/Research/check_paired_fourth.cpp).

## 1. Statement

For $n=m^2$ with $m$ odd and positive let
$$
 F_n=1+\sum_{i=1}^n X^i/i,\quad L_n=\operatorname{lcm}(1,\ldots,n),
 \quad V_n=\prod_{1<d'\mid n}\operatorname{Res}(\Phi_{d'},L_nF_n).
$$
The [conductor product identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
makes $V_n$ and the discriminant of $F_n$ equal in rational square classes.
Fix
$$
 d=3^{16}=43,046,721,\quad p=2d+1=86,093,443.
$$
Assume
$$
 4p^h\le n<5p^h,\qquad h\ge1,\qquad a=v_p(n),\quad M=n/p^a.
$$
The exponent $h$ here is the index of the leading base-$p$ digit. Let
$j=\lfloor n/p^{h-1}\rfloor-4p$ be the second digit, $0\le j<p$.

**Claim with exact computational inputs.** The following classifies
squareness in $\mathbf Q_p$ throughout this band, including $p\mid m$.

1. For $6561\nmid m$, $v_p(V_n)=0$. A Legendre symbol depending only
   on $m\bmod d$ decides squareness by (1) below. Exactly 21,524,476
   of the 43,040,160 classes in this case give a nonsquare, already
   more than half of **all** $d$ classes.
2. For $6561\mid m$ and $h\ge2$ there are two contacts. With the unique
   exceptional digit $j_0=6,574,325$ excluded, $v_p(V_n)=2p^a$.
   The sign of the unit is determined by $j$ alone. Of the ordinary
   digits, 43,042,665 give a nonsquare and 43,050,777 a local square.
   In particular **every** $44,061,937\le j\le44,061,964$ gives a nonsquare.
3. At $j_0$ in case 2 the valuation is exactly $3p^a$. The interval
   at $h=2$ contains no such square. For $h\ge3$ the next digit
   resolves the valuation uniformly in all $p$ possibilities.
4. For $6561\mid m$ and $h=1$ the only possible root is $m=3^9$.
   The valuation is two and the unit is a nonsquare.

Thus no choice of later base-$p$ digits is needed to apply the test.
The third digit is used to **prove** the assertion at $j_0$.
A local nonsquare implies a nonsquare rational discriminant. A positive
local test for squareness leaves the global question open.

The candidate arose from the sole possible small prime at the third
conductor in [#988](https://github.com/porarrirr/yamamura-conjecture/pull/988).
For context on denominator layers, shallow ramification, cancellation
and second-band valuation formulas see
[#333](https://github.com/porarrirr/yamamura-conjecture/pull/333),
[#704](https://github.com/porarrirr/yamamura-conjecture/pull/704),
[#806](https://github.com/porarrirr/yamamura-conjecture/pull/806),
[#908](https://github.com/porarrirr/yamamura-conjecture/pull/908) and
[#937](https://github.com/porarrirr/yamamura-conjecture/pull/937).
Here a single fixed prime admits an exhaustive description across the
whole band. The argument below includes the exceptional depth and the
unit after the two contacts cancel.

## 2. Which factors can contribute?

Write $H_k(X)=\sum_{i=1}^k X^i/i$. We may use $B=p^h F_n$ over
$\mathbf Z_p$ since the omitted unit $L_n/p^h$ occurs to the even
power $n-1$. Its reduction is $H_4(X)^{p^h}$. In $\mathbf F_p$,
$$
 H_4(T)=T(T-x)(T-y)(T-z)/4,\quad
 x=50,500,327,\quad y=41,325,464,\quad z=22,965,465.
$$
Trial division through $\lfloor\sqrt p\rfloor$ certifies primality.
The three distinct roots of $3T^3+4T^2+6T+12$ satisfy
$\operatorname{ord}(x)=d$, $\operatorname{ord}(y)=d/3$, $z^d=-1$.
Also $H_4(1)=25/12\ne0$. The program verifies these facts by modular
powers, including the proper divisor tests at $x,y$.

In a splitting field over $\mathbf Q_p$, write each $n$-th root as a
product of a Teichmüller lift of an $M$-th root and a $p^a$-th root
of unity. For each reduction $t$ with $t^M=1$ there are $p^a$ lifts,
except that we omit the single identity. Thus the identity reduction
contributes a unit of square residue, since $p^a-1$ is even. For a
nonzero value $H_4(t)$, the reduction of the product at $t$ is
$H_4(t)^{p^{h+a}}$. The product over any Frobenius-stable set of such
$t$ lies in $\mathbf F_p$ after reduction, so these powers can be removed
from the combined residue.

Since $M$ is odd the root $z$ cannot occur. Moreover $v_3(M)=2v_3(m)$
is even, so $x$ and $y$ occur together precisely when $3^8=6561\mid m$.
This parity forces simultaneous cancellation at depth one.

When neither occurs, the unit has Legendre symbol
$$
 \chi_p\left(\frac{(x^n-1)(y^n-1)(z^n-1)}
 {(x-1)(y-1)(z-1)}\right). \tag{1}
$$
Indeed apply `unremoved` to the product over all nonidentity $M$-th
roots. Its factor $4^{1-M}$ is a square, and $M\equiv n\bmod 2d$.
For odd $m$, $n\bmod 2d$ depends only on $m\bmod d$.

## 3. Two contacts with a square factor removed

Suppose $6561\mid m$. Then $x^M=y^M=1$ and $z^M=-1$.
Write $S$ for the set of $M$-th roots with $1,x,y$ removed, and put
$$
 D=(x-1)(y-1)(z-1)(z-x)(z-y)=6,307,979\quad\text{in }\mathbf F_p.
$$
For $u,v\in\mathbf F_p$ the following identity is checked in Lean
as `removed`:
$$
 u v\prod_{t\in S} H_4(t)
 = 2 u v D\left(\frac{M}{2^{|S|}xy(x-y)D}\right)^2. \tag{2}
$$
The field lemma takes the displayed factorization of $H_4$ as the
definition of `fourth` and assumes the factorization of $T^M-1$.
It evaluates the polynomial $\prod_{t\in S}(T-t)$ at $0,x,y,z$,
differentiating $T^M-1$ at the two omitted simple roots $x,y$.
Even if $S$ is taken in an extension, the explicit nonzero square
factor in (2) belongs to the base field.

For a contact $c=x,y$ let $\tau_c$ be its Teichmüller lift. Suppose
$B(\tau_c)$ has valuation $b$ with $a+b\le h$. Then for all $\xi^{p^a}=1$,
$$
 B(\tau_c\xi)/p^b\equiv B(\tau_c)/p^b
 \pmod{\mathfrak m}
$$
in the residue field of the splitting extension. Indeed the terms
$p^h(\tau_c\xi)^i/i$ that change have $v_p(i)<a$, hence have valuation
at least $h-a+1\ge b+1$. Therefore the contribution has valuation
$b p^a$ and unit residue $(B(\tau_c)/p^b\bmod p)^{p^a}$. This also
shows that the part of order $p^s$ in this fibre contributes exactly
$b\varphi(p^s)$ to the corresponding conductor for $0\le s\le a$.

Always $a\le h-1$: otherwise $4\le M<5$ would give $M=4$, impossible
for odd $n$. When both depths are one, (2) therefore gives the unit
sign $\chi_p(2Duv)$ with $u=B(\tau_x)/p$ and $v=B(\tau_y)/p$ reduced
modulo $p$. The valuation $2p^a$ is even. It is essential to keep the
unit, since either sign occurs.

## 4. All second digits

For $h\ge2$ and $c=x,y$, retain modulo $p^2$ only indices divisible by
$p^{h-1}$. Since $\tau_c^p=\tau_c$,
$$
 B(\tau_c)\equiv pH_{4p+j}(\tau_c)\pmod{p^2}.
$$
The initial constant $p^h$ vanishes at this precision. Split the sum
into indices divisible by $p$, four full blocks of nonmultiples and
a final block of length $j$. The unit digit modulo $p$ is
$$
 U_c(j)=\frac{H_4(\tau_c)}p+
 (1+c+c^2+c^3)H_{p-1}(c)+c^4 H_j(c). \tag{3}
$$
We have $H_4(c)=0$, so the division in the first term is integral.
Use $\tau_c\equiv c^p\bmod p^2$ and the binomial expansion
$$
 H_{p-1}(c)\equiv\frac{1-c^p-(1-c)^p}{p}\pmod p.
$$
This yields $U_x(0)=34,650,458$ and $U_y(0)=13,107,892$.

To test all $j$, let $T_c(j)=j!\,U_c(j)$ modulo $p$. Iterate
$$
 T_c(j)=jT_c(j-1)+(j-1)!\,c^{4+j}.
$$
The sign in (2) is unchanged because the factorial occurs twice.
A table of squares from $1^2,\ldots,((p-1)/2)^2$ gives the exact
quadratic characters. The only zero is $T_y(j_0)$, with $T_x(j_0)\ne0$.
The computation also checks $(p-1)!\equiv-1\bmod p$ at its endpoint.

At $h=1$ and $6561\mid m$, the interval forces $m=19,683$, $n=9d$
and $j=d-4$. The constant term contributes **one extra unit digit**.
Directly from (3) the two digits after adding 1 are $33,025,450$ and
$67,283,065$, with negative sign in (2). For a separate check, choose
$b^2=c$ in $\mathbf F_p$ and use
$H_d(c)=H_{p-1}(b)+H_{p-1}(-b)$, then subtract the last four terms.
The two conductors $3^{16},3^{15}$ have valuations 1 and 1 respectively.
The same $j$ at $h\ge2$ has the positive unit sign.

## 5. The unique singular second digit

Set $A=4p+j_0=350,948,097$. If $h=2$, the only integer root in
$Ap\le m^2<(A+1)p$ is $173,822,697$, not divisible by 6,561.
For $h\ge3$ and $d\mid n$, we have $a\le h-2$, since $a=h-1$ would
imply $n=A p^{h-1}$ and $d\nmid A$.

Put $\ell=\lfloor n/p^{h-2}\rfloor-Ap$. As before, the terms modulo
$p^3$ give
$$
 B(\tau_y)\equiv p^2 H_{Ap+\ell}(\tau_y)\pmod{p^3}.
$$
Separating indices divisible by $p$ gives
$$
 \frac{B(\tau_y)}{p^2}\equiv
 \frac{pH_A(\tau_y)}{p^2}
 +\frac{y^A-1}{y-1}H_{p-1}(y)+y^A H_\ell(y)
 \pmod p. \tag{4}
$$
The first term is integral by (3) at $j_0$. The program evaluates
$pH_A(\tau_y)$ modulo $p^3$ in two ways.

* Take $\tau_y\equiv y^{p^2}\bmod p^3$. The indices divisible by $p$
  contribute $H_4(\tau_y)$. For the remaining indices $kp+i$ use
  $(kp+i)^{-1}\equiv i^{-1}-kp/i^2\bmod p^2$ in the four full blocks
  and the last partial block. Compute the two required sums by clearing
  $i!$ and $(i!)^2$ respectively.
* Independently visit every index $1,\ldots,A$, accumulating the
  terms with $p\nmid i$ modulo $p^2$ with a running common denominator
  coprime to $p$. Add the same term $H_4(\tau_y)$.

Both give $pH_A(\tau_y)\equiv16,834,377\,p^2\bmod p^3$.
The constant in (4) is $40,762,104$. Iterating the factorial recurrence
with this starting value and $y^{A+\ell}$ in place of $c^{4+j}$ proves
nonvanishing for **every** $0\le\ell<p$. The depths are therefore 1 and
2. Since $a+2\le h$, §3 gives the odd valuation $3p^a$. This last
paragraph uses exhaustive finite arithmetic outside the Lean kernel.

## 6. Coverage, counting and the residual question

For $i=v_3(m)<8$ the square exponents modulo $d$ are exactly
$3^{2i}(1+3k)$ for $0\le k<3^{15-2i}$. Each has $2\cdot3^i$
preimages among the root classes modulo $d$: after removing the power
of 3 each unit square has two square roots by lifting from modulo 3,
and $i$ free digits remain. For $z$ use $z^n=-(-z)^n$ with $(-z)^d=1$.
The program advances all three powers by fixed multipliers in each row.

| $i$ | Negative exponents | All exponents |
| ---: | ---: | ---: |
| 0 | 7,174,658 | 14,348,907 |
| 1 | 796,824 | 1,594,323 |
| 2 | 88,558 | 177,147 |
| 3 | 9,952 | 19,683 |
| 4 | 1,130 | 2,187 |
| 5 | 116 | 243 |
| 6 | 10 | 27 |
| 7 | 2 | 3 |

For $h\ge3$ the number of pairs $(m\bmod d,j)$ giving a nonsquare is
$$
 21,524,476\,p+6,561(43,042,665+1)
 =1,853,398,650,542,494
$$
out of $dp=3,706,040,420,750,403$. This is a count of residue/digit
pairs. Actual second digits in a uniformly sampled interval of roots
need not be equally weighted.

There is a direct **uniform interval** consequence that avoids this
weighting. In any subinterval of the fourth band containing $H$
consecutive odd roots, (1) alone gives at least
$$
 21,524,476\,\lfloor H/d\rfloor
$$
nonsquare rational discriminants, because a step of 2 permutes the
residues modulo $d$. The limiting lower proportion exceeds $1/2$.
The same lower limit for composite roots follows on fixed positive
relative subintervals as the band grows, by the zero density of primes.
For prime roots on such intervals the prime number theorem in fixed
arithmetic progressions modulo $2d$ gives the proportion
$7,174,658/14,348,907>1/2$ from the first row.
These statements apply on intersections with the dyadic third quarter
of sufficiently large relative width. Such intersections occur infinitely
often: $\log_2 p$ is irrational, so the fractional parts of $h\log_2 p$
visit any open interval, and the fourth band has ratio $5/4>7/6$.

These lower bounds concern roots **before** filtering by other primes.
The letter $p$ in this test is always in the fourth band, and is never
itself a second-band detector at the given degree. Other primes can
still detect the same degrees. No positive count in the final residual
set is asserted. A first unresolved question is whether the remaining
locally square classes can be forced to have a nonsquare at a different
prime for every residual root. A fixed finite set of primes would need
to address the [known limitation](../failures/fixed-prime-signs-only.md).

## 7. Reproduction

~~~sh
lake exe cache get
lake build Yamamura.Research.PairedFourth
g++ -std=gnu++17 -O3 -Wall -Wextra Yamamura/Research/check_paired_fourth.cpp -o .lake/paired-fourth
.lake/paired-fourth
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/paired.json
~~~

The checker requires assertions and compiler support for signed 128-bit
integers. It uses integer arithmetic throughout. With g++ 14.2.0 the
complete run took 15.11 s and 85,632 KiB peak RSS. With Lean and Mathlib
4.36.0 the module build took 2.73 s and 1,049,660 KiB.
The graph nodes `paired-unremoved` and `paired-removed` concern only the
two field identities. The application `paired-character` is a paper
candidate and `paired-count` records the finite computations, including
the singular digit. The lifting, interval count and prime distribution
arguments are outside the formal verification.
