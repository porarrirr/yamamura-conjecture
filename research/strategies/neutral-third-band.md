# A third-band witness when the exponent reduces to one

For [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
Sections 1 and 2 distinguish the Lean result from the paper argument.
All variables called primes are rational primes.

## 1. Exact finite result

Let $m\ge3$ be odd, $n=m^2$, and let $p>13$ be prime. Suppose

$$
3p^e\le n<4p^e,\quad e\ge1,\qquad
\left(\frac{-39}p\right)=\left(\frac{12}p\right)=
\left(\frac{55}p\right)=-1.
$$

Put $D=(p^2-1)/2$. If $n=1+Du$ with $u$ odd, then the rational
discriminant is nonsquare and the Galois group is symmetric in
**every** degree $(mp^a)^2$, $a\ge0$.

Here is the calculation in
[NeutralThirdBand.lean](../../Yamamura/Research/NeutralThirdBand.lean).
Write $A,B$ for the roots of $Z^2+3Z+12$ in an algebraic closure of
$\mathbb F_p$. They are twice the roots of the third-band quadratic.
The first sign interchanges them by Frobenius. Thus
$A^D=B^D=12^{(p-1)/2}=-1$, while $x^D=1$ for $x\in\mathbb F_p^\times$.
For the more general $n=p^i+Du$ with $i,u\ge0$ we have

$$
3(2^n+1)=9,\qquad
11(6^n+2^n-A^n-B^n)=11(8+3(-1)^u)\pmod p .
$$

The second value is $121$ for even $u$ and $55$ for odd $u$.
It equals $11^2$ times the third-band auxiliary resultant modulo $p$.
The first expression illustrates the loss in passing to scalar
exponents. Only the third-band size condition applies at this $p$.
The connection to the full polynomial is
[the identical module from #905](https://github.com/porarrirr/yamamura-conjecture/blob/fd73d53a25b5bdaff17ecb67034ec599f463fe66/Yamamura/Research/Band3Inert.lean)
(blob `afc36f4eaca7516215721309e1cf74a7c089656f`).
It allows $p\mid m$. Multiplication by $p^{2a}$ changes $i,u,e$
to $i+2a,up^{2a},e+2a$ and preserves the parity of $u$.

The graph entries `neutral-third-value`, `neutral-third-witness` and
`neutral-third-tower` verify these steps. In `neutral-third-iff` the
theorem `symmetric_iff_remaining` restricts the previous residual
condition further by excluding these witnesses. No strict decrease
of a known nonempty set is asserted.

## 2. Pointwise supply from the factors of $m^2-1$

Paper candidate `neutral-third-sieve`. Put $P=(\log X)^{1/3}$, $L=\log P$.
For some absolute $0<\theta<1/10$ and $\kappa>0$, put

$$
E(m)=\sum_{\substack{P^\theta<q\le P^{1-\theta}\\q\ \mathrm{prime}\\q\nmid m^2-1}}\frac1q .
$$

For every fixed $A_0>0$, all sufficiently large $X$, and **each**
odd $m\in[X,1.01X]$ with $3\nmid m$, $k=v_2(m^2-1)$, assume

$$
2^k\le L^{A_0},\qquad E(m)<\kappa .
$$

Then $\gg P/(2^k L^4)$ primes in $(P,2P]$ satisfy Section 1 with $i=0$.
With the usual Dirichlet GRH progression estimate in the zero Fourier
mode, the same proof allows $2^k\le P^\rho$ for an absolute $\rho>0$.
This extension is conditional here. Neither progression estimate has
been connected to the Lean theorem.

The comparison is with [#944, Section 6](https://github.com/porarrirr/yamamura-conjecture/blob/df946139b8c5a6eb5abf576ea8f33591c325f211/research/strategies/short-window-binary-rank.md).
At its excluded shift $t=1$ the second-band seed is always 9. Here
both neighbours of $p$ enter the period. We keep a specified power of
two in one neighbour and exactly one factor of three in the other.
The inverse-exponent method of [#211](https://github.com/porarrirr/yamamura-conjecture/blob/0e0193894e79fa240a25e38be00b373c69ef5587/research/strategies/third-band-minus-one-simultaneous.md)
uses split primes and a different exponent condition.

### 2.1 A common third band

Use the weight from Section 2 of #944 with $K=\log(X^2/(7/2))$.
Periodize $\psi(Lt)$ to get $w(t)$ with $0\le\psi\le1$ fixed, smooth,
nonzero, supported on $(-1/100,1/100)$. Put $W(y)=w(K/\log y)$ and
$\beta=\int_0^1 w\asymp1/L$. Positive weight gives an integer $e>0$
with $|K-e\log p|<0.02$, sufficient for the whole interval of roots.

We use the following two estimates, all sums over $(P,2P]$.
For fixed $\eta>0$ and $t\le P^{1-\eta}$, the sum of $W(y)$ over
integers in a class modulo $t$ equals
$\beta P/t+O_\eta(P^{1-\nu_\eta}/t)$ for some $\nu_\eta>0$.
For some absolute $\nu>0$ and every fixed $B>0$,

$$
\sum_{t\le P^\nu}\max_{(b,t)=1}
 \left|\sum_{p\equiv b\bmod t} W(p)\log p-\frac{\beta P}{\varphi(t)}\right|
 \ll_B P/L^B. \tag{1}
$$

Here are the parameter checks for the argument in #944.
Nonzero Fourier modes $|h|\le P$ have $T=|h|K/L^2$ between $P^{2.9}$
and $P^4$ for large $P$. The coefficients have bounded absolute sum
and tail $O(P^{-5})$ by smoothness. For $j\ge2$ the $j$-th derivative
of the phase on a progression of length $N=P/t$ has size
$\asymp_j T/N^j$. For the prime sum include a linear additive twist
and use Vaughan's identity with cutoffs $P^{1/8}$. In type I the
long variable is $\gg P^{3/4}$. In type II use dyadic lengths
$M\ge J\gg P^{1/8}$, $MJ\asymp P$. After Cauchy in the long variable
and expansion, distinct shorter variables $l,l'$ give derivative
parameter $\asymp_j T |l-l'|/(J L)$. Indeed differentiating
$1/\log(ml)$ $j$ times in $m$ gives $(-1)^j m^{-j}Q_j(\log(ml))$
with $Q_1(v)=v^{-2}$, $Q_{j+1}=jQ_j-Q'_j$, $-Q'_j(v)\asymp_j v^{-3}$.
The linear twist disappears after two derivatives. The diagonal
saves a factor $J$ before taking the square root, up to logarithms.
The derivative test of #944 (iterating
[Graham–Kolesnik, Theorem 2.2](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf))
now gives a power saving by taking $j>10+5/\eta$ for integers,
$j=16$ for Vaughan's sums. Additive orthogonality and shrinking $\nu$
absorb the sum over moduli. The zero mode uses
[Bombieri–Vinogradov](https://kskedlaya.org/18.785/bombieri.pdf).
With the GRH estimate in the same reference one gets a power saving
in (1) after shrinking $\nu$. Prime powers contribute $O(\sqrt P L^2)$
per modulus in either case.

### 2.2 Two adjacent integers

Set $H=2^k$ with $k\ge3$. Use one class modulo $M=2H\cdot9\cdot5\cdot11\cdot13$,

$$
p\equiv H-1\bmod 2H,\quad p\equiv4\bmod9,\quad
p\equiv2\bmod 5,11,13 .
$$

Here $p\equiv7\bmod8$. As $p\equiv1\bmod3$, quadratic reciprocity
gives $(-39/p)=(p/13)=-1$, $(12/p)=-1$, and
$(55/p)=-(p/5)(p/11)=-1$. Put
$U=(p-1)/6,\ V=(p+1)/H$. These integers are coprime to each other
and to $M$, and $D=3HUV$.

For the sieve details below one may use the elementary product
truncation of [#945, Section 2](https://github.com/porarrirr/yamamura-conjecture/blob/e8db6763b0f1adc659a99559a061c175aec15cbc/research/strategies/signed-band-concentration.md).
In each group $y^{2^{-j-1}}<r\le y^{2^{-j}}$ of sieving primes take
upper and lower inclusion-exclusion truncations of orders $2(j+B_0)$
and $2(j+B_0)-1$. Use the product of uppers and subtract the sum
of each upper-minus-lower times the other uppers for a lower bound.
The independent relative errors have summable factorial tails by
Mertens, with sum $<1/4$ for a suitable absolute $B_0$. The moduli
are $\le y^{C_0}$ with $C_0=\sum_{j\ge0}2(j+B_0)2^{-j}$.
The coefficients per squarefree modulus are $O(1+\log\log y)$
before counting its allowed class choices. The same proof works
when the number of classes drops at an intermediate cutoff.

Choose $\theta$ small with $C_0\theta<\nu/4$, $z=P^\theta$.
In the conditional extension take $\rho$ small after $\theta$.
Sieve $UV$ free of primes $r\le z$ outside $M$. Two unit classes
are forbidden per $r$. The density product
$\prod (1-2/(r-1))\asymp1/(\theta L)^2$ has positive local factors.
After division by $\log p\asymp L$, (1) leaves total weight at least

$$
c\,\frac{\beta P}{H\theta^2 L^3} . \tag{2}
$$

The constant $c>0$ is absolute. To handle $2^{\omega(d)}$ classes
per sieve modulus $d$, apply (1) up to multiplicity $L^B$ with
extra log savings depending on $A_0,B$. Above this cutoff use
$O(PL^2/(Md))$ for the error of each class and
$\sum_{d\le P}4^{\omega(d)}/d\ll L^4$ by Euler product.
This costs $O(P L^{6-B}/H)$ before truncation coefficients.
In the conditional version $M$ times the sieve level stays within
(1) and $\rho$ is below its power saving.

Discard square factors in $UV$ at cost $O(P/z+\sqrt P)$ by
summing over squares in $p\pm1$ (take $\rho<\theta/4$).
If $U$ or $V$ has a factor above $P^{1-\theta}$, that neighbour
after division is itself prime, by roughness and $U,V<P$.
For either choice sieve the integers $p$ in our class. Up to $z$
forbid $0,1,-1$ at primes outside $M$, then up to $P^\xi$ forbid
$0$ and the one residue for the large prime neighbour. Here
$\xi>0$ is fixed **before** $\theta$, with $C_0\xi<1/4$ and
$\theta<\xi$. The integer progression estimate with $\eta=1/2$
applies at every modulus. The cost by the upper product is

$$
\ll\frac{\beta P}{H}\frac1{(\theta L)^3}
 \left(\frac{\theta}{\xi}\right)^2
 \ll_\xi\frac{\beta P}{H\theta L^3}.
$$

The accumulated power-saving errors are negligible, since the
sum of $3^{\omega(d)}/d$ is $O(L^3)$. Choose $\theta$ small enough
to lose less than half of (2), allowing also the square factors.

For each prime $q$ counted in $E(m)$ remove $q\mid UV$. In either of
the two classes modulo $q$, sieve the integers in the combined class
modulo $Mq$ with three forbidden classes up to $P^\lambda$,
$C_0\lambda<\theta/4$. The integer estimate applies with $\eta=\theta/2$.
Thus the cost is $\ll_\theta \beta P/(HqL^3)$, including errors.
Choose $\kappa$ small enough to leave positive constant times (2).
All remaining primes have $UV\mid m^2-1$. As $3\nmid m$ and $UV$ is
coprime to $6$, $D=3HUV$ divides $m^2-1$ with **odd quotient**.
This proves the claim, since $W\le1$.

### 2.3 Nonvacuity and the open case

For instance take $m\equiv3\bmod8$, $m\equiv1\bmod3$, and prescribe
either $1$ or $-1$ independently modulo the primes in $E$ before
testing divisibility. The modulus has log $O(P)=o(\sqrt{\log X})$.
There are odd composite examples in every sufficiently large such
interval by adding $m\equiv0\bmod5$. For prime examples omit one
middle prime if necessary to avoid an exceptional conductor.
In detail, use the Landau–Page bound and
[Maynard, (6.15)](https://arxiv.org/pdf/1405.2593#page=10).
The possible exceptional primitive conductor cannot divide 24 for
large $X$ by nonvanishing at 1 for fixed real characters. If it
divides the modulus, remove one of its middle prime divisors,
costing at most $P^{-\theta}$ in $E$. One may use the same zero-free
region at both endpoints by taking a common height and conductor
range with constants slightly reduced. Applying the character bound
to each nontrivial primitive conductor dividing the remaining modulus
and summing costs $O(X\exp(-c'\sqrt{\log X}))$ after division by
$\varphi$ of the modulus. The principal term dominates, giving
$X^{1-o(1)}$ primes. Taking $X=\sqrt{(8/5)2^j}$ places these examples
strictly in the third quarter.

A square discriminant for a residual root with $3\nmid m$ and
$2^k\le L^{A_0}$ would therefore force $E(m)\ge\kappa$. Nothing
here excludes that possibility or bounds $k$ for an arbitrary root.

## 3. Finite controls

Run the following with Python 3.12.16 and Lean 4.36.0.

```sh
python3 Yamamura/Research/check_neutral_third.py
lake build Yamamura.Research.NeutralThirdBand
python3 scripts/verify.py --report .lake/neutral-check.json
```

The script recomputes the Lucas trace by doubling, without reducing
the exponent. It checks 3,600 values at all 90 primes passing the
three signs in $(13,5000)$, and four layers each of five actual
third-band examples. At $p=113$, $e=6$, the prime $2643241$ and
the composite $2579401$ exceed the verified prefix and lie in the
third quarter. Both are already detected at $59^7$ in band two.
The prime example for all $a$ is also checked in Lean.

Finally $X=319\cdot2^{100000}$ gives four common rows of height
$11067$ to $13444$ in a finite variant of the two-neighbour
construction. The script uses the sign tests directly in place of
the single sufficient CRT class of Section 2.2. The odd products
share factors. Omitting 29 removes two of four rows. Changing the
root from $3$ to $1$ modulo 8 turns all four shifts even and the
values into $121$ modulo their respective primes. These are finite
controls, independent of the asymptotic thresholds.
