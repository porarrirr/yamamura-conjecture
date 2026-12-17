# A lower conductor with valuation one while all upper conductors are units through the degree

[Scope](https://github.com/porarrirr/yamamura-conjecture/issues/871#issuecomment-7802924305)
for `odd-composite-witness` · [Lean](../../Yamamura/Research/Ternary47.lean)
· [integer checks](../../Yamamura/Research/check_ternary_47.py).

Write $m=47\cdot3^a$, $n=m^2$, $L_n=\operatorname{lcm}(1,\ldots,n)$,
$H_n=\sum_{i=1}^n X^i/i$ and
$$
 R_d=\operatorname{Res}(\Phi_d,L_n(1+H_n)),\qquad
 W=\prod_{1<d\mid n}R_d.
$$

**Claim.** Given $0<\eta<1$, there is $c>0$ such that for all sufficiently
large $X$ at least $X^{1-\eta}$ integer exponents $1\le a\le X$
satisfy all four statements at once.

1. With $M$ the largest power of two below $n$, we have $3M/2<n<7M/4$.
2. No prime $5\le p\le c\log X\log\log X$ has any power $p^v$ in
   $n/3<p^v\le n/2$.
3. $v_{13}(W)=v_{13}(R_3)=1$. Thus the discriminant is nonsquare and
   the Galois group is symmetric by the
   [conductor product identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
   and [odd-square result](../../Yamamura/Research/OddSquareGalois.lean).
4. For **every** $1<d\mid n$ with $n/d\le c\log X$, every prime divisor
   of $R_d$ exceeds $n$. The assertion includes even valuations, and
   $d$ may contain 47 or its square.

In particular a test limited to upper rows and primes through the degree
can miss an actual odd valuation of the full product even on this
one-parameter family. The statement does not imply that any of the roots
pass the second-band tests at *all* primes. The exact condition at 13 in
section 1 applies pointwise, including to a residual root if it meets that
condition. No zero hypothesis is used.

The local input specializes [#30](https://github.com/porarrirr/yamamura-conjecture/blob/3ec0702ba07ed09cb5f4522c9f4ac5aa93f1fb74/research/strategies/thirteen_adic_double_root.md).
For simultaneous returns we use the scaled phases of
[#1019, section 4](https://github.com/porarrirr/yamamura-conjecture/blob/b48eafc945b303ff20758b622e02105912e5485d/research/strategies/odd-triple-digits.md).
The new point is that the same returns can force **all** upper factors to
be units through the degree. Compare [#1021](https://github.com/porarrirr/yamamura-conjecture/blob/5ee5e5c14f69d396ab960f9e287abe7ffe716339/research/strategies/binary-split-rows.md)
and [#1022](https://github.com/porarrirr/yamamura-conjecture/blob/49c1ecbe4fb6af368410d46cac7dd5296be92efe/research/strategies/clipped-row-compression.md).
Here the fixed multiplier is part of the conductor problem and the
phase offset is negative. We give the proof independently of those PRs.

## 1. Exact order at 13

In this section it suffices that $3\mid n$, $13\nmid n$ and, for $e\ge2$,
$$
 3\cdot13^e\le n<40\cdot13^{e-1}.                       \tag{1}
$$

Put $c_*=L_n/13^e$. Modulo 13 the integral polynomial reduces to
$c_* H_3(X)^{13^e}$. Since
$H_3(X)=9X(X-9)^2$ over $\mathbf F_{13}$, the only nonzero point of
contact is 9, of order three. As $13\nmid n$, the $n$-th roots of unity
are distinct after reduction and exactly one of them reduces to 9.
All other evaluations are units. This argument takes place in an
unramified splitting extension at 13. The contacting root $\zeta$ is the
ordinary 13-adic cube root with $\zeta\equiv22\bmod169$.

For $y=L_n(1+H_n(\zeta))$ terms with index of 13-adic valuation
below $e-1$ and the constant term vanish modulo 169. Because
$\zeta^{13}=\zeta$, (1) gives
$$
 y\equiv c_*\left(H_3(\zeta)+
  13\sum_{1\le j\le39,\ 13\nmid j}\frac{\zeta^j}{j}\right)\pmod{169}.
$$
The sum vanishes modulo 13. Group $j=i,i+13,i+26$ for $1\le i\le12$
and use $1+\zeta+\zeta^2=0$. Consequently
$$
 6y\equiv c_*(6\cdot22+3\cdot22^2+2\cdot22^3)
 \equiv65c_*\pmod{169}.
$$
Since $13\nmid c_*$ this gives valuation exactly one. The complementary
product is a unit (and is in $\mathbf Z_{13}$ since both $W$ and the
contacting evaluation are rational over $\mathbf Q_{13}$).
`Ternary47.single_contact` proves the last arithmetic implication on
natural representatives modulo 169, given these evaluation congruences
and unit conditions.

## 2. Controlling every small prime at the upper conductors

Temporarily write $K=2a$ and $n=2209\cdot3^K$. Let
$d=l\,3^{K-r}$ where $l\mid2209$, $r\ge0$, and $3^r\le c\log X$.
Take $a\ge\sqrt X$. This includes every row in property 4.
Write $U=2209\cdot3^r$.

Suppose a prime $p\le n$ divides $R_d$. If $p^e\le n<p^{e+1}$ and
$b=\lfloor n/p^e\rfloor$, the reduction of the integral polynomial is a
unit times $H_b(X)^{p^e}$. At 2 and 3 the digit is one, so these primes
are impossible. At 47, an $x$ from the reduction of $\Phi_d$ still has
order divisible by $3^{K-r}$, even when $47\mid d$, by reduction of
the cyclotomic identity at 47. Its degree is at least
$\operatorname{ord}_{3^{K-r}}(47)$, which tends to infinity by lifting
the exponent in $47^2-1$. This contradicts $b<47$.

Now $p\nmid d$ and a common root $x$ has order exactly $d$. Choose
$\sigma=\pm1$ by $p\equiv\sigma\bmod3$ and set
$$
 D=\gcd(3^{K-r},p-\sigma),\qquad
 w=3^{K-r}/D,\qquad p=A D+\sigma.
$$
Here $D\ge3$, $A$ is positive and even, and $p>D$, so $2\le b<Uw$.
We prove that for large $X$ necessarily $w=1$ and $\sigma=1$.

**If $w>1$**, the Frobenius orbit over $x^w$ has size exactly $w$.
Indeed the 3-primary component of the order of $p$ modulo $d$ is $w$
by lifting the exponent at three, and its other component is unchanged
on passing to $lD$. Here $3\nmid\varphi(47^2)=2162$ is essential to
this calculation. All $w$ roots of $Z^w-x^w$ thus annihilate $H_b$.
In particular $w<b$. The rows
$$
 P_i(Y)=\sum_{j\ge0,\ i+wj\le b}Y^j/(i+wj)\quad(1\le i\le w)
$$
have a common zero $x^w$ modulo $p$. For $b=Cw+s$, $0\le s<w$,
the $s$ rows of length $C+1$ and the $w-s$ rows of length $C$
force $s\le C$ and $w-s\le C-1$. For a nonempty group of length $h$
clear the denominator of $\sum_{j<h}(x^w)^j/(Z+wj)$ by the product
of the $h$ denominators. Its numerator is nonzero at zero, has degree
at most $h-1$ and vanishes at every row index in the group.
Hence $w(w+1)\le2b$, $w<2U$ and $b<2U^2$.

The auxiliary-prime argument of
[#557](https://github.com/porarrirr/yamamura-conjecture/blob/16335242356559ace796a2170b7daab85fda2c13/research/strategies/bertrand-harmonic-row-resultants.md)
now suffices. Clear each row by its own lcm. At a prime $b/2<Q\le b$,
one row becomes a nonzero monomial. Any other row has both endpoints
nonzero. Their resultant is nonzero, since after homogenization there
is no common root even at infinity. It is divisible by $p$.
Its matrix size is $O(b)$ and entries are bounded by $b!$, giving
$\log p=O(b^2\log(2b))=O((\log X)^4\log\log X)$.
But $p>D=3^K/(3^r w)$ forces $\log p\gg\sqrt X$.

**If $w=1$ and $\sigma=-1$**, then $\xi=x^{p+1}$ has order dividing
$l$. Both $x$ and $\xi/x$ are roots of $f=L_b H_b/Z$ modulo $p$.
Consider the second polynomial
$$
 g(Z)=\prod_{\omega^l=1}Z^{b-1} f(\omega/Z).
$$
It is integral by Galois invariance of its algebraic integer coefficients
and its reduction vanishes at $x$ since all $l$-th roots lift. Every
complex root of $f$ has modulus greater than one. Otherwise multiplication
by $1-Z$ gives a convex combination of powers $Z,\ldots,Z^b$ equal to
1 with positive weights $1/(j(j+1))$ for $j<b$ and $1/b$ for $j=b$,
forcing $Z=1$, which is impossible. Thus all roots of $g$ have modulus
less than one. Their resultant is nonzero, is divisible by $p$, and
has logarithm $O_l(b^2\log(2b))$ since the coefficient sum in absolute
value of $g$ is at most $(bL_b)^l$. Again $p>D$ contradicts $b<U$.
This step permits $p$ to have a different order at 47.

**The remaining plus sign at $w=1$.** Here $p=1+A3^{K-r}$, with
$A\le U/2$ since $b\ge2$. Write $A=3^s A_0$, $3\nmid A_0$.
Because $A_0$ is even and
$$
 A\le(2209/2)3^r < 2\cdot 3^{6+r},
$$
we have $s<6+r$. Put $h=6+r-s$, $t=K-r+s$, and
$z=3^h+A_0$. Then $1<z\le2000\cdot3^r$, $3\nmid z$ and
$h+t=K+6$. If
$$
 L_{\lfloor2000c\log X\rfloor}\mid K+6,                  \tag{2}
$$
then $\varphi(z)\mid K+6$. Consequently
$3^h p\equiv3^h+A_0\equiv0\bmod z$ and $z<p$ for large $X$.
This contradicts primality. `Ternary47.composite` proves this step
given the period congruence and size and coprimality assumptions.

## 3. The same exponents enforce (1), (2) and the band exclusions

Put $P=L_{\lfloor2000c\log X\rfloor}$, $Y=c\log X\log\log X$ and
$T=\lfloor X/P\rfloor$. Set $u_2=u_{13}=1$ and
$u_p=\lfloor\log p/\log5\rfloor$ for all other primes $5\le p\le Y$.
Take $X$ sufficiently large that 13 is included. For $0\le j\le T$
place the vectors
$$
 \left(\left\{2jP u_p\log3/\log p\right\}\right)_{p=2\text{ or }5\le p\le Y}
$$
over primes into boxes of side $1/2048$. Take positive differences $v$
from the smallest index in a most populated box and put $a=Pv-3$.
Then $a\le X$ and (2) holds. For each coordinate there is an integer
$k_p$ with
$$
 n=C\,3^{2Pv}=D_p p^{k_p/u_p},\qquad
 C=2209/729,\qquad C/1.005<D_p<1.005C.
$$
Indeed $p^{1/u_p}\le25$ and $25^{1/2048}<1.005$.
In particular $3<D_p<40/13$. At 2 this gives property 1, at 13 it
gives (1) once $a\ge\sqrt X$. At each $p\ge5$ the mesh ratio is at
least five. Hence for every integer $i$, $n/p^i$ is either at least
$D_p>3$ or at most $D_p/5<2$, giving property 2.

Finally $\log P=O(c\log X)$ by the elementary Chebyshev bound for
the lcm, and the logarithm of the box count is $O(\pi(Y))=O(c\log X)$
for all sufficiently large $X$ at fixed $c$. Both follow from
$\log L_j=O(j)$ by bounding the new prime powers above $\lceil j/2\rceil$
using $\binom{j}{\lfloor j/2\rfloor}$, and counting primes above $\sqrt j$.
Choose $c$ small enough that the product of $P$ with the box count is
at most $X^{\eta/4}$. There are then at least $X^{1-\eta/4}-1$ different
positive differences. Discarding $a<\sqrt X$ leaves at least $X^{1-\eta}$
values for large $X$. This proves all four assertions.

## Checks and scope

Run `python3 Yamamura/Research/check_ternary_47.py` (CPython 3.12.16,
standard library). Direct evaluation of $R_3$ modulo 169 for
$n=510,513,516,519$ gives $52,39,39,39$. The script also checks the
constants and an example $a=3087$. Here $M=2^{9796}$, $e=2647$
in (1), the first second-band entry is at 107 and the first nonsquare
test there or later is at 139. This example illustrates properties 1–3
with a finite cutoff. No explicit upper-row threshold is asserted at
that exponent.

The Lean declarations check the two indicated arithmetic implications.
The norm evaluations, size estimates and simultaneous returns remain
paper arguments. A root surviving **every** second-band test may lack
the prescribed digits at 13. An odd valuation for every residual
composite root is still needed.
