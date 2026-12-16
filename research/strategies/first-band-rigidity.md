# A common first band permits at most one small nontrivial squareclass

[Issue #871](https://github.com/porarrirr/yamamura-conjecture/issues/871)
and [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870).
Graph item `first-band-rigidity`. This is a paper argument using the
classical Burgess bound, Selberg sieve and prime number theorem. The two
finite steps in Sections 1 and 3 below are proved in Lean. We do not use a
zero-free region or assume the external GRH bridge.

## 1. Statement for the actual coefficients

Fix $0<a<b$. For all sufficiently large $X$, take **all** degrees $n$
such that every prime $p\in(aX,bX]$ satisfies $p^e\le n<2p^e$
for some $e=e(n,p)\ge1$. Use
$$
 A_n=\operatorname{lcm}(1,\ldots,n) F_n,\qquad
 R_d(n)=\operatorname{Res}(\Phi_d,A_n),\quad d>2.
$$
Form any finite products of these integers, even across degrees.
Among their positive squarefree parts $D$ with
$1<D\le X^{26/25}$ there is at most **one distinct value**.
The claim also holds for the positive squarefree representatives of
the subgroup they generate. Inverses have the same squareclass.

For example take $a=3/4$, $b=9/10$, $X\le n\le 7X/5$.
This covers every subproduct at a single prescribed odd square in this
range, and all possible pairs of such subproducts across the range.
At $n=q^2$, the lower packet, upper packet and their product cannot
exhibit two *different* nontrivial small classes. In particular if both
packets have small nontrivial classes they cancel. The trivial class is
deliberately excluded from the count. This does **not** rule out that
cancellation, nor any pair of identical large classes.

For the proof, write $L=L_n$ and $Q=p^e$. Then $A_n\bmod p=cX^Q$ with
$c=L/Q\ne0\bmod p$. Every other coefficient has positive valuation.
Monicity of $\Phi_d$ permits the drop in the second degree of the
resultant, $\Phi_d(0)=1$, and $\varphi(d)$ is even. Thus
$$
 R_d(n)\equiv c^{\varphi(d)}\pmod p .
$$
This is a nonzero square even for $p\mid d$. Within each degree
[FirstBandPackets.simultaneous and character](../../Yamamura/Research/FirstBandPackets.lean)
verify the formula and the Legendre symbol after extracting any integral
square. Multiplying units gives the same result across degrees. Each
$R_d(n)$ is positive since its complex roots of evaluation occur in
conjugate pairs and the reduction excludes zero. Therefore $\chi_D(p)=1$
throughout the interval, where $\chi_D$ is the primitive quadratic
character of $\mathbb Q(\sqrt D)$.

In particular, if two **nonsquare** degrees $n_i\equiv1\bmod4$ in the
example range have square discriminants, their degree squarefree parts
coincide. Indeed the full product has class $n_i$ by
[the exact formula](../../Yamamura/Research/TruncatedLogConductorProduct.lean).
The same conclusion follows if only the first-band
tests $(n_i/p)=1$ hold. Compare the polylogarithmic count from
[#688](https://github.com/porarrirr/yamamura-conjecture/pull/688)
and the small-conductor lower bound from
[#926](https://github.com/porarrirr/yamamura-conjecture/pull/926).
Using GRH and a smoothed explicit formula one expects no nontrivial
class in this polynomial range. The purpose here is a classical
argument with a small number of inputs.

## 2. A weighted second moment for two distinct characters

Suppose two such $D_i>1$ exist. Put $\chi_i=\chi_{D_i}$.
Their product is nonprincipal. Its inducing conductor is at most
$16X^{52/25}$ and each individual conductor at most $4X^{26/25}$.
Write $I=(aX,bX]$, $M=(b-a)X/\log X$ and
$$
 t_0=4999/10000,\qquad t_1=t_2=2399/10000,\qquad z_i=X^{t_i}.
$$

For completeness take the usual real Selberg coefficients at level $z$,
$$
 G_d(y)=\sum_{j\le y,\ (j,d)=1}\frac{\mu^2(j)}{\varphi(j)},\quad
 \lambda_z(d)=\frac{\mu(d)d}{\varphi(d)}
       \frac{G_d(z/d)}{G_1(z)}\quad(d\le z),\qquad
 A_z(v)=\sum_{d\mid v,\ d\le z}\lambda_z(d).
$$
Here $A_z$ denotes a weight on integers, distinct from the polynomial
$A_n$ above. We have $\lambda_z(1)=1$, $|\lambda_z(d)|\le1$ by
including all multiples $kj$ for $k\mid d$ in $G_1(z)$ for squarefree
$d$. Also $G_1(z)=\log z+O(1)$ by convolution with $1/j$ (the residual
Euler factors have coefficients $1/(\ell(\ell-1))$ and
$-1/(\ell(\ell-1))$ at $\ell,\ell^2$). The residual series is
absolutely convergent with a logarithmic moment and has sum 1.
The Selberg diagonalization gives
$$
 \sum_{v\in I} A_z(v)^2
  =(b-a)X/G_1(z)+O(z^2).
$$
Indeed $1/[d,e]=\sum_{h\mid d,e}\varphi(h)/(de)$, and Möbius
inversion gives $\sum_{h\mid d,\ d\le z}\lambda_z(d)/d=
\mu(h)/(\varphi(h)G_1(z))$ for $h\le z$.
See also [Ford, Sieve methods, §4](https://ford126.web.illinois.edu/sieve2023.pdf).

Put $U_0=A_{z_0}$, $U_i=\chi_i A_{z_i}$ for $i=1,2$.
Each diagonal sum is at most $(1/t_i+o(1))M$.
For $i<j$ the sum of $U_iU_j$ is $o(M)$, as follows.
In each term put $h=[d,e]\le X^{t_i+t_j}$. On multiples $v=hw$
the character is multiplicative, including when it is zero.
If $i=0$, the interval in $w$ has length $\gg X^{0.2602}$,
against the conductor fourth-root exponent $0.26$.
If $i=1$, the corresponding exponents are $0.5202$ and $0.52$.

Here are details to keep uniformity in the modulus explicit. For an
odd squarefree primitive modulus $q>1$ the
[Burgess bound](https://doi.org/10.1112/blms.12990) for any fixed
integer $r\ge2$ and $\eta>0$ gives
$O_{r,\eta}(H^{1-1/r}q^{(r+1)/(4r^2)+\eta})$ for an interval
of length $H\ge1$, also for $H>q$ by removing complete periods.
The primitive quadratic character has odd squarefree part of its
conductor and a factor of conductor at most 8. Split into classes
modulo 8 and absorb the invertible step into a translate modulo the
odd part. If the odd part is 1 the remaining nonprincipal character
has bounded partial sums. For an imprimitive product exclude extra
primes by inclusion-exclusion. Each divided interval contributes
at most the same bound with the original $H$, including a possible
single endpoint when its length is below 1. The divisor cost is
$X^{o(1)}$. Taking $r$ large enough and then $\eta$ small enough
gives $O((X/h)X^{-\delta})$ for some fixed $\delta>0$ in both
cases. Finally $\sum_{d,e\le X}1/[d,e]\ll(\log X)^3$ by summing
over the gcd. Hence
$$
 \frac1M\sum_{v\in I}(2U_0(v)+U_1(v)+U_2(v))^2
 \le 4/t_0+2/t_1+o(1)<16.34+o(1).                       \tag{1}
$$

## 3. The missing mass comes from semiprimes

Primes contribute $16+o(1)$ on the left of (1), which alone is
insufficient. Use also $v=\ell s\in I$ with both factors prime and
$X^{1/4}<\ell\le X^{2/5}$. Here $s>X^{t_0}$ for large $X$.
Exclude the terms sharing a prime with either conductor. There are
$O(1)$ such prime divisors above $X^{1/4}$, each costing $O(X^{3/4})$
integers. On the remaining terms $U_1,U_2\in\{-1,1\}$. Uniformly with
$u=\log\ell/\log X$,
$$
 U_0=1+\lambda_{z_0}(\ell)=u/t_0+o(1)>1/2,
$$
since removing multiples of $\ell$ in $G_1$ costs $O(\log X/\ell)$.
The squared sum is at least $(2-2U_0)^2$ for **every** choice of the
two signs. This is the step checked, with the six moments retained, by
[FirstBandEnergy.two_character](../../Yamamura/Research/FirstBandEnergy.lean).

For each $\ell$ the prime number theorem counts
$(1+o(1))M/(\ell(1-u))$ choices of $s$, uniformly since
$X/\ell\ge X^{3/5}$. There is no double counting. Partial summation
over $\ell$ therefore gives a further contribution at least
$$
 \int_{1/4}^{2/5} \frac{(2-2u/t_0)^2}{u(1-u)}\,du+o(1)>0.37+o(1).
$$
For a rational check, at $t_0=1/2$ the integral is
$4\log 2-12/5$, and for the chosen $t_0$ the squared numerator drops
by less than $2/1000$ throughout. The integral of the reciprocal
denominator is $\log2$. Use $0.6931<\log2<0.694$.
This contradicts (1), proving uniqueness. The proof gives no
effective cutoff here.

## Reproduction and boundary

Run `lake build Yamamura.Research.FirstBandPackets Yamamura.Research.FirstBandEnergy`
and `python3 Yamamura/Research/check_first_band_rigidity.py`.
The latter checks the numerical margins by exact fractions and directly
computes actual resultants for $2\le n\le81$, $3\le d\le25$ and every first-band prime power with positive exponent. Python 3.12.16 and SymPy 1.14.0 checked 13,708 triples, including 1,564 with $p\mid d$ and 3,979 with $e>1$. Neither the
asymptotic prime estimates nor the passage to the integral are
formalized. The remaining issue is to exclude the **trivial** class
of the full product at every prescribed residual odd square, including
when all nontrivial proper products have large representatives.
