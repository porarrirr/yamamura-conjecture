# A power saving for geometric sequences of roots

Mathematical research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871)
and [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870).
The analytic results are paper candidates. The two Lean modules check the
finite estimates specified below and a family of actual Galois groups in §8.

## 1. Statements

Write $\omega(c)$ for the number of distinct prime factors of $c$.
For fixed odd $b>1$, take any integer $u\ge0$ and any positive odd $c$
with $\omega(c)\le H^{1/125}$. As $H\to\infty$, among
$$
 m_t=cb^t,\qquad u<t\le u+H,
$$
at most $O_b(H^{197/200})$ indices fail to have a
[second-band witness](../../Yamamura/Research/OddSquareCriterion.lean).
This bounds the count of residual roots. A signed version gives the same
bound for the multiplicity of any one rational discriminant squareclass,
uniformly in $u,c$ and that class.
Outside the exceptional set for the trivial class we can take
$\gg_b\sqrt H/(\log H)^2$ distinct witness primes. In particular the
conclusion holds on all prime-power sequences with fixed odd prime base.

The [inverse-residue argument in #972](https://github.com/porarrirr/yamamura-conjecture/blob/5d310499fbdb2530d773b62bb494cb2cd6aeae8e/research/strategies/inverse-towers.md)
gives a saving of order $\log\log H/(\log\log\log H)^2$ and allows
unrestricted $c$ for a prescribed squareclass. Here the power saving
uses the restriction on $\omega(c)$ and the external inputs in §2.
No computable starting threshold is claimed.

**Moving residue classes.** Put $P=\sqrt H$,
$L=\operatorname{lcm}(1,\ldots,\lfloor2P\rfloor)$.
Fix real $\lambda>1,\ 1<\Lambda<3/2$ and allow arbitrary $A\ge1$.
Let $B$ be a positive integer congruent to $b$ at every prime
$P^{0.01604}<r\le P^{0.0161}$. We may also use any fixed integer
$b>1$, including even $b$, in this version. Except for
$O_{b,\lambda,\Lambda}(H^{197/200})$ indices as above, **every odd**
$m$ in the following window and residue class shares a set of
$\gg_{b,\lambda,\Lambda} P/(\log P)^2$ available witnesses (there may
be other witnesses depending on $m$).
$$
 A\lambda^t\le m^2<\Lambda A\lambda^t,\qquad
 m\equiv cB^t\pmod L.                                                    \tag{1}
$$
For the original sequence take $B=b,\ A=c^2,\ \lambda=b^2$ and
$\Lambda=10/9$. Each witness $p$ also proves the symmetric-group
conclusion for all $(mp^j)^2,\ j\ge0$, by `Detects.tower`.

For a version with **prime** roots, use $A=6,\lambda=2,\Lambda=7/6$.
These are the entire third-quarter intervals $[6\cdot2^t,7\cdot2^t)$.
Take any initial unit $c$ modulo $L$ and choose $B$ by CRT, congruent
to $b$ at the full prime powers of $L$ away from $b$ and to 1 on the
others. The count is uniform in the initial unit, with the exceptional
indices allowed to depend on it. For $t\ge H^{3/4}$ each such
progression contains $\gg 2^{t/2}/(\varphi(L)t)$ prime roots by §2.
The conclusion concerns a prescribed orbit of classes. It does not
cover all initial units simultaneously at a prescribed $t$.

Section 7 gives an additional rank statement. For fixed odd $b>1$ and fixed positive odd $c$
and any prime $q\mid b$, the actual conductor factors at
$d=m_t^2/q^j$ for $0\le j<\kappa_{b,c}\log H$ are independent over
$\mathbb F_2$ on valuation rows **above the degree**, with
$O_{b,c}(H^{0.995})$ exceptional indices. This still leaves possible
cancellation with other factors. Neither estimate decides the exceptional
roots one by one.

## 2. Finding primes with a large usable divisor

We use the following external results.

* [Bhargava, Theorem 1 and the dyadic bound on p. 1](https://hexagonmath.org/pdf/2610.00228v1#page=1)
  for primitive roots of a fixed nonsquare integer.
* [Maynard, Definition 2 and Theorem 1.1](https://arxiv.org/pdf/2006.07088#page=2)
  for triply well-factorable weights below level $3/5$.
* [Cureton–Thorner, Theorem 1.1 and Corollary 1.2](https://hexagonmath.org/pdf/2610.00200v2#page=3)
  for the zero-free half-plane $\Re s>31/32$. See also
  [#962, §2](https://github.com/porarrirr/yamamura-conjecture/blob/78b8dac931943cf8fa51b0ff643ee02770d1f816/research/strategies/sparse-band-decoding.md)
  for the same type of splitting estimate.
* The [multiplicative Weil bound, Theorem 3.7](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14)
  in §4.

**Smooth prime estimates used below.** For a fixed smooth compactly
supported function $w$ on $(0,\infty)$, a number field $K$ of degree
$g$ and absolute discriminant $\Delta$, write $\sigma=39/40$.
We use
$$
 \sum_{\mathfrak a}\Lambda_K(\mathfrak a) w(N\mathfrak a/X)
 = X\int w+O_w(X^\sigma(\log\Delta+g)).                                \tag{2}
$$
Indeed Mellin inversion shifts from 2 to $\sigma>31/32$ with only the
pole at 1. To see uniformity, use
[Grenié–Molteni, (3.6)–(3.7)](https://arxiv.org/pdf/1312.4465#page=7)
at $2+iv$. Positivity of the real zero terms, Stirling and the
absolutely convergent Euler product give
$\sum_\rho(1+(v-\Im\rho)^2)^{-1}\ll\log\Delta+g\log(3+|v|)$.
Subtract the logarithmic derivative at $2+iv$ from that at $z+iv$
for $\sigma\le z\le2$. Each zero contributes at most a constant times
that same weight by the fixed horizontal gap. After removing the pole
the bound is uniform on the strip. Rapid decay of the Mellin transform
proves (2). This uses only the identities of the cited paper.

The identical argument for primitive Dirichlet characters of conductor
$D$ gives error $O_w(X^\sigma\log(2D))$ with the main term for the
principal character alone. Use the completed Dirichlet function in
place of the completed Dedekind zeta function. Its single gamma factor
has shift 0 or 1, and the functional equation with the conjugate character
gives the same identity for the real part of its logarithmic derivative
(the real part vanishes on the critical line away from zeros, and the
zeros pair by $\rho\mapsto1-\bar\rho$). Inducing to modulus $L$
costs $O_w(\log(2L)\log(2X))$ from powers of primes dividing $L$.
Orthogonality then gives the smooth progression estimate with main
term $X\int w/\varphi(L)$ for a unit class and these same errors.
This proves the prime supply in (1) by taking a nonnegative bump inside
$(\sqrt6,\sqrt7)$, $X=2^{t/2}$, since
$\log L=O(\sqrt H\log H)=o(t)$ there and higher powers cost
$O_w(\sqrt X\log^2 X)$.

**Choice of divisors.** Write $b^2=a^h$ with $a>1$ a nonsquare
integer and $h$ fixed. Partition $(0.01604,0.0161]$ into 35 disjoint
intervals of equal length. In interval $i$ use all primes $r_i$ with
$\log r_i/\log P$ in that interval, $a$ primitive modulo $r_i$, and
$r_i\nmid c$. The sum of $1/(r_i-1)$ in each part is bounded below
by a positive constant depending on $b$, by summing the primitive-root
estimate on disjoint dyadic intervals. Deleting primes dividing $c$
costs at most $O(P^{0.016-0.01604})$. This is the only use of the
size restriction on $\omega(c)$, and for a unit $c$ there is no loss.

Let $R=\prod_{i=1}^{35}r_i$. Then
$$
 P^{0.5614}<R\le P^{0.5635}.
$$
The indicator of these products is triply well-factorable at level
$P^{0.597}$. For any three capacities with product that level, put
whole parts into the first bin until another part would exceed its
capacity, then do likewise for the second and third bins. Each
unfinished bin loses a factor at most $P^{0.0161}$, and
$37\cdot0.0161<0.597$. Equivalently the sum of the three integer
capacities in parts is at least 35. The Dirichlet convolution of the
three indicators is exact with coefficients at most one because the
prime ranges are disjoint. Empty bins have weight supported at 1.
Maynard's theorem at $P,2P$, with residue 1, now gives
$\gg_b P/\log P$ pairs $(p,R)$ with $P<p\le2P$ prime and $R\mid p-1$.
Each $p$ is counted $O(1)$ times since only boundedly many prime
divisors can exceed $P^{0.01604}$.

Remove primes with $r^2\mid p-1$ for any of the indicated primes $r$,
at cost $O(P^{1-0.01604}+P^{0.0161})$. Also remove those with
$r\mid p-1$ and $2^{(p-1)/r}=1\bmod p$. They split completely in
$\mathbb Q(\zeta_r,2^{1/r})$ by the splitting criterion for $X^r-2$.
The degree is $r(r-1)$ by Eisenstein over a prime above 2, and
$\log\Delta/g\ll\log(2r)$ by the relative polynomial discriminant.
Take a nonnegative majorant of $[1,2]$ in (2) and divide by $g\log P$.
The cost for each $r$ is $O(P/(r(r-1)\log P)+P^{0.975})$, giving
$o(P/\log P)$ in total.

Keep one decomposition for each remaining $p$ in a set $\mathcal P$.
We have $|\mathcal P|\asymp_b P/\log P$ and
$$
 p-1=R_p S_p,\quad (R_p,S_p)=1,\quad R_p\mid\operatorname{ord}_p(2).
                                                                         \tag{3}
$$

## 3. The joint orbit of two primes

Let $g=B^2$ and $v_t=c^2g^t$. We will also allow $v_t$ divided by
a fixed integer $D\le P^{0.01}$ dividing every $v_t$ under consideration,
starting at some $t_0=O(\log P)$, as used in §7. Write $x_t$ for the
result. It is a unit modulo every $R_p$. After $O(\log P)$ initial
indices the sequence $x_t\bmod S_p$ has period dividing $\varphi(S_p)$,
since each prime power in $S_p$ either divides a power of $g$ or is
coprime to $g$. Discard those initial indices only once for all primes.

For an ordered pair $p,p'$ fix $t$ modulo
$U=\operatorname{lcm}(\varphi(S_p),\varphi(S_{p'}))$. In
$$
 G=(\mathbb Z/R_p)^\times\times(\mathbb Z/R_{p'})^\times
$$
the remaining pairs of exponents form a coset of the cyclic subgroup
$K=\langle(g^U,g^U)\rangle$. Repeated factors across the two moduli
are permitted. With $I=[G:K]$ we claim
$$
                  \sum_{p,p'\in\mathcal P} I\le P^{2+o(1)}.             \tag{4}
$$

List all 70 prime coordinates, with repetitions, as $r_1,\ldots,r_{70}$
for this pair. At coordinate $i$ the generator has order
$(r_i-1)/\gcd(r_i-1,hU)$. Adjoining the coordinate replaces the previous
order by the lcm with this one. Consequently
$$
 I\le\prod_i\gcd\left(r_i-1,\ h\varphi(S_p)\varphi(S_{p'})
                           \prod_{j<i}(r_j-1)\right).
$$
Indeed if the previous order is $l$, the increment in index is
$\gcd(r_i-1,hUl)$ and $l\mid\prod_{j<i}(r_j-1)$.
For fixed $S_p,S_{p'}$, all second arguments are positive integers
$D_0\le P^{O_b(1)}$ even after dropping primality of $p,p'$ and
allowing independent coordinates in the stated ranges. For each such
$D_0$,
$$
 \sum_{2\le r\le 2P}\frac{\gcd(r-1,D_0)}r
 \le\sum_{d\mid D_0}\sum_{1\le k\le 2P/d}\frac d{1+kd}
 \le P^{o(1)}
$$
by the elementary divisor bound. Weight each original pair by
$(2P)^2/(S_p S_{p'}\prod_i r_i)\ge1$. Sum the upper bound in reverse
coordinate order using this estimate, then sum the two harmonic series
over $S_p,S_{p'}\le2P$. This proves (4), including diagonal pairs.

## 4. Multipliers on the exponent ring

We give the estimate for a product so that the rank application uses
the very same argument. Take a nonempty set $\mathcal D$ of odd positive
integers with maximum $D_1\le P^\beta$. Use either
$(\beta,\nu)=(0,0.0307)$ or $(0.01,0.0257)$, and $M=P^\nu$.
On fixing $t\bmod U$, (3) gives
$$
 2^{x_t}=A_p\xi_p^{x_t}\pmod p,\qquad
 A_p^{S_p}=1,\quad\operatorname{ord}_p(\xi_p)=R_p
$$
by separating the two coprime parts of the base 2. Write $\chi_p$
for the quadratic character, with value zero at zero. For any
multiplicative character $\psi$ of $(\mathbb Z/R_p)^\times$,
$$
 f_p(x)=\chi_p\left(\prod_{d\in\mathcal D}3(1+(A_p\xi_p^x)^d)\right),
 \qquad
 \left|\frac{1}{\varphi(R_p)}
 \sum_{x\bmod R_p}\psi(x)f_p(x)\right|\le P^{-\nu/2+o(1)}.              \tag{5}
$$
Extend $\psi$ by zero to the full ring. On units all factors are
nonzero since $R_p$ has only prime factors larger than $P^\beta$,
and $A_p$ and $-1$ have order dividing $S_p$.

Use as multipliers the primes $M<i\le2M$ not dividing $p-1$.
There are $M^{1+o(1)}$ of them by the prime number theorem, since
only $O(1)$ can divide $p-1$. For distinct such $i,j$,
$$
 \left|\sum_{x\bmod R_p} f_p(ix)f_p(jx)\right|
 \ll M \left(\sum_{d\in\mathcal D}d\right)\sqrt p .                    \tag{6}
$$
To prove this first consider the product of the polynomials
$1+(A_p X^i)^d$ and $1+(A_p X^j)^d$ over the indicated $d$.
Choose $\alpha\in\mu_{S_p}$ with $\alpha^i=A_p^{-1}$ and a primitive
$2D_1 i$-th root $\zeta$ in the algebraic closure. At $X=\alpha\zeta$,
$A_p X^i$ has order $2D_1$, so exactly the largest $i$-factor vanishes.
The order of $A_p X^j$ is divisible by $i$, so none of the $j$-factors
vanish since $i>2D_1$. The root is simple by separability. It stays
simple under the substitution $X=Y^{S_p}$ since $p\nmid S_p$ and the
root is nonzero. The multiplicative Weil estimate, applied after this
substitution, costs at most $S_p(i+j)\sum d$ times $\sqrt p$.
Omit $Y=0$ and divide by $S_p$, the size of every fibre over
$\langle\xi_p\rangle$, to get (6).

Put $R=R_p$, write $s$ for the number of multipliers, and let $W$
denote the right side of (6). The theorem
[`multiplier_bound`](../../Yamamura/Research/GeometricBand.lean)
gives
$$
 s^2\left|\sum_{x\bmod R}\psi(x)f_p(x)\right|^2
 \le R s(R+sW).
$$
Indeed each substitution $x\mapsto ix$ gives the same sum upon
multiplying the shifted function by $\psi(i)$. Apply Cauchy–Schwarz
on the whole ring before expanding the square. The diagonal costs
$R$ and the off-diagonal costs at most $W$ per pair.
For the second choice of parameters we require
$|\mathcal D|=P^{o(1)}$, as is true for divisors of $D$.
Since $\varphi(R)\asymp R$ and
$W/R\le P^{\nu+\beta+1/2-0.5614+o(1)}=P^{-\nu+o(1)}$,
this proves (5).

## 5. All additive frequencies of the sign products

Define
$$
 F_p(t)=\chi_p\left(\prod_{d\in\mathcal D}3(1+2^{d x_t})\right).
$$
Over the periodic range, $F_p F_{p'}$ has period $T=U|K|\le4P^2$.
Every normalized discrete Fourier coefficient over this period is
bounded in absolute value by $I P^{-\nu+o(1)}$.

In fact, on each residue class of $t\bmod U$ the Fourier weight is a
constant of modulus one times a character of $K$. Extend this character
to $G$ by finite abelian duality. The uniform average over the coset,
twisted by this character, is a sum of $I$ normalized averages on $G$,
each twisted by a character, with unit coefficients. This follows by
expanding the coset indicator using the characters trivial on $K$.
Each average factors into the two sums (5). Averaging the $U$ classes
keeps the bound. The factor $I$ allows the coordinates of the two
primes to overlap completely.

For any interval $\mathcal T$ of length at most $H$ after the preperiod
and any real $\theta$ it follows that
$$
 \frac1H\left|\sum_{t\in\mathcal T}F_p(t)F_{p'}(t)e^{2\pi i\theta t}\right|
 \le I P^{-\nu+o(1)}.                                                   \tag{7}
$$
Fourier inversion costs at most $O(1+(T/H)\log(2T))$ by summing
$\min(1,1/(H\|\theta+j/T\|))$ over $0\le j<T$, treating a zero
denominator as the bound 1. Here $\|\cdot\|$ denotes distance to the
nearest integer and $T\le4H$. In particular no simultaneous
Diophantine lower bounds for logarithms are needed.

## 6. Location of the bands

Choose a fixed smooth nonnegative nonzero function $\rho\le1$
compactly supported in $(\log2,\log(3/\Lambda))$. Put
$$
 w_p(t)=\sum_{e\in\mathbb Z}\rho(\log A+t\log\lambda-e\log p),
 \qquad \mu=\sum_{p\in\mathcal P}\frac{\int\rho}{\log p}
             \asymp P/(\log P)^2 .
$$
On discarding $O_\lambda(\log P)$ initial indices, positive weight
implies $e\ge1$ and $2p^e\le A\lambda^t<\Lambda A\lambda^t<3p^e$.
The translates have disjoint supports. Write $\mathcal T$ for the
remaining indices of the original interval. For any fixed signs
$\sigma_p$, (4) and (7) give
$$
 \frac1H\sum_{t\in\mathcal T}
  \left|\sum_{p\in\mathcal P} w_p(t)\sigma_p F_p(t)\right|^2
       \le P^{2-\nu+o(1)}.                                             \tag{8}
$$
Indeed the Fourier coefficients of each periodization are bounded by
$O((\log p)^{-1}(1+|k|/\log p)^{-2})$ at frequency $k\log\lambda/\log p$
in $t$, so their absolute sum is bounded uniformly.

For the unsigned weights we have the stronger estimate
$$
 \frac1H\sum_{t\in\mathcal T}\left|\sum_{p\in\mathcal P}w_p(t)-\mu\right|^2
      \ll P^{1.9}.                                                     \tag{9}
$$
Remove the constant terms. Truncate at $Y=P^{1/10}$, with error in
mean square $O(P^2(\log P)^2/Y^2)$ from the tail alone. Fix $p$ and
nonzero frequencies $|k|,|l|\le Y$. As $z$ runs from $P$ to $2P$,
$\log\lambda(k/\log p+l/\log z)$ is monotone with derivative of absolute
value $\gg_\lambda 1/(P\log^2 P)$ and range of length $O_\lambda(Y)$.
At most $O_\lambda(Y)$ integers $z$ come within $P^{-1.2}$ of a
resonance, since each inverse interval has length less than one.
All other normalized exponential sums cost $O(P^{-0.8})$.
With the coefficients bounded by a constant the truncated second moment
costs $O_\lambda(PY^3+P^2Y^2P^{-0.8})$. This proves (9).

Except on at most $HP^{-\nu+o(1)}$ indices, the unsigned sum is at least
$3\mu/4$ and the absolute signed sum at most $\mu/4$, by (8) and (9).
Each sign then occurs with weight at least $\mu/4$. For $D=1$ and
$\mathcal D=\{1\}$ take $x_t=v_t$. Since $p-1\mid L$, the actual
exponent $m^2$ in (1) gives the same signs. This proves the common
witness assertion, since $\nu/2=0.01535>3/200$.
[`common_of_sign` and `exception_bound`](../../Yamamura/Research/GeometricBand.lean)
check the residue transfer and the finite bound for missing a common witness,
using the two unnormalized second moments. On the set with no common
witness the two sums coincide, and $\mu^2\le2((x-\mu)^2+x^2)$.

For the squareclass assertion let $n=m^2$, $L_n=\operatorname{lcm}(1,\ldots,n)$
and $V_s=\prod_{1<d\mid s}\operatorname{Res}(\Phi_d,L_n F_n)$ for $s\mid n$.
At a second-band prime the reduction of $L_nF_n$ is a unit scalar times
$(X(X+2))^{p^e}$ by
[the coefficient calculation](../../Yamamura/Research/SecondBandCoefficients.lean).
Taking the resultant against $1+\cdots+X^{s-1}$ gives
$$
 V_s\ \equiv\ \text{a nonzero square times }(2^s+1)/3 \pmod p
                                                                         \tag{10}
$$
since $s$ is odd, including when $p\mid s$. The left polynomial is monic,
so loss of degree on the right is harmless. By
[the exact identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
$V_n$ has the squareclass of the discriminant. For prescribed squarefree
integer $z\ne0$, take $\sigma_p=(z/p)$ if nonzero and 1 otherwise.
If $V_n$ has class $z$ then $V_n=z y^2$ with $y$ integral. All active
primes have $p\nmid V_n$ by §4, so all twisted signs are positive.
The estimate follows. Separability excludes class zero.

## 7. Independence on a growing set of upper conductors

Now fix $b,c$ odd, $b>1$, and $q$ a prime dividing $b$. Write
$n=c^2 b^{2t}$ and $R_d=\operatorname{Res}(\Phi_d,L_n F_n)$.
Here $R_d$ uses a conductor subscript, distinct from the prime-indexed
divisor of $p-1$ in (3). Take
$$
 \kappa=\min\{0.001/\log q,\ 0.001/(2^{\omega(bc)}\log 2)\},
 \quad J=\lceil\kappa\log H\rceil,\quad D=q^J\operatorname{rad}(bc)/q.
$$
Discard $O_{b,c}(\log P)$ initial indices so that $D\mid n$ and
$n/D>1$. Then $D\le P^{0.01}$ for large $H$, and
$2^{\tau(D)}\le H^{0.0005+o(1)}$ since $\tau(D)=(J+1)2^{\omega(bc)-1}$.
Use $B=b$, $A=c^2$, $\lambda=b^2$, $\Lambda=10/9$ and $x_t=n/D$.
For every nonempty subset $\mathcal D$ of the divisors of $D$, apply
§§3–6 with $\nu=0.0257$ and all signs positive. By (10) each product
of the $V_{d n/D}$ indexed by this subset has a negative symbol at
an active prime outside its exceptional set. The union has size
$$
 \le H^{1-0.0257/2+0.0005+o(1)}=O_{b,c}(H^{0.995}).
$$
Hence all those cumulative products are independent in rational
squareclasses at the same degree.

By Möbius inversion $R_{n/q^j}$ has the class of the product of
$V_{n/(q^j e)}$ over $e\mid\operatorname{rad}(n/q^j)$. For $0\le j<J$
each denominator $q^j e$ divides $D$. In any nonempty selection of
these conductor factors the largest selected $j$ contributes the unique
term with denominator exactly $q^{j+1}$. This persists even after
multiplying by $V_n$. Thus the $J$ top factors **and** the full product
are independent before deletion.

Here is why the $J$ factors alone remain independent at primes $p>n$.
We give the support argument to specify its range, using the compression
in [#982, §§1–3](https://github.com/porarrirr/yamamura-conjecture/blob/d675162acb69c7bde093a79a1b94fb1be2963fb9/research/strategies/top-odd-order.md).
For $p\le n$ prime to $n$ dividing $R_d$, put $f=\operatorname{ord}_d(p)$.
At a primitive $d$-th root the reduction, after removing a unit and
Frobenius, is $\sum_{i=1}^k X^i/i$ with $k=\lfloor n/p^e\rfloor<p$
and $p^e\le n<p^{e+1}$. Removing the factor $X$ gives $f\le k-1$.
Then $F=\operatorname{ord}_n(p)\le(n/d)f$ by reduction of unit groups,
so $pF<C n$ for $C=q^J$ and all the indicated $d$.

Put $r=\operatorname{rad}(n)$, $h_0=\gcd(F,n/r)$. For $\ell^a\parallel n$
the principal $\ell$-part of the local order divides $h_0$. By lifting
the exponent,
$p^{\ell-1}=1\bmod \ell^{a-v_\ell(h_0)}$. These congruences give at
most $\varphi(r)$ residue classes modulo $n/h_0$, as each unit root
modulo $\ell$ lifts uniquely. Since $p<C n/h_0$, all possible such
primes together number at most $C\varphi(r)\tau(n/r)$. The primes
dividing $n$ contribute at most $\log n$ more in logarithmic weight.
To compare $C$ with $n$ uniformly, omit $t<(\log H)^2$, which is absorbed by the exceptional
count. Since $r$ is fixed, $\tau(n/r)=n^{o(1)}$. Now $C\le H^{0.001+o(1)}=n^{o(1)}$ and the logarithmic weight
at primes up to $n$ is $n^{o(1)}$.

Every $R_d$ is positive by conjugate pairing and
[nonvanishing](../../Yamamura/Research/ClearedTruncatedLog.lean).
At each prime $n/2<p<n$ the reduction of $L_nF_n$ is a unit times $X^p$,
so every $R_d$ is a square unit there. For a nonsquare product let
$z>1$ be its squarefree part. The associated primitive quadratic
character of conductor at most $4z$ is 1 at all these primes.
Applying the smooth character estimate in §2 to a nonnegative nonzero
bump inside $(1/2,1)$, with $X=n$, gives
$n\ll n^{39/40}\log(4z)$ after discarding higher powers.
Thus $\log z\gg n^{1/40}$. Removing the small primes still leaves
logarithmic weight $\gg n^{1/40}$ at odd valuations above $n$.
The support estimate only applies to the indicated upper factors.
The independence assertion including $V_n$ was made before that removal.

## 8. A separate kernel-checked family

[GeometricTernary.lean](../../Yamamura/Research/GeometricTernary.lean)
defines a single 278-bit modulus $M$ prime to 3. For every
$3\le t\le4096$, all odd $m$ satisfying
$$
 9^t\le m^2<10\cdot9^{t-1},\qquad m\equiv3^t\pmod M
$$
have a common prime $p\le10000$ with `Detects m p` and the tower
conclusion. At $m=3^t$, `ternary_powers` includes $t=1,2$ by the
existing prefix theorem. No analytic inputs are used for these results.
For each $t$ the 27-bit word $8192p+e$ gives both the band and the
exponent test. The checker proves primality, divisibility of $M$ by
$p-1$, both endpoints and the negative Euler value in the kernel.
The 32 chunks can be checked separately.

The [independent table reconstruction](../../Yamamura/Research/check_geometric_band.py)
uses trial division, iterated prime powers and Python modular powers.
There are 4,094 words, 234 distinct primes and maximum prime 9,941.
Of those central roots 912 meet the third-quarter condition and 290
whole windows fit inside such an interval. The script also exhibits a
1,928-bit prime root at $t=1216$ with a 3,855-bit third-quarter degree.
For this last check $q=1+k2^{966}$ with $0<k<2^{966}$ and
$3^{(q-1)/2}\equiv-1\bmod q$. Every prime factor of $q$ therefore has
3 of order divisible by $2^{966}$ and exceeds $\sqrt q$, proving
primality. The example, counts and reconstruction are outside Lean.

~~~sh
python3 Yamamura/Research/check_geometric_band.py
lake build Yamamura.Research.GeometricBand Yamamura.Research.GeometricTernary
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/geometric-audit.json
~~~

The first unresolved goal for this approach is to rule out **every**
exceptional exponent, already for $m=3^t$. At a fixed residual root
the second-band test in the definition cannot give a negative
character. A proof for that root would need another test or a
contradiction from the structure of the exceptions.
