# Rational exponents in the second band

For [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) and
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The distribution and independence arguments here are **paper proof candidates**.
[The Lean file](../../Yamamura/Research/RationalSquarePeriod.lean) proves
the finite detection bound and two families with no analytic assumptions.

## Results

Write $D_n=\operatorname{disc}(F_n)$. Fix $1/3\le\lambda\le1$ and let
$P=(\log X)^\lambda$, $L=\log P$. For $t=A/B$ in lowest terms, $B>0$, put
$$
 E_t(n)=\sum_{\substack{P^\theta<q\le P^{1-\theta}\\q\ {\rm prime}\\
                     Bn\not\equiv A\bmod q}}\frac1q .
$$
All parameters describing the rational numbers below are fixed before $X$ grows.
The constants $\theta\in(0,1/10)$ and $\kappa>0$ may depend on these data and on
$\lambda$. The following claims are for all sufficiently large $X$.

1. Fix **any rational square** $t\ne1$, including zero. Each prescribed odd
   $m\in[X,1.01X]$ with $E_t(m^2)<\kappa$ has $\gg P/L^3$ distinct
   `OddSquare.Detects` primes in $(P,2P]$. Thus $D_{m^2}$ is nonsquare
   and the Galois group is symmetric. A residual root must fail this
   inequality for each such fixed $t$.
2. Fix distinct rational squares $0<t_1,\ldots,t_h<1$. For prescribed odd
   $m_i\in[X,1.01X]$ with $\sum_i E_{t_i}(m_i^2)<\kappa$, **every** vector
   of $h$ quadratic signs of the actual discriminants occurs at
   $\gg P/L^3$ common second-band primes. Here the sign of a rational
   of even valuation means the character of its unit. In particular
   the $h$ classes are independent over $\mathbb F_2$.
3. Fix positive integers $f_i$ and multiplicatively independent reduced
   fractions $0<u_i/v_i<1$ with **odd** $u_i,v_i$. Take an odd root
   $m=\prod_i r_i^{f_i}\in[X,1.01X]$ with distinct primes $r_i$.
   If $\sum_i E_{u_i/v_i}(r_i)<\kappa$, then **all** integer resultants
   $R_d=\operatorname{Res}(\Phi_d,L_n F_n)$, $1<d\mid n=m^2$,
   $L_n=\operatorname{lcm}(1,\ldots,n)$, are independent modulo squares.
   All sign vectors occur with the same lower bound as in 2.
   For example at a prescribed prime $m=r$ the condition on $3r-1$
   gives both columns $R_r,R_{r^2}$, including their product. The
   result also applies to prime powers and any fixed factorization pattern.

In 1 and 2 the choices $bm\equiv\pm a\bmod q$ for $t=(a/b)^2$ may vary
independently with $q$. In 3 the signs in the linear congruences are fixed.
In all cases the prime giving a nonsquare unit need not be the prime of
odd valuation. A negative sign of the **full** product at one place
implies an odd valuation somewhere since the nontrivial odd cyclotomic
factors are positive by conjugate pairing. These criteria exclude roots
from the residual set. They give no bound forcing the congruence
hypothesis for an arbitrary survivor.

[PR #944, §6](https://github.com/porarrirr/yamamura-conjecture/blob/df946139b8c5a6eb5abf576ea8f33591c325f211/research/strategies/short-window-binary-rank.md)
uses small integer exponents. In [#65](https://github.com/porarrirr/yamamura-conjecture/blob/5eeeb68d0402bc1407dfc1a216243c324f8f90e9/research/strategies/rational_slope_squareclasses.md)
the slope is rational but the exponent after reduction is integral.
[#190](https://github.com/porarrirr/yamamura-conjecture/blob/cce6c852df8d960f53e65445501125f0e523077b/research/strategies/negative-half-shift-cyclotomic.md)
obtains candidates without a size guarantee.
Here the exponent itself may be nonintegral, and the prescribed
root stays fixed throughout the selection. Unlike the density
estimates of [#923](https://github.com/porarrirr/yamamura-conjecture/pull/923)
and [#924](https://github.com/porarrirr/yamamura-conjecture/pull/924),
the hypothesis is a test on the given input. [#929](https://github.com/porarrirr/yamamura-conjecture/pull/929)
allows growing families in a specially constructed progression.

## 1. Finite transfer

At $p\ge5$ in the band $2p^e\le n<3p^e$, $e\ge1$, reduction gives
$L_nF_n=(cT(T+2))^{p^e}$ with $c=L_n/(2p^e)$ a unit.
For any odd $d\mid n$, $d>1$, put
$$
 V_d=\prod_{1<j\mid d}R_j
     =\operatorname{Res}(1+T+\cdots+T^{d-1},L_n F_n).
$$
Monicity, the even degree and Frobenius give
$$
 V_d\equiv c^{d-1}(1+2^d)/3\bmod p .
$$
This evaluation allows $p\mid d$. It uses the same polynomial $L_nF_n$
for every divisor. At an odd square $n=m^2$, $V_n$ represents $[D_n]$
by [the checked identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean).
For all divisors at once the incidence matrix $j\mid d$ is unitriangular
in increasing order. If all $V_d$ are units, so are all $R_j$.
Hence arbitrary signs on the $V_d$ give arbitrary signs on the $R_j$.

Take $s,z\in\mathbb F_p$ with $s^2=1$, $s z^B=2$, $z^w=1$. For any
odd $d$ with $Bd\equiv A\bmod w$ one has
$$
 2^d=s z^A.                                                     \tag{1}
$$
This is `evaluate`. In particular, even $B$ does not require division
by $B$ modulo the even number $p-1$. For the negative sign at $d=m^2$,
`Seed.detects` gives the actual discriminant test.
For squarefree periods $w_p$, test weights $0\le W_p\le1$, and costs
$b_q\ge\sum_{p:q\mid w_p}W_p$, `detection_bound` gives at least
$$
 \sum_p W_p-\sum_{q\nmid Bm^2-A} b_q
$$
successful tests, with the last sum over the supplied period primes.
It assumes $A\le Bm^2$. The same counting argument for a simultaneous
row charges its loss to the union of the missing primes.

## 2. Why the signs can be chosen independently

We first treat any finite set of distinct fractions $0<t_i=A_i/B_i<1$
in lowest terms with these two properties.

* Each $B_i$ is odd or divisible by 4.
* Each $A_i$ is odd or divisible by 4.

They include all the fractions in claim 2, and the distinct monomials
$\prod_i(u_i/v_i)^{e_i}$ with $0\le e_i\le2f_i$, some $e_i>0$, in claim 3.

Write $H=\operatorname{lcm}_i B_i$, $\gamma=2^{1/(2H)}$ positive and
$C$ a cyclotomic field containing $\mu_{8H}$. We claim that
$$
              3(1+2^{t_i})                                     \tag{2}
$$
are independent modulo squares in $C(\gamma)$. The assertion persists
when the cyclotomic field is enlarged.

### Descent to the denominators used in a relation

Take a nonempty subproduct $N$, and use the lcm $D$ of **its own**
denominators. Write $\alpha=2^{1/D}$, $F=\mathbb Q(\alpha)$,
$k=F\cap C$. Then $k=\mathbb Q$ for odd $D$ and
$k=\mathbb Q(\sqrt2)$ for even $D$. Indeed an element of $k$ has all
conjugates real, since it is real and $C$ is abelian over $\mathbb Q$.
Write it as $\sum_{j<D}a_j\alpha^j$ with rational $a_j$. Evaluating at
$\zeta_D^i\alpha$ gives a real discrete Fourier transform, so the real
coefficients $a_j\alpha^j$ at $j$ and $D-j$ agree for $0<j<D$.
By Eisenstein these pairs vanish unless $2j=D$.

Consequently $[C(\alpha):C]=D/\gcd(D,2)$ and
$[C(\gamma):C]=H$. The latter extension is cyclic by the action on
$\gamma$. If $N$ becomes square in $C(\gamma)$, either it is already
square in $C(\alpha)$, or its square root generates the unique quadratic
step over $C(\alpha)$.

* For odd $D$, such a step is possible only if $H$ is even, and is
  obtained by adjoining $2^{1/4}$. This radical is outside $C$ because
  its real pure field has nonreal conjugates, and stays outside the
  odd degree extension $C(\alpha)$. In that case $N/\sqrt2$ would be a
  square in $C(\alpha)$. Its norm to $C$ is a nonzero rational number
  divided by $(\sqrt2)^D$, a nonsquare in $C$. Indeed one may first
  enlarge $C$ to contain the square root of that rational number
  (a quadratic field is cyclotomic). The degree calculation is unchanged.
* For even $D$ the extra quadratic step is obtained by adjoining
  $\sqrt\alpha$, by the same degree calculation. Thus $N$ or $N/\alpha$
  must be a square in $C(\alpha)$.

An element of $F^\times$ square in $FC$ lies in $k^\times F^{\times2}$.
In fact $C/k$ is Galois and $F\cap C=k$, so the quadratic subfields
over $F$ are obtained by base change from $k$. At 2, normalize the
valuation by $v(\alpha)=1$. Every factor of $N$ is a unit. For even
$D$, $4\mid D$ and $v(k^\times)=(D/2)\mathbb Z$. Thus $N/\alpha$ has
impossible odd valuation. It remains to exclude $N\in k^\times F^{\times2}$.

### The dyadic calculation

The completion is totally ramified, with integral basis
$1,\alpha,\ldots,\alpha^{D-1}$ over $\mathbb Z_2$ by Eisenstein.
We may take the factor from $k$ and the square root both to be units.
For odd $D$ the valuation of the rational factor is an even multiple
of $D$. For even $D$, a factor from $k$ might instead be $\sqrt2$
times a unit modulo squares. In that case
$\sqrt2=\alpha^{D/2}$ is itself a square in $F$, so it can be absorbed.
Reduction modulo 2 is therefore in $\mathbb F_2[T]/T^D$ and every
unit of $k$ and every square has only even powers of $T$.

Put $j_i=Dt_i$ for the selected indices, so the $j_i$ are distinct
integers strictly between 0 and $D$. If any is odd, the least odd
$j_i$ gives a nonzero odd coefficient in $\prod_i(1+T^{j_i})$.
No other selection can give that exponent. This includes every even
$D$, by choosing a denominator with maximal 2-part.

Otherwise $D$ is odd and all $j_i$ are multiples of 4. Remove $3$ from
each factor and divide by the squares $(1+\alpha^{j_i/2})^2$. Each
remaining unit is
$$
 1-\frac{2\alpha^{j_i/2}}{(1+\alpha^{j_i/2})^2}.
$$
The valuation of their product minus 1 is exactly
$D+\min_i j_i/2$, odd and strictly between $D$ and $2D$.
Dividing by a rational 2-adic unit leaves this depth unchanged if
that unit is 1 modulo 4, and gives depth $D$ otherwise. A square unit
cannot have odd depth below $2D$: for $y=1+z$ with $v(z)>0$,
$v(y^2-1)$ is $2v(z)$ if $v(z)<D$ and at least $2D$ otherwise.
This proves the claim.

### Frobenius choice

Take $C$ large enough to contain the roots of unity at the odd primes
dividing the norms of (2), and at 3. Extend complex conjugation on
$C(\gamma)$ to the multiquadratic extension by the square roots of (2).
Independence gives **any** chosen signs on those square roots since
the radicands are fixed. Extend to a normal closure $K/\mathbb Q$.
We may choose the cyclotomic modulus supported on 2, 3, the primes of
$H$ and the numerator primes of those norms. The binomial discriminant
and the quadratic equations show that no other prime ramifies in $K$.

Use primes whose Frobenius is conjugate to the chosen element or to any
generator of its cyclic subgroup. All such powers are odd, so each has
the same required actions after choosing a place over $p$. In particular
$p\equiv7\bmod8$, and $p\equiv-1$ at every odd ramified prime.
The reduction of $\gamma$ belongs to $\mathbb F_p^\times$.
For each $i$ take $s=1$, $z=\gamma^{2H/B_i}\bmod p$ in (1).
It is a square and $z^{B_i}=2$, hence $w=(p-1)/2$ works. The actions on
the square roots give exactly the requested quadratic signs.
For claim 3 the linear congruences at each $q\mid w$ imply the
corresponding monomial congruences for all $d\mid n$, since $q$
avoids the fixed denominators. Section 1 then transfers the signs.

## 3. Single squares outside the open unit interval

For each case we produce a nonempty union of conjugacy classes,
closed under replacing an element by any other generator of its
cyclic subgroup, with the following properties. There is a fixed
$h_0=2$ or $8$ with $w=(p-1)/h_0$ odd. No odd ramified prime divides
$w$, and (1) gives a negative seed. Finitely many primes can be ignored.

**Nonintegral $A/B>1$, even $B$.** Use the same fields as in §2 with
$H=B$, so $4\mid B$ and $A$ is odd. By descent it suffices to exclude
$3(1+\alpha^A)\in k^\times F^{\times2}$. Its two real images at
$\alpha$ and $-\alpha$ have opposite signs while both embeddings fix
$k=\mathbb Q(\sqrt2)$. Use the same Frobenius choice and $h_0=2$.

**Nonintegral $A/B>1$, odd $B$.** Use $F=\mathbb Q(\alpha)$ for
$\alpha=2^{1/B}$ and $C$ containing $\mu_{8B}$. We use
$$
     \beta=3(1-(-1)^A\alpha^A).
$$
Here $\beta$ is nonsquare in $FC$. Otherwise $\beta$ is a rational
number times a square in $F$ by the descent above. Put
$U=1-(-1)^A\alpha^A$ and $M=N_{F/\mathbb Q}(U)=1-(-1)^A2^A$
using $\gcd(A,B)=1$. Since $B$ is odd this would imply $U/M$ is
a square in $F$.

For any odd prime $l$ occurring to odd exponent in $M$, write
$B=l^j B'$ with $l\nmid B'$. If $B'>1$, in
$\mathbb Q(2^{1/B'})$ choose a prime over $l$ at which
$1-(-1)^A(2^{1/B'})^A$ is nonzero modulo that prime.
Indeed $T^{B'}-2$ is separable modulo $l$ and at most one root can
annihilate that expression, by coprimality. The polynomial
discriminant is prime to $l$, so the place is unramified. Above it in
$F$ there is a place of odd ramification index by the odd relative
degree. There $U$ is a unit by raising to $l^j$ in the residue field
(equivalently use $(2^{1/B})^{l^j}=2^{1/B'}$).
This contradicts squareness of $U/M$. Thus $B$ would have to be
a power of **each** such $l$.

There are at least two. For odd $A>1$ the exponent of 3 in $2^A+1$
is $1+v_3(A)$, odd because $A$ is a square. The quotient by 3 is
3 modulo 8 and thus has another prime to odd exponent. For even $A$,
$4\mid A$ and $2^{A/2}-1,2^{A/2}+1$ are coprime odd nonsquares:
they lie strictly between consecutive squares on either side of
$(2^{A/4})^2$.

Enlarge $C$ at the odd primes of $3M$. Prescribe 3 modulo 8 and
$-1$ modulo the odd part of the cyclotomic modulus. This extends
while fixing $\alpha$ since $F\cap C=\mathbb Q$. Make the action on
$\sqrt\beta$ negative, and pass to the normal closure as before.
Now $s=-1$, $z=-\alpha\bmod p$, $h_0=2$. Indeed $z^B=-2$ is a
square at $p\equiv3\bmod8$ and $B$ is odd, so $z$ is a square.
This explains the sign in (1).

**Positive integral square $A>1$.** Use $p\equiv7\bmod8$ and $h_0=2$,
$s=1$, $z=2$. There is an odd prime $l\ge5$ to odd exponent in
$3(1+2^A)$. For odd $A$ this was shown above. For even $A$ use that
$2^A+1$ lies just above a square and is prime to 3. At the remaining
odd prime factors prescribe $p\equiv-1$. At $l$ one can choose a
nonzero class different from 1 giving the required sign by
quadratic reciprocity, since each sign has at least two choices
before excluding 1. Use the corresponding cyclotomic field.
Generators of the same cyclic subgroup preserve the quadratic sign
and keep each imposed nonidentity residue nonidentity.

**Zero.** Prescribe $p\equiv41\bmod48$ and a fixed eighth root of 2
modulo $p$. The automorphism on $\mathbb Q(\zeta_{48})$ fixes
$\sqrt2$, exactly the intersection with $\mathbb Q(2^{1/8})$.
Hence we may extend it fixing $2^{1/8}$ and take the corresponding
classes. Only 2 and 3 can ramify. Here $h_0=8$, $w$ is odd,
$2^w=1$ and $(6/p)=-1$. Use $A=0,B=1,s=1,z=2$.
At the excluded exponent 1, (1) instead gives 9 for the untwisted
seed. No assertion about that case follows from this argument.

## 4. Common prime supply with fixed Frobenius conditions

Here are details for inserting a **fixed** number field into the
weighted selection of [#829](https://github.com/porarrirr/yamamura-conjecture/blob/83f23073a0a779e4005d24ae62540c429ff21cf0/research/strategies/sublog-root-windows.md)
and #944. The extra issue is a nonlinear phase on prime ideals.
We only need classes closed under replacing an element by a generator
of its cyclic subgroup.

Let $\mathcal C$ be one of the unions above in a fixed Galois field
$K$, of density $\delta=|\mathcal C|/[K:\mathbb Q]>0$.
Put $J=\log(X^2/(5/2))$. Periodize $\psi(Lu)$, where $0\le\psi\le1$
is smooth, nonzero and supported on $(-1/100,1/100)$, to obtain $w_0(u)$.
Set $W(y)=w_0(J/\log y)$ and $\beta_0=\int_0^1 w_0\asymp1/L$.
For $P<y\le2P$, $W(y)>0$ implies $|J-e\log y|<0.02$ for some integer
$e>0$, whence $2y^e<m^2<3y^e$ for the whole root interval.

For some $\nu>0$, every fixed $R>0$, with sums in $(P,2P]$, we use
$$
 \sum_{\substack{v\le P^\nu\\(v,\Delta_K)=1}}
 \max_{(a,v)=1}\left|
  \sum_{\substack{p\equiv a\bmod v\\{\rm Frob}_p\in\mathcal C}}
    W(p)\log p-\frac{\delta\beta_0 P}{\varphi(v)}
 \right|\ll_R P/L^R.                                            \tag{3}
$$
For every fixed $\rho>0$ we also need, on integers, for $v\le P^{1-\rho}$,
$$
 \sum_{y\equiv a\bmod v} W(y)
   =\beta_0 P/v+O_\rho(P^{1-\nu_\rho}/v)                         \tag{4}
$$
with some $\nu_\rho>0$, including nonreduced classes.

The zero mode of (3) is the Chebotarev Bombieri–Vinogradov theorem
of Murty and Murty, [statement in Ji–Kazdan–McDonald, Theorem 4.1](https://arxiv.org/pdf/1907.12529#page=9),
by partial summation and the prime number theorem with log savings.
Coprimality to the discriminant ensures the required trivial
intersection with the cyclotomic field. We do not assume that the
same result holds for moduli containing ramified primes.

### Nonzero modes

Write $\mathrm e(x)=\exp(2\pi i x)$. The Fourier coefficients of $w_0$
are $\ll_R L^{-1}(1+|h|/L)^{-R}$ for all fixed $R$. Their absolute
sum is bounded and the tail $|h|>P$ is negligible. For $1\le|h|\le P$
put $T=|h|J/L^2$, so $P^{0.9}\le T\le P^4$ for large $P$.
We use the following consequence of
[Heath-Brown, Theorem 1](https://ora.ox.ac.uk/objects/uuid%3A18acb1dd-6b8b-43a7-8205-2b97a6da55fb/files/md99f066b322997f619c4e9e272ebd878#page=3).
On a segment of length $O(Y)$, $Y\ge P^\eta$, if
$|f^{(k)}|\asymp U/Y^k$ with $P^\eta\le U\le P^5$, a fixed
$k\ge3$ sufficiently large in terms of $\eta$ gives a bound
$O(YP^{-\sigma})$ for some $\sigma>0$. This holds on subintervals:
use the theorem on the actual length for lengths $\ge YP^{-\eta/(2k)}$
and the trivial bound below. The normalized derivative parameter
is then still $\gg P^{\eta/2}$ and the derivative itself is
$\ll P^{5-k\eta}$. A smooth weight of bounded variation is harmless.
Applying this to $hJ/\log(a+vj)$ with $Y=P/v$ proves (4), since
the $k$th derivative has magnitude $\asymp_k T/Y^k$.

For (3), the class indicator is a fixed linear combination of
permutation characters on cosets of cyclic subgroups. Indeed, take
one representative of each conjugacy class of cyclic subgroups.
At a generator of $H$ the character for $G/H'$ vanishes unless
$H$ is conjugate into $H'$, and the diagonal is positive.
Ordering by size makes the matrix triangular.
At unramified $p$ these characters count degree-one prime ideals in
the corresponding fixed fields $E$. It suffices to save a fixed
power of $P$, uniformly for $\xi\in\mathbb R$, in
$$
 \sum_{P<N\mathfrak a\le2P}\Lambda_E(\mathfrak a)
  \mathrm e\left(\frac{hJ}{\log N\mathfrak a}+\xi N\mathfrak a\right).       \tag{5}
$$
Higher prime powers and residue degrees cost $O_E(P^{1/2}\log^2 P)$.
Use additive orthogonality for each progression and then choose
$\nu$ below both the power saving and the zero-mode level.

On ideals use convolution and $V=P^{1/8}$ to write
$$
 \Lambda_E=\mu_{\le V}*\log N+(\Lambda_E)_{\le V}
  -\mu_{\le V}*1*(\Lambda_E)_{\le V}
  +\mu_{>V}*(1*(\Lambda_E)_{>V}).
$$
This is the identity $\log N=1*\Lambda_E$ with both cutoffs on norm.
The short term vanishes. Counts of ideals of norm $j$ are at most
$\tau_{[E:\mathbb Q]}(j)$ by the Euler factors. The fixed convolutions
therefore give coefficients $O_\epsilon(j^\epsilon)$ after grouping
by norm, with logarithms absorbed.

**Type I.** In the first and third terms fix the short product of
norm $a\le P^{1/4}$. The remaining ideal has norm in $(Y,2Y]$,
$Y=P/a$, with weight 1 or log norm. Write $d=[E:\mathbb Q]$.
For each ideal class choose an integral ideal $\mathfrak b$ in the
inverse class. The ideals are parametrized by
$(z)\mathfrak b^{-1}$ for $0\ne z\in\mathfrak b$, modulo units.
A smooth choice of representatives can be made by weighting the
logarithms of the absolute embeddings, projected off the scalar
direction, by a compactly supported smooth partition of unity under
the unit lattice. Explicitly, divide a nonnegative bump positive on
a fundamental cell by the sum of its lattice translates, and divide
also by the number of roots of unity. Dirichlet's unit theorem
then gives total weight 1 for each orbit.

Scale $z=Y^{1/d}u$ in a fixed integral basis of $\mathfrak b$.
The weight is supported on a fixed compact set away from the
vanishing of $G(u)=|N(u)|/N\mathfrak b$, with $1\le G(u)\le2$.
On each component of constant sign this is a polynomial of degree $d$.
The phase is
$$
     hJ/(L+\log G(u))+\xi P G(u).
$$
Take $k>d$ large enough for the derivative bound at scale $Y^{1/d}$.
At every point the $k$th directional derivative of $\log G$ in
the direction of the point itself is $d(-1)^{k-1}(k-1)!$,
by homogeneity. By continuity and compactness use finitely many
small balls and fixed primitive integer directions on which these
derivatives are bounded away from zero. Insert a smooth partition
on the balls. The polynomial part disappears, while the reciprocal
logarithm has leading derivative $-hJ L^{-2}\partial^k\log G$
with remainder $O_k(T/L)$. Thus on each lattice line in its assigned
direction the $k$th derivative in the integer parameter has magnitude
$\asymp T/Y^{k/d}$. The sharp shell cuts each line into $O_d(1)$
intervals, by polynomial degree. The smooth weights on them have
variation $O_E(\log P)$ including the possible log norm.
Summation over $O_E(Y^{1-1/d})$ lines gives $O_E(YP^{-\sigma})$
after decreasing $\sigma$. Sum over short products using
$\sum_{a\le P^{1/4}}a^{\epsilon-1}\ll_\epsilon P^\epsilon$.

**Type II.** In the last term group norms into dyadic ranges $m\asymp M$,
$l\asymp U$, $M\ge U\gg P^{1/8}$, $MU\asymp P$. Apply Cauchy–Schwarz
in $m$ and expand in $l,l'$. With losses $P^{O(\epsilon)}$ the diagonal
costs $O(M^2U)$ in the squared bound. Off the diagonal, the linear
twist disappears on differentiation of order $k\ge3$. The $k$th
derivative in $m$ of $hJ/\log(ml)$ is
$(-1)^k hJ m^{-k} Q_k(\log(ml))$ where $Q_1(v)=v^{-2}$,
$Q_{k+1}=kQ_k-Q_k'$, so $-Q_k'(v)\asymp_k v^{-3}$.
The derivative parameter of the difference is therefore
$\asymp T|l-l'|/(UL)$, between $P^{0.3}$ and $P^5$.
The interval for $m$ is the intersection of the two product ranges
and the dyadic interval. The squared off-diagonal bound is
$O(M^2 U^2 P^{-\sigma+O(\epsilon)})$.
Choosing $\epsilon$ sufficiently small proves (5), and hence (3).
All field degrees in this proof are fixed.

### Sifting the period and charging omissions

For clarity we give the sieve details for $p=1+h_0 w$, where
$h_0\in\{2,8\}$ was fixed with the class, $w<P$ is odd, and no
odd ramified prime divides $w$. We use a constant-factor elementary
sieve as in #944. Here is the needed version. For local densities
$1/(\ell-1)$ at odd primes, or at most $2/\ell$ at odd primes, sieve
to $z$ with squarefree remainders through $z^{C_0}$ for an absolute
$C_0$. Group the primes into
$(z^{2^{-i-1}},z^{2^{-i}}]$, stopping at 2. In group $i$ take the
two inclusion-exclusion truncations $U_i,L_i$ of even order
$2(i+c)$ and odd order $2(i+c)-1$. Upper and lower bounds for the
indicator are
$$
 \prod_i U_i,\qquad
 \prod_i U_i-\sum_i(U_i-L_i)\prod_{j\ne i}U_j.
$$
Indeed the upper factors are nonnegative, and telescoping bounds
the excess. Under the independent densities the products of local
survival probabilities in the individual groups are bounded below
absolutely by Mertens. The difference in group $i$ has mass
$\le M^{2(i+c)}/(2(i+c))!$ for an absolute $M$ by the same estimate.
Fix $c$ so the sum of the relative errors is below $1/4$.
The bounds give constant multiples of the independent product,
with remainder coefficients $O(1+\log\log z)$ and
$C_0=\sum_i 2(i+c)2^{-i}$. For several forbidden classes, include
each resulting residue class in the remainder.

Take $z=P^\theta$. Apply (3) to sift out $\ell\mid w$ at odd
unramified primes $\ell\le z$, with $C_0\theta<\nu/2$.
The local density is $1/(\ell-1)$. By Mertens and division by
$\log p\asymp L$ we obtain total weight at least
$c_K\beta_0 P/(\theta L^2)$, with $c_K>0$ independent of $\theta$.
The nonsquarefree $w$ cost $O(P^{1-\theta})$ by summing over
square divisors above $z^2$.

If a prime factor of $w$ exceeds $P^{1-\theta}$ then $w$ itself
is prime. Upper-sieve the two linear forms $w,1+h_0w$ at odd primes
through $P^\xi$ with $C_0\xi<1/4$, using (4) on the corresponding
classes of $p$ modulo $h_0 v$. This costs $O(\beta_0 P/L^2)$
independently of $\theta$, taking $\theta<1/10$. Indeed there are
two distinct forbidden classes at each odd prime. The sum of the
errors in (4) is $\ll P^{1-\nu_{1/2}}(1+\log L)L^2$, since
$\sum_{v\le P}\mu^2(v)2^{\omega(v)}/v\ll L^2$.
Choose $\theta$ small enough to keep at least half the lower bound.
Use the same $\theta$ for all the finitely many requested patterns.

Finally fix a missing prime $P^\theta<q\le P^{1-\theta}$.
For $w=qv$ upper-sieve $v,1+h_0qv$ through $P^\xi$ with
$C_0\xi<\theta/4$, now using (4) with $\rho=\theta/2$ on moduli
$h_0 q l$ for sieve divisors $l$. The two classes are distinct
since $q>P^\xi$. In these remaining rows $v>1$ and all its prime
factors exceed $P^\theta$. The same calculation gives
$O_\theta(\beta_0 P/(q L^2))$ including the sum of errors.
Thus deleting rows involving any missing prime costs at most a
constant times $\beta_0 P/L^2$ times the stated sum of $E$'s.
Fix $\kappa$ sufficiently small. The surviving weight is
$\gg P/L^3$ and $W\le1$. Squarefreeness transfers all the remaining
prime congruences to $w$. This proves the three assertions.

### Nonvacuity

For example take $\lambda=1/3$ and $X=\sqrt{(8/5)2^k}$ so the
root interval is in the strict third quarter. The modulus formed
by the middle primes has log $O(P)=o(\sqrt{\log X})$.
For any fixed positive profile, CRT places $m$ in the prescribed
classes, including independently chosen signs in claim 2.
One can require prime roots too. Use [Landau–Page, Ford–Maynard–Tao,
Lemma 2.1 and Corollary 1](https://www.ford126.web.illinois.edu/wwwpapers/primegaps_chains.pdf#page=5)
at $\exp(\sqrt{\log X})$, omitting the indicated prime if present.
This costs at most $P^{-\theta}$ per profile. The zero-free region
and the [smoothed progression formula (11.7)](https://www.homepages.ucl.ac.uk/~ucahpet/IANTnotes2018.pdf#page=83)
give the prime number theorem in each remaining reduced class on
this fixed relative interval. Indeed, even after multiplying the
error $X\exp(-c\sqrt{\log X})$ by the modulus the result is $o(X)$.
Use a fixed smooth minorant of positive integral.
For claim 3 take each $r_i$ in a sufficiently short fixed relative
interval around $X^{1/\sum f_i}$ on the upper side, so that the
product still lies in $[X,1.01X]$. One may use the same exclusion
with a smaller constant in the zero-free region, since the number
and exponents of the factors are fixed. Each class has enough primes
to choose distinct factors. This construction shows the criteria
meet actual roots. It does not allow a change of the prescribed
root in the conclusions.

## 5. Kernel-checked families and finite checks

For $m=(cp^{2k+1}+x)/b$, the conditions
$p^2\equiv1\bmod 2b$, $cp+x\equiv b\bmod 2b$ give an odd integer.
If $2b^2\le c^2$ and $(cp+x)^2<3(bp)^2$ with $x\ge0$, the second
band works at every $k\ge0$ by monotonicity of $c+x/p^{2k+1}$.
Use (1) with $A=(c+x)^2$, $B=b^2$ and $p\equiv1\bmod w$.
The theorem `progression` proves both the nonsquare discriminant
and symmetric Galois group at $(mp^j)^2$ for every $k,j\ge0$.
Its two unconditional instances use these parameters.

| theorem | $p$ | $b$ | $c$ | $x$ | $w$ | $s$ | $z$ | $2^{m^2}\bmod p$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `thirds` | 83 | 3 | 5 | 2 | 41 | −1 | 77 | 55 |
| `eighths` | 47 | 8 | 13 | 5 | 23 | 1 | 42 | 25 |

At 83 the erroneous unsigned test gives a square. At 47 the
unreduced denominator 64 shares a factor with $p-1$.
The first strict third-quarter roots above the existing cutoff at
$j=0$ occur at $k=3$ and $k=5$ respectively. Both sequences also
return infinitely often to that quarter, since the logarithms base 2
of their degrees are rotations with irrational step $4\log_2 p$
up to a constant and an error tending to zero.

[The independent checks](../../Yamamura/Research/check_rational_square_periods.py)
use Python 3.12.16. The two families are checked for $0\le k<64$,
$0\le j<4$. For $1\le a\le12$, $2\le b\le9$, $\gcd(a,b)=1$,
the script tests $7\le p\le5000$, $p\equiv7\bmod8$ for even $b$
and $3\bmod8$ for odd $b$, $\gcd(b,(p-1)/2)=1$.
It constructs an actual odd root at exponent 4 for each test.
The three sign counts $(-,0,+)$ are $(3739,29,3745)$.
There are also 11 zero-seed primes through 5000.

For a simultaneous check take $(a,b)$ in order
$(1,2),(1,3),(1,4),(2,3),(1,5),(1,6)$.
For each pair use the least $m\ge319\cdot2^{40000}$ congruent
to 3 modulo 6 and satisfying $bm\equiv(-1)^i a\bmod q_i$
for the 1,113 primes from 11 to 9,000 in increasing order from $i=0$.
These six distinct strict third-quarter roots give all 64 patterns
using primes through 3,183,863. The six single-negative rows $(p,e)$
are $(167423,4611)$, $(3095327,3711)$, $(1375223,3924)$,
$(25367,5469)$, $(2197919,3798)$ and $(1123247,3981)$.
The code uses a floating-point hint only to find candidates.
It checks primality by sieve, verifies both band endpoints by exact
powers, and compares the predicted signs with direct modular powering
at the original degrees and Jacobi reciprocity. This verifies existence
of these rows, with no assertion of search exhaustiveness.
The 64-row check and the analytic results are outside the Lean proof.

```sh
lake exe cache get
lake build Yamamura.Research.RationalSquarePeriod
python3 Yamamura/Research/check_rational_square_periods.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/rational-square-audit.json
```

The first remaining pointwise problem is a root with no negative
second-band sign and no usable rational approximation of the indicated
kind. Neither the sign construction nor its finite examples imply
that the residual set is empty.
