# Simultaneous second-band signs and full rank at fixed odd moduli

Mathematical proof candidate for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The finite single-root implication is in
[OneResidue.lean](../../Yamamura/Research/OneResidue.lean).
The simultaneous field construction, prime supply and rank theorem
below are paper arguments. The proof uses no GRH.

## 1. Statements

Write $n=m^2$, $D_n=\operatorname{disc}(1+\sum_{j=1}^n X^j/j)$ and
$[D_n]$ for its rational squareclass. Call $p\ge5$ a second-band prime
for $m$ if $2p^e\le m^2<3p^e$ for some integer $e\ge1$.
Its sign is the Legendre symbol of $3(1+2^n)$.

Fix $0<\epsilon\le1$. For $X$ large choose **any**
$(\log X)^\epsilon\le P\le\log X$ and write $L=\log P$. For a finite
set $\mathcal M$ of odd roots in $[X,1.01X]$, put
$$
 E(\mathcal M)=\sum_{\substack{P^\theta<q\le P^{1-\theta}\\
      q\ {\rm prime},\ \exists m\in\mathcal M:\ q\nmid m^2-1}}\frac1q .
$$
Thus each missing prime is charged only once, even for many roots.

**Simultaneous theorem.** Fix a modulus $B$ of one of the following forms.

* An odd prime power.
* An odd squarefree integer $B>1$ with $\gcd(B,\varphi(B))=1$.
  For instance one may take the product of any nonempty set of odd
  primes in $(Y,2Y]$ for $Y\ge3$.
* $2^a$ with $a\ge4$.

There are $\theta\in(0,1/10)$ and $\kappa>0$ depending only on $B,\epsilon$.
If $E(\mathcal M)<\kappa$, prescribe signs $\sigma_j$ at
$j\in\mathbb Z/B$ with $\sigma_0=1$ and, for even $B$,
$\sigma_{B/2}=-1$. Then $\gg_{B,\epsilon}P/L^3$ primes $p\in(P,2P]$
are simultaneously in the second band for the whole interval and satisfy
$$
 \left(\frac{3(1+2^{m^2})}{p}\right)
       =\sigma_{(m^2-1)\bmod B}\qquad(m\in\mathcal M).             \tag{1}
$$
The construction prescribes the table even on residues absent from
the list. No restriction on the number of roots is required in this
formulation. The choice of primes can depend on the list.

**Consequences.**

1. At **one prescribed root**, take every allowable nonzero entry
   negative. If $m^2\not\equiv1\bmod B$ then all these primes detect
   $m$ in the sense of [OddSquare.Detects](../../Yamamura/Research/OddSquareCriterion.lean).
   Each gives the symmetric group for every degree $(mp^j)^2$, $j\ge0$.
   More generally, for any fixed positive integer $M$, there are
   $\theta,\kappa$ such that a residual $m$ with $E(\{m\})<\kappa$
   must have $m^2\equiv1\bmod M$. Apply the theorem to each prime
   power exactly dividing $M$, using $8\mid m^2-1$ and taking the
   smallest $\theta$ and $\kappa$. The smaller $\theta$ enlarges
   the range in the hypothesis.
2. Any square relation among the $D_{m^2}$ uses **an even number of**
   terms from each nonidentity degree residue modulo $B$.
   In particular one representative from every distinct occupied
   nonidentity degree residue gives independent discriminant classes.
   This also holds if the missing-prime sum for each representative
   separately is less than $\kappa/B$, by taking the union for the
   chosen representatives. For squarefree $B$ as above the number
   of available nonidentity square residues is
   $\prod_{\ell\mid B,\ \ell\ {\rm prime}}\big((\ell+1)/2\big)-1$. This is a joint conclusion about tuples
   of residues, stronger than separating their individual coordinates.

**All odd moduli.** Section 5 proves consequence 2 for **every**
fixed odd $B>1$, including repeated primes at different factors.
It gives full binary rank $B-1$ on the abstract nonzero labels by
using all divisors of $B$ together. It also applies to the full
integer conductor products at nonsquare odd degrees.

To justify the rank inference, use the
[full integral resultant](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
$W_n=\prod_{d\mid n,\ d>1}\operatorname{Res}(\Phi_d,A_n)$ with
$A_n=\operatorname{lcm}(1,\ldots,n)F_n$. At odd squares $[D_n]=[W_n]$.
At a second-band prime the
[coefficient reduction](../../Yamamura/Research/SecondBandCoefficients.lean)
gives $W_n\equiv c^{n-1}(2^n+1)/3\bmod p$ with $c\ne0$. Indeed only
the terms of degrees $p^e,2p^e$ survive and the geometric resultant
gives the formula also for $p\mid m$. The nonzero signs in (1) thus
evaluate the unit representatives $W_n$. An integer product of these
units that is a rational square has sign $+1$. For odd $B$, negate a
single nonzero entry. For even $B$, first negate only $B/2$, then
negate that entry and any one other nonzero entry. This proves the
parity assertion.

The $t=1$ seed itself in
[#944, §6](https://github.com/porarrirr/yamamura-conjecture/blob/df946139b8c5a6eb5abf576ea8f33591c325f211/research/strategies/short-window-binary-rank.md)
always gives 9. We retain a whole factor $B$ of the period,
extending the single-phase calculation of
[#914](https://github.com/porarrirr/yamamura-conjecture/blob/60034db372539d99eee058402908d60cd02866c3/research/strategies/band-two-cofactor.md).
The new step is to make **all** required phases work at the same
prime, then keep that prime in the moving band through a sieve.
Both the root and its degree stay fixed.
The concurrent [#946](https://github.com/porarrirr/yamamura-conjecture/pull/946)
also treats the first nonzero digit, allowing its position to grow.
Our modulus stays fixed. The joint assertion on whole tables and
the rank over all divisors in §5 are the focus here.

## 2. A simultaneous Kummer construction

Set $h=B$ for odd $B$, $h=2B$ for even $B$. Let $K=\mathbb Q(\zeta_h)$,
$\zeta=\zeta_B=\zeta_h^{h/B}$, and
$$
 \alpha_j=3(1+2\zeta^j)\qquad(0<j<B).
$$
We construct a fixed finite Galois extension of $\mathbb Q$ and a
conjugacy class such that, away from ramification, each prime with
this class has
$$
 p=1+h d,\qquad d\equiv1\bmod B,\qquad
 z=2^d\ \text{of order }B,\qquad
 \left(\frac{3(1+2z^j)}p\right)=\sigma_j \quad(0<j<B).                   \tag{2}
$$
The last notation denotes a Legendre symbol. Also $d=g v$, where
$g\in\{1,2,4\}$ is fixed and $v$ is coprime to every ramified prime.
This coprimality matters when the sieve is applied.

### 2.1. Private odd valuations

For each $s>1$ dividing $B$ other than 2 or 3 we need a prime
$\rho_s\nmid 6B$ at which
$$
 U_s=\prod_{\operatorname{ord}(\zeta^j)=s}(1+2\zeta^j)
     =\Phi_s(-2)
$$
has odd valuation. Here $\varphi(s)$ is even. Such a prime has
$\operatorname{ord}_{\rho_s}(-2)=s$ and is private to this order
among the divisors of $B$.

* If $s=\ell^i$ with $\ell$ odd and $B$ a power of $\ell$, then
  $U_s=(2^{\ell^i}+1)/(2^{\ell^{i-1}}+1)$ is nonsquare. Otherwise the
  product of numerator and denominator is a square, contradicting
  [Ribenboim's even-base theorem as stated by Le](https://doi.org/10.4064/aa-82-1-17-26).
  Equivalently use the two odd indices in
  [#941, Pell argument](https://github.com/porarrirr/yamamura-conjecture/blob/5a2ed0b54993b43a80adf2c4fba7203ea65464e8/research/strategies/seed-fundamental-unit.md).
  For $\ell\ne3$, neither $\ell$ nor 3 divides the quotient, by
  Fermat and lifting the exponent at 3. For $\ell=3$, $i\ge2$,
  the valuation at 3 is one and $U_s\equiv1\bmod8$, so it cannot
  be three times a square. This recovers the prime-power input
  of [#419](https://github.com/porarrirr/yamamura-conjecture/pull/419).
* For squarefree odd $B$ as in §1,
  $U_s=\prod_{t\mid s}(2^t+1)^{\mu(s/t)}\equiv3\bmod8$,
  using the lower-index observation of
  [#162](https://github.com/porarrirr/yamamura-conjecture/blob/073ed97cbbe8f4717f8dc3075ac958ac93264a53/research/strategies/squarefree-private-seed-completion.md).
  A prime $r\mid B$ dividing $U_s$ would have
  $\operatorname{ord}_r(-2)\mid\gcd(r-1,B)=1$, hence $r=3$.
  The valuation at 3 is $\sum_{t\mid s}\mu(s/t)(1+v_3(t))=0$
  for squarefree $s>1$ other than 3.
* If $s=2^i$, $i\ge2$, then $U_s=2^{2^{i-1}}+1$ lies strictly
  between consecutive squares and is prime to 6.

At any prime of $K$ over $\rho_s$, reduction is injective on
$\mu_B$. Exactly one $1+2\zeta^j$ of this order vanishes there.
Its valuation is odd because the rational prime is unramified.
Conjugating gives such a prime for each individual $j$, at which
all the other $\alpha$'s are units. This separates their squareclasses
over $K$. For $s=3$, the two remaining elements are $\pm3\sqrt{-3}$.
Each has odd valuation at 3, since the ramification index above
$\mathbb Q(\sqrt{-3})$ is odd. Their product 27 is nonsquare in $K$
as $i\notin K$ for odd $B$. For $s=2$ the remaining element is $-3$,
of odd valuation at 3 in the 2-power field. Thus the $B-1$
squareclasses are independent in every case.

### 2.2. Compatibility with rational progressions

Let $T=K(\sqrt{\alpha_j}:0<j<B)$ and $R=K(2^{1/h})$.
Both fields are Galois over $\mathbb Q$. Over $K$, $T$ has group
$\{\pm1\}^{B-1}$. For odd $B$ the extension $R/K$ is cyclic of degree
$B$ by Eisenstein at 2. For even $B$ one has $\sqrt2\in K$ and
$R=K((\sqrt2)^{1/B})$. The element $\sqrt2$ is nonsquare in $K$
since $\mathbb Q(\sqrt[4]2)$ is not Galois and every subfield of $K$
is abelian over $\mathbb Q$. Kummer theory gives degree $B$ in this
case too. Indeed a smaller degree would make $(2^{1/h})^{B/2}$
belong to $K$. The fields $R,T$ are disjoint over $K$. For odd $B$
this follows by degrees. For even $B$ the unique quadratic subextension
of $R/K$ is generated by $\sqrt[4]2$, and the odd valuations in §2.1
prevent any nonempty product of the $\alpha_j$ from representing
$\sqrt2$ modulo squares in $K$.

Write $A_s=\prod_{\operatorname{ord}(\zeta^j)=s}\alpha_j$.
These are rational, with $A_2=-3$, $A_3=27$ when present and
$A_s=3^{\varphi(s)}U_s$ otherwise. The maximal subextension of $RT$
abelian over $\mathbb Q$ is exactly
$$
                 K(\sqrt{A_s}:s\mid B,\ s>1).                    \tag{3}
$$
Here is a check of possible entanglement. In any abelian quotient
of $\operatorname{Gal}(RT/\mathbb Q)$ the independent coordinate
flips of $T/K$ on a given orbit have the same image, by conjugation.
The subgroup of even flips per orbit therefore acts trivially.
Complex conjugation inverts the cyclic factor of $R/K$, so its
squares also act trivially. This leaves at most the displayed field
and, when $B$ is even, the single extra quadratic adjunction of
$\sqrt[4]2$. The displayed field is abelian, and adjoining the
fourth root would include a non-Galois subfield. This proves (3).

Take an automorphism over $K$ sending $2^{1/h}$ to
$\zeta\,2^{1/h}$ and acting with the prescribed signs on the square
roots in $T$. We specify a rational cyclotomic automorphism that
agrees on (3). The intended residue of $p$ determines this
automorphism.

* Impose $p\equiv1+h\bmod hB$. For odd $B$ impose $p\equiv5\bmod8$
  unless $3\mid B$ and the product of the two order-three signs is
  negative, in which case impose $p\equiv3\bmod8$. Since $p\equiv1$
  modulo 3 when $3\mid B$, this gives precisely the required value
  of $(27/p)$ by reciprocity. Accordingly $g=4$ or $2$ for odd $B$.
  For even $B$, $d$ is odd and $g=1$.
* If $3\nmid B$ take $p\equiv2\bmod3$. This supplies $(-3/p)=-1$
  in the even case and keeps 3 out of $v$.
* At every remaining prime $\rho$ dividing some $U_s$ and prime to
  $6B$, take a nonzero residue different from 1. First make arbitrary
  such choices away from the distinguished $\rho_s$. At each
  $\rho_s\ge5$ either quadratic sign is possible with these restrictions.
  Set it so that $(A_s/p)$ equals the product of all signs of order
  $s$, by quadratic reciprocity. The other order products do not
  change, since $\operatorname{ord}_{\rho_s}(-2)=s$.

Take the cyclotomic field of modulus the lcm of the above moduli,
$8$ and $12$. It contains (3), by the conductors of rational
quadratic fields. Thus the two automorphisms extend to their
compositum $F$ over $\mathbb Q$. Only primes dividing
$6B\prod_{s>3,\ s\mid B} U_s$ can ramify. All of these are excluded
from $v$ by construction. In particular exact powers in $h$ or $g$
are accounted for before sieving.

Fix the conjugacy class $C$ of this lift. For every unramified prime
in $C$ choose a prime above it giving this specific Frobenius.
Then $\zeta$ reduces to $(2^{1/h})^{p-1}=2^d$ and the actions
on $\sqrt{\alpha_j}$ give (2) by Euler's criterion. The use of the
actual $2^d$ fixes the labeling, even though another prime over $p$
may permute the roots of unity. The resulting congruences are
rational statements independent of that choice.

Finally, if $d\mid n-1$ then
$$
  2^n=2z^{(n-1)/d}=2z^{(n-1)\bmod B}\quad\text{in }\mathbb F_p,    \tag{4}
$$
because $d\equiv1\bmod B$. This is
[OneResidue.value](../../Yamamura/Research/OneResidue.lean).
We next show why the class $C$ may be used in a common second
band while controlling the prime factors of $v$.

## 3. Chebotarev in moving bands

We give the distribution argument since an ordinary fixed-field
Chebotarev theorem alone does not place the primes in the band.
In this section $F/\mathbb Q$ is any **fixed** finite Galois
extension with group $G$ and conjugacy class $C$. Put
$K_0=\log(X^2/(5/2))$. Let $w(u)$ be the periodization of
$\psi(Lu)$ for a fixed nonnegative smooth bump supported in
$(-1/100,1/100)$, bounded by 1 and with positive integral.
Set $W(y)=w(K_0/\log y)$ and $\beta=\int_0^1w(u)\,du\asymp L^{-1}$.
A point $P<y\le2P$ of positive weight satisfies
$|K_0-e\log y|<0.02$ for a positive integer $e$, hence
$2y^e<m^2<3y^e$ on the entire root interval.

We claim that for some $\nu>0$ depending on $F,\epsilon$ and
any fixed $A>0$,
$$
 \sum_{\substack{t\le P^\nu\\(t,\Delta_F)=1}}\max_{(a,t)=1}
 \left|\sum_{\substack{P<p\le2P,\ p\equiv a\bmod t\\
                        \mathrm{Frob}_p=C}}
 W(p)\log p-\frac{|C|}{|G|}\frac{\beta P}{\varphi(t)}\right|
 \ll_{A,F,\epsilon} P/L^A .                                      \tag{5}
$$
Here $\Delta_F$ is the field discriminant. We will also need the
elementary estimate, for each fixed $\xi>0$ and all classes $a$,
$$
 \sum_{\substack{P<y\le2P\\y\equiv a\bmod t}} W(y)
   =\beta P/t+O_\xi(P^{1-\nu_\xi}/t),\qquad t\le P^{1-\xi},       \tag{6}
$$
where $y$ is integral and the saving can depend on $\epsilon$.
Both assertions hold for a fixed larger smooth bump as well.

### Fourier decomposition

The constant term of (5) follows from the Murty–Murty
Bombieri–Vinogradov theorem for Chebotarev classes
([statement in Ji, Kazdan and McDonald, Theorem 4.1](https://arxiv.org/pdf/1907.12529#page=9)).
Coprimality guarantees $F\cap\mathbb Q(\zeta_t)=\mathbb Q$ since
the intersection is unramified at all finite primes. Use partial
summation and the ordinary prime number theorem with logarithmic
savings, reducing $\nu$ if needed. The constant term of (6) is
immediate by counting.

The Fourier coefficients are $L^{-1}\widehat\psi(j/L)$, of bounded
absolute sum with tail $O_A(P^{-A})$ beyond $|j|>P$.
For $1\le |j|\le P$ put
$$
 f(y)=j K_0/\log y,\qquad T_0=|j| K_0/L^2,\qquad
 P^{0.9}\le T_0\le P^{1/\epsilon+2}.
$$
For each fixed $k\ge1$,
$f^{(k)}(y)=(-1)^k j K_0 y^{-k} Q_k(\log y)$,
where $Q_1(u)=u^{-2}$ and $Q_{k+1}=kQ_k-Q_k'$.
Thus $Q_k(u)\asymp_k u^{-2}$ and $-Q_k'(u)\asymp_k u^{-3}$
as $u$ grows.

We repeatedly use the following consequence of the
[van der Corput derivative test, Arias de Reyna](https://arxiv.org/abs/2407.02094).
On an interval of length $O(N)$, if $|g^{(k)}|\asymp U/N^k$
with $N^\delta\le U\le N^{k-\delta}$ for a fixed $\delta>0$
and fixed $k\ge3$, the exponential sum on any subinterval is
$O(N^{1-c})$ with $c>0$. Indeed use the trivial estimate below length
$N^{1-\delta/(2k)}$ and the cited bound above it, decreasing
$\delta$ below 1 if needed. Partial summation permits a smooth
weight of bounded variation and bounded supremum. Substituting
$y=a+tu$, $N=P/t$ and taking $k$ sufficiently large gives (6).

For (5) it suffices to save a fixed power of $P$ on each nonzero
mode with an arbitrary extra linear phase $\lambda p$, uniformly
in real $\lambda$. Congruences follow by additive orthogonality
and we take $\nu$ smaller than the saving.

### Reduction to ideals and Type II

For clarity, choose $\tau\in C$, $H=\langle\tau\rangle$ and
$k_0=F^H$. On $G$ one has
$$
 \mathbf1_C=\frac{|H|}{|Z_G(\tau)|}
              \operatorname{Ind}_H^G\mathbf1_{\{\tau\}} .
$$
This follows by counting the conjugators of $\tau$. Expand the
singleton on $H$ by characters and apply Artin reciprocity for
$F/k_0$. The induced trace is a sum on degree-one primes of $k_0$
above $p$, since only fixed cosets contribute. Thus it suffices to
bound a fixed finite collection of sums
$$
 \sum_{P<N\mathfrak a\le2P}\Lambda_{k_0}(\mathfrak a)
 \chi(\mathfrak a)\mathbf e(f(N\mathfrak a)+\lambda N\mathfrak a),
 \qquad \mathbf e(t)=\exp(2\pi i t),                              \tag{7}
$$
where $\chi$ is a fixed finite order ray class character, extended
by zero. Adding higher-degree primes, prime powers and ramified
terms costs $O_F(\sqrt P L^2)$. Compare the ideal reduction in
[Ji–Kazdan–McDonald, §5](https://arxiv.org/pdf/1907.12529#page=10).
The nonlinear phase here requires its own estimates.

Use Vaughan's identity in the ideal monoid, with cutoffs on norms
at $P^{1/8}$ and $\log$ denoting the log norm,
$$
 \Lambda=\mu_{\le}*\log+\Lambda_{\le}
          -\mu_{\le}*\mathbf1*\Lambda_{\le}
          +\mu_{>}*(\mathbf1*\Lambda_{>}).
$$
It follows by splitting $\mu*\log$ and using
$\log=\mathbf1*\Lambda$. The isolated short term vanishes. In the
last term collect coefficients by norm. Their magnitudes are
$P^{o(1)}$ by the divisor bound, since the number of ideals of norm
$n$ is at most the $[k_0:\mathbb Q]$-fold divisor function and
$\mathbf1*\Lambda_{>}\le\log$.

On dyadic blocks $u\asymp U$, $v\asymp V$, $U\ge V\gg P^{1/8}$,
$UV\asymp P$, apply Cauchy–Schwarz in $u$ and expand over $v,v'$.
The diagonal in the squared bound contributes
$\ll P^{o(1)}U^2 V$. Off diagonal, the $k$-th derivative in $u$
of $f(uv)-f(uv')+\lambda u(v-v')$ has magnitude
$$
 \asymp_k U^{-k}\,T_0 |v-v'|/(VL)
$$
on the common interval, using $-Q_k'$ above. The parameter after
removing $U^{-k}$ is at least $P^{0.3}$ and at most $P^{1/\epsilon+2}$
for large $P$. With $U\gg\sqrt P$, choose $k$ large enough and use
the derivative test. The off-diagonal contribution is
$\ll P^{o(1)}U^{2-c}V^2$ for some fixed $c>0$. This proves a power
saving after summing the blocks.

### Type I on a fixed number field

In the two other terms fix the short product of norm $a\le P^{1/4}$.
With $D=[k_0:\mathbb Q]$, put $N=(P/a)^{1/D}$. The long ideal
variable has norm in $(N^D,2N^D]$ and a possible log weight.
We detail the geometry to avoid assuming cancellation of arbitrary
norm coefficients in a Type I sum.

Use one fixed integral ideal $\mathfrak b$ prime to the conductor
in each inverse ideal class. Write the long ideal as
$(x)/\mathfrak b$ with $x\in\mathfrak b\setminus\{0\}$, unique up
to units. Count generators with smooth weights summing to 1 per
unit orbit. Explicitly, project the logs of the archimedean absolute
values to the degree-weighted sum-zero hyperplane by subtracting
$\log|N_{k_0/\mathbb Q}x|/D$ from each coordinate. The log vectors
of units form a full lattice there by Dirichlet's unit theorem.
Take a smooth compactly supported bump positive on a fundamental
parallelepiped, divide by the sum of its lattice translates and by
the size of the group of roots of unity. The resulting weight has
the claimed sum and restricts every archimedean magnitude to
$\asymp N$, with constants depending on the fixed representatives.

In any fixed lattice basis of $\mathfrak b$, split by real signs
and the finitely many residue classes modulo a fixed multiple of the
ray modulus. This makes the Hecke factor constant, including zero.
Indeed generators with the same invertible residues and signs have
quotient ray-equivalent to 1. On the scaled coordinates $y=x/N$
the norm of the long ideal is $N^D H(y)$, where $H$ is a positive
homogeneous polynomial of degree $D$ on the given sign region
(the signed field norm divided by $N\mathfrak b$). The scaled
support with $1\le H(y)\le2$ is compact inside the sign region.

Choose a fixed integer $k>D$ large enough in terms of $D,\epsilon$.
At each point $y$ of this compact set the $k$-th derivative of
$\log H$ in the direction $y$ is $D(-1)^{k-1}(k-1)!$, by homogeneity.
Consequently finitely many open boxes cover the support, on each
of which the derivative in one fixed primitive integer direction
is bounded away from zero in absolute value. This uses the density
of rational directions and continuity. Take a smooth partition of
unity subordinate to these boxes. On each box
$$
 (L+\log H(y))^{-1}=L^{-1}-L^{-2}\log H(y)+O_{C^k}(L^{-3}).
$$
Sum along lattice lines in its chosen direction, with the fixed
modular step. There are $O(N^{D-1})$ lines or residue translates
and each has length $O(N)$ in its integral parameter. The norm
cut restricts a line to $O_D(1)$ intervals by polynomial degree.
The extra phase $\lambda P H(y)$ vanishes upon $k$ differentiations.
The remaining derivative has size $\asymp T_0/N^k$. As
$N\ge P^{3/(4D)}$, the derivative test applies with fixed positive
margin by taking $k$ sufficiently large. The partition and unit
weights have bounded variation along each line, and a log weight
costs $O(L)$. Hence the long sum is $O_F(N^{D-c} L)$ for some
$c>0$ depending also on $\epsilon$. Summing over short norms with
coefficients $P^{o(1)}$ preserves a power saving. This proves
(7) with a power saving and completes (5).

## 4. Keeping the cofactor supported on the prescribed primes

Apply (5) to the field and class in §2. Write
$H_0=hg$, $v=(p-1)/H_0$ and $z_0=P^\theta$. All primes dividing
$H_0$ ramify in $F$ (our cyclotomic component contains $\zeta_8$
and the odd prime roots in question). For each **unramified**
prime $r\le z_0$ remove $p\equiv1\bmod r$. The excluded density
among the reduced classes is $1/(r-1)$. Section 2 has already
removed the ramified divisors of $v$. A dimension-one lower sieve
gives
$$
 \sum_{\substack{P<p\le2P,\ \mathrm{Frob}_p=C\\
                    r\mid v\Rightarrow r>z_0\ (r\ {\rm prime})}}
           W(p) \gg_F \frac{\beta P}{\theta L^2}.                \tag{8}
$$
The constant here can be taken independent of sufficiently small
fixed $\theta$. Indeed the product of local factors is
$\asymp_F 1/\log z_0$ by Mertens, and (5) supplies the level
$z_0^{C_0}\le P^\nu$ for a sufficiently large fixed $C_0$.
Removing the logarithmic weight costs a factor $\asymp L$.

Here are details of the sieve bounds used in this section. As in
[#944, §2](https://github.com/porarrirr/yamamura-conjecture/blob/df946139b8c5a6eb5abf576ea8f33591c325f211/research/strategies/short-window-binary-rank.md),
group the sieving primes up to $z$ by
$z^{2^{-i-1}}<r\le z^{2^{-i}}$. In each group truncate
inclusion-exclusion at the even order $2(i+J)$ and the preceding
odd order, obtaining upper and lower polynomials $U_i,L_i$.
The upper product and
$\prod U_i-\sum_i(U_i-L_i)\prod_{j\ne i}U_j$ bound the indicator
from above and below by telescoping. With independent local densities
$1/(r-1)$ or at most $2/r$ for $r>2$, each group product is bounded
below absolutely, and the expected gap in the group is at most
$M_0^{2(i+J)}/(2(i+J))!$ for an absolute $M_0$ by Mertens.
Fix $J$ to make the sum of relative gaps below $1/4$.
The moduli are at most $z^{C_0}$ with
$C_0=\sum_i 2(i+J)2^{-i}$. The coefficients cost at most
$O(1+\log\log z)$ per squarefree modulus, in addition to the number
of forbidden classes. This proves the asserted use of (5) and
also the upper bounds below via (6).

Delete nonsquarefree $v$ at cost $O_F(P^{1-\theta})$ by summing
over squares $r^2$ with $r>z_0$, using $v\le2P$. If a factor
of $v$ exceeds $P^{1-\theta}$ then $v$ itself is prime,
since $v<P$ and all its factors exceed $P^\theta$. Sieve the
two linear forms $v,H_0v+1$ up to a **fixed** power $P^\eta$
with $C_0\eta<1/4$. Outside the primes dividing $2H_0$ they exclude
two distinct classes. By (6) at moduli $H_0t$ this costs
$O_F(\beta P/L^2)$. Indeed the error for each squarefree sieve
modulus $t$ is $O_F(2^{\omega(t)}P^{1-\nu_{1/2}}/t)$ and
$\sum_{t\le P}2^{\omega(t)}/t\ll L^2$. Here $\omega$ counts distinct
prime factors. This bound is independent of $\theta$. Fix $\theta$
small enough that at least half of (8) remains, taking the minimum
over the finitely many sign patterns if needed.

For a missing prime $P^\theta<q\le P^{1-\theta}$, count the
remaining tests with $q\mid v$. Write $v=qu$ and sieve
$u,H_0qu+1$ at $P^\eta$ with $C_0\eta<\theta/4$. All prime
factors of $u$ exceed this cutoff, as does $q$. Thus one again
has two forbidden classes outside $2H_0$. Now use (6) at
$H_0qt\le P^{1-\theta/2}$ to obtain
$$
       \ll_{F,\theta,\epsilon}\frac{\beta P}{qL^2}.                \tag{9}
$$
The total remainder is
$\ll_{F,\theta,\epsilon}(P^{1-\nu_{\theta/2}}/q)
 L^2(1+\log\log P)$, absorbed for large $P$.
The same upper estimates count the unweighted primes of positive
$W$ by using a smooth majorant equal to 1 on its support, with
integral $O(1/L)$. Consequently (8) and (9) can also be used with
the cardinality formulation in [OneResidue.many](../../Yamamura/Research/OneResidue.lean).

By the union bound over the missing primes, choosing $\kappa$
sufficiently small leaves $\gg_{B,\epsilon}P/L^3$ primes.
Every remaining $v$ is squarefree and divides $m^2-1$ for all
$m\in\mathcal M$. The factor $g$ divides 4 and is coprime to $v$,
so $d\mid m^2-1$. Equation (4) proves (1).

## 5. Full rank for every fixed odd modulus

The parity conclusion of §1 extends to **every fixed odd integer
$B>1$**, with new constants depending on $B,\epsilon$. In fact we
get rank $B-1$ on the abstract labels $r=n-1\bmod B$ other than
zero. Here the rows may use different divisors of $B$. We prove
that these rows together span every pattern. We do not require a
single prime to realize every prescribed pattern at a general $B$.

In more detail, take any finite list of odd $n$ with
$X^2\le n\le(1.01X)^2$, and define $E$ as in §1 with $n-1$
in place of $m^2-1$. If $E<\kappa$, any square relation among
the integral products $W_n$ uses an even number of terms in each
nonidentity residue of $n\bmod B$. Thus at square degrees we
obtain the stated discriminant result. We need two arguments.
A calculation modulo 4 detects departures from invariance under
the unit group. Products of the signs on whole orbits then detect
the invariant part.

### 5.1. The available rows

For each divisor $b>1$ of $B$, take $K=\mathbb Q(\zeta_b)$ with
$\zeta=\zeta_b$, $R=K(2^{1/b})$ and
$T=K(\sqrt{3(1+2\zeta^j)}:1\le j<b)$.
The classes defining $T$ need not be independent.
Set $A$ equal to the cyclotomic field of modulus
$4b^2\cdot\prod_{\rho}\rho$, with $\rho$ ranging over the odd
primes outside $b$ dividing $3(2^b+1)$.
Choose a residue of $p$ giving
$$
 p\equiv1+b\bmod b^2,\qquad p\equiv3\bmod4,
 \qquad p\not\equiv0,1\bmod\rho
$$
and take the residue at $\rho$ to be a square for $\rho\ge5$.
At $\rho=3$ outside $b$ take 2. The cyclic extension $R/K$ has
odd degree $b$ and complex conjugation acts by inversion, so
$R\cap A=K$. We may fix this cyclotomic action and the action
$2^{1/b}\mapsto\zeta\,2^{1/b}$ simultaneously on $RA$.

Use **every lift** of this action to $RAT$, one Chebotarev class
per lift. For each such lift, §§3–4 give primes $p$ in the common
band, with $(p-1)/b=d=2v\equiv1\bmod b$ and $d\mid n-1$
for the entire list. Indeed the only possible ramified primes
divide $2b\cdot3(2^b+1)$, so $v$ is already coprime to them.
No primality condition on the roots or square condition on the
degrees was needed for those estimates. Here $g=2$ divides
$n-1$ for every odd $n$. Take $\theta,\kappa$ small enough for
the finitely many divisors and lifts, as in §1.
The sign on the label $r$ is given by the action on
$\sqrt{3(1+2\zeta^r)}$ by (4), with sign $+1$ at $r=0\bmod b$.
The Chebotarev argument realizes this entire row whether or not
all labels occur in the list.

### 5.2. Detecting departures from invariance

Suppose $c_r\in\mathbb F_2$ is orthogonal to all these binary
rows (negative means 1), taking $c_0=0$. Put
$C(X)=\sum_{0\le r<B}c_r X^r$ with coefficients represented by
0 and 1. For each $b$ as above form
$$
         u=\prod_{c_r=1}3(1+2\zeta^r)\ \in K.
$$
All lifts act trivially on a chosen square root of $u$.
Taking ratios of lifts shows $\sqrt u\in RA$, hence
$\sqrt u\in A$ because $[RA:A]$ is odd and $u\in K\subseteq A$.
Therefore $K(\sqrt u)/\mathbb Q$ is abelian. In particular
$\tau(u)/u$ is a square in $K$ for every $\tau\in\operatorname{Gal}(K/\mathbb Q)$.
For example $\tau(\sqrt u)/\sqrt u$ is fixed by
$\operatorname{Gal}(K(\sqrt u)/K)$, since the groups commute.

At the primes above 2 we have
$$
 u\equiv1+2\sum_{c_r=1}(1+\zeta^r)\pmod4 .
$$
A square congruent to 1 modulo 2 is congruent to 1 modulo 4
here. Indeed 2 is unramified, so the reduction ring modulo 2
is reduced and the square root is itself 1 modulo 2. Thus
$C(\zeta^a)=C(\zeta)$ modulo 2 for every $a$ coprime to $b$.
This is an application of the first dyadic digit to the
**phase table**, a different family from the critical values
of [#935](https://github.com/porarrirr/yamamura-conjecture/blob/305637fc8c96f327585450083a3552e74c261c8e/research/strategies/full-dyadic-critical-classes.md).

For each unit $a\bmod B$, this says $C(X^a)-C(X)$ is zero
modulo $\Phi_b(X)$ over $\mathbb F_2$ for every $b\mid B$,
including trivially $b=1$. Since $B$ is odd these factors are
pairwise coprime. Reduction modulo $X^B-1$ proves $c_{ar}=c_r$.
The unit group acts transitively on elements of each additive
order $s\mid B$. Write $e_s$ for the common coefficient there.
We still have to exclude nonzero $e_s$ for $s>1$.

### 5.3. Detecting a whole orbit

On the labels of additive order $s$ modulo $B$ the map
$r\mapsto\zeta_b^r$ attains each primitive $t$-th root exactly
$\varphi(s)/\varphi(t)$ times, for
$$
                    t=s/\gcd(s,B/b).
$$
This is the power map by $B/b$ on primitive $s$-th roots.
For $t=1$ all entries are positive. For $t>1$ the product over
one copy of the primitive roots has sign $(\Phi_t(-2)/p)$
since $\varphi(t)$ is even. This symbol equals $-1$ exactly
when $t$ is squarefree. To see it, every prime factor of
$\Phi_t(-2)$ sees $p$ as a nonzero square. This is by the
chosen progression for primes dividing $b$ and for $\rho\ge5$.
If $3\nmid b$, the possible exception 3 does not divide
$\Phi_t(-2)$, since $-2\equiv1\bmod3$, $t>1$ and $3\nmid t$.
Now reciprocity and $p\equiv3\bmod4$ give the assertion because
$$
 \Phi_t(-2)=\prod_{a\mid t}(2^a+1)^{\mu(t/a)}
                \equiv3^{\mu(t)}\pmod4 .
$$
Also $\varphi(s)/\varphi(t)$ is odd exactly when $s,t$ have
the same prime support, as all primes are odd.

If there is a nonzero $e_s$ with $s>1$, choose such an $s$
with the fewest distinct prime factors and set
$$
       b=\prod_{\ell\mid s,\ \ell\ {\rm prime}}
               \ell^{v_\ell(B)-v_\ell(s)+1}.
$$
For an orbit of order $w>1$ to contribute a negative product at
this $b$, each prime of $w$ must divide $b$ and must satisfy
$v_\ell(w)-v_\ell(B/b)=1$. Equivalently $w$ is the product of
a nonempty subset of the exact prime powers of $s$. Among these
orbits only $s$ itself has nonzero coefficient, by minimality.
Thus the row pairs to 1, a contradiction. This proves the full
rank and hence the assertion for square relations.

The argument uses no assertion that $\Phi_t(-2)$ has a primitive
odd valuation for general $t$. It also gives a multiplicity
bound for the witnesses to a failed relation, since a single
successful lift supplies $\gg_{B,\epsilon}P/L^3$ distinct primes.


## 6. Examples, size and limits of the conclusion

To see that the condition can hold nontrivially, take the product
$V$ of all primes in the indicated range. Then
$\log V=O(P^{1-\theta})=o(\log X)$. A prescribed residue of an
odd root modulo $B$ can be combined with any independent choices
$m\equiv\pm1\bmod q$ for $q\mid V$ by CRT, for large $X$.
Thus each choice has $X^{1-o(1)}$ roots in the interval with no
missing primes. By also prescribing divisibility by a fixed odd
prime outside $2B$ one gets composite examples in all of these
classes. Taking $X=\sqrt{(8/5)2^j}$ gives blocks strictly inside
the third dyadic quarter. This existence count uses only integers,
and does not assert a prime count in these progressions. The
single-root theorem itself applies equally to prime roots.

The statements are for fixed $B$ and $\epsilon$. For each fixed $M$
even the condition $E=0$ allows $m^2\equiv1\bmod M$ by the same CRT.
There is no uniformity allowing $M$ to exceed the degree. A residual
root could also have too many missing primes at every permitted
scale. The first open pointwise step is to detect such roots or prove
they cannot pass all remaining tests. Neither existence nor emptiness
of the residual set follows here.

## 7. Reproduction and verification boundary

Run from the repository root with Lean 4.36.0, the pinned Mathlib
and Python 3.12.16.

```sh
lake build Yamamura.Research.OneResidue
lake env leanchecker --verbose Yamamura.Research.OneResidue
python3 Yamamura/Research/check_one_residue.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/one-residue.json
```

The graph nodes `one-residue-iff`, `one-residue-many` and
`one-residue-nine` cover the exact all-negative test, the finite
incidence bound with symmetric towers, and the certified $B=9$
example, respectively. The latter uses $p=1322173$,
$d=146908=4\cdot19\cdot1933$ and $z=45191$.
The certificate checks primality, period and all eight negative
entries by kernel computation. For every second band of this prime,
if $146908\mid m^2-1$, the prime detects $m$ exactly when
$9\nmid m^2-1$. This finite example uses no sieve conditions.

[The standard-library control](../../Yamamura/Research/check_one_residue.py)
checks complete tables for $B=3,5,7,9,16$ and a separate
simultaneous experiment. At $m=1+176039121860k$,
$16149\le k\le16243$, all 95 roots are strictly in the third
quarter. The pairs $(p,e)=(1322173,5),(6571,8),(118189,6)$
are simultaneously in the second band. These are the exact
columns in row order.

| $m^2\bmod9$ | Count | Signs | Example root | Type |
| --- | ---: | --- | ---: | --- |
| 0 | 32 | $-,+,-$ | 2843031818039001 | composite |
| 4 | 21 | $-,-,+$ | 2844440131013881 | prime |
| 7 | 22 | $-,+,+$ | 2846376561354341 | prime |
| 1 | 20 | $+,+,+$ | 2848665069938521 | prime |

The script checks the 285 entries both directly and by the tables,
all seven nonempty products of the three nonidentity sign vectors, and
primality of the three indicated roots by exhibiting an element of
order $m-1$. Thus every choice from each of the first three rows
gives three independent rational discriminant classes by §1.
For the fourth row these tests give no conclusion.

For §5 take $B=45$ and $X=319\cdot2^{5000}$. The script gives
44 explicit triples $(p,b,e)$ with $p\le74441071$ in the common band.
They can be found by scanning $p\equiv1+b\bmod b^2$ in increasing
order for each $b=3,5,9,15,45$, requiring $p\equiv3\bmod4$,
$\gcd((p-1)/b,45)=1$ and order $b$ for $2^{(p-1)/b}$, retaining
successive independent rows. The lcm of the 44 complementary factors
has 603 bits. In the required intervals choose the first odd degree
in each nonidentity class, and the first root in each root class,
subject to being 1 modulo that lcm. Retain one root per nonidentity
square class modulo 45. The script compares the direct signs with
(4) on all $44(44+11)=2420$ entries. The cumulative ranks on odd
degrees are $2,6,12,20,44$ after the successive divisors. The matrix
on the eleven actual square degrees has rank eleven. This verifies
the finite sign matrices without requiring that their primes were
generated by the asymptotic sieve or its particular progressions.

The finite
computations do not test a uniform asymptotic cutoff. The graph
node `one-residue-kummer` records the full argument as a candidate.
