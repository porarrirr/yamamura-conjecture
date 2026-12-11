# Fully split half-row Cayley blocks at p=2n+1

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
#653 (above-degree angles), #677 (the distinct norm-one half-row
$p=2n-1$), #679 (inversion weights), #684/#685 (anharmonic supports).
Exploration; no target, endpoint, graph, or route change.

## Exact Cayley transport and single Fermat quotient

Let $p=2n+1>3$ be prime, $F=F_n$, $L(Z)=\sum_{j=1}^{p-1}Z^j/j$,
and $T(z)=(1-z)/(1+z)$. The even root filter gives
$F(u^2)=1+L(u)+L(-u)$, exactly in characteristic zero before any
reduction. In characteristic $p$ there is an identity of rational
functions, not just an identity on the prime field:
$$
 (1+z^p)F(T(z)^2)=(1+z^p)F(1)-2L(-z). \tag{1}
$$
In fact $F'(x)=(x^n-1)/(x-1)$. If $u=T(z)$, then
$2u'/(u^2-1)=1/z$, so the derivative of $F(T(z)^2)$ is
$(u^p-u)/z$. Over $\mathbf F_p$ this equals
$2(1-z^{p-1})/((1+z)(1+z^p))$. Thus the derivative of the left
of (1) plus $2L(-z)$ is zero. It is a polynomial of degree at
most $p$, because $(1+z^p)=(1+z)^p$ clears the entire
denominator. Only constant and degree-$p$ terms can remain.
Its value at zero and its degree-$p$ coefficient are both $F(1)$
(the leading coefficient follows since $T(z)$ tends to $-1$).

For any unit $a\in\mathbb Z_p$ define
$q_p(a)=(a^{p-1}-1)/p$. Let $z$ be the Teichmüller lift of a
scalar residue $z_0\ne0,\pm1$, and set $u=T(z)$ and $x=u^2$.
Every critical residue is reached this way. With $a_\pm=(1\pm z)/2$,
$$
 F(x)=1+2q_p(a_+),\qquad F(x^{-1})=1+2q_p(a_-)\pmod p. \tag{2}
$$
Indeed $F(1)=1+L(-1)=1-2q_p(2)\bmod p$; the binomial quotient
gives $L(-z)=-(1+z)q_p(1+z)\bmod p$ since $z^p=z$.
In (2) the reciprocal-pair condition is exactly
$q_p(a_+)=q_p(a_-)=-1/2$. The Cayley map sends $z^{-1}$ to
$-u$; therefore the resultant on all nonidentity $n$-torsion
is a product of one scalar quotient per inverse class of $z$.
This uses split primes; the two norm-one conditions in #677
are not substituted for (2).

## Affine transport of a whole quartet

Let $c=q_p(2)$ modulo $p$ and $t=2(1-c)$. Write $u=T(z)$
also for its scalar reduction in formulas over $\mathbf F_p$, and
put $A=F(u^2)$, $B=F(u^{-2})$, $C=F(z^2)$, $D=F(z^{-2})$.
Then
$$
 (1+u)(C-t)=-A-uB,\qquad
 (1-u)(D-t)=-A+uB. \tag{3}
$$
To obtain the exact coefficients, take $z$ genuinely Teichmüller
and $u=T(z)$ in $\mathbb Z_p$. Equation (2) gives
$q_p(u)=(B-A)/2\bmod p$, because $u=a_-/a_+$. The Teichmüller
replacement of $u$ is $u(1+p q_p(u))\bmod p^2$; the resulting
change of $q_p(1\pm u)$ is $\mp u q_p(u)/(1\pm u)$. Before
replacement $q_p(1\pm u)=q_p(2)-q_p(1+z)$, using
$1+u=2/(1+z)$ and $1-u=2z/(1+z)$. Reapplying (2) from the
Teichmüller replacement gives (3). In particular
$$
 CD=\frac{(t-A)^2-u^2(t-B)^2}{1-u^2}.
$$

For odd-square $n$, $p\equiv3\bmod8$. There are no fixed
reciprocal-pair blocks: $z^2=u^2$ or $(zu)^2=1$ would give
a square root of $-1$ or 2 by substituting $u=T(z)$. Thus
the critical residues partition into genuine quartets. If
$t\ne0$ and both members of one reciprocal pair are stationary,
its partner pair consists of the same nonzero residue $t$.
That partner has square unit contribution. This is a genuine
local support restriction, not a claim about the product of
all remaining quartets. In fact the affine equations alone
allow both signs even when all four values are nonzero:
if $B=t\ne0$ and $A\ne0,t$, the product has quadratic
character $\chi_p(At/(1-u^2))$, with both signs possible
as $A$ varies. This is a limitation of the equations as
constraints, not an assertion about actual polynomial values.

## Exact two-digit weighted reciprocal lift

In $\mathbf F_p[Z]$ let
$J(Z)=\sum_{j=1}^{p-1}H_{j-1}Z^j/j$ and
$D_2(Z)=\sum_{j=1}^{p-1}Z^j/j^2$.
The $p$-integral binomial expansion is
$$
 L(Z)\equiv (1-Z^p-(1-Z)^p)/p+pJ(Z)\pmod{p^2}.
$$
The elementary product expansion of $L^2$ gives
$$
 \tfrac12 L(Z)^2=(1-Z^p)J(Z)-Z^p D_2(Z)\pmod p.
$$
For degree $p$ the product coefficient is zero by the inverse
squares sum. At degree $p+j$, $1\le j\le p-2$, the coefficient
is $-H_j/j$ by $1/(ab)=(1/a+1/b)/(a+b)$.
Inversion of the index gives
$L(v^{-1})=-v^{-1}L(v)$ and
$D_2(v^{-1})=v^{-1}D_2(v)$ for scalar $v$.
Consequently for $v\ne0,1$,
$$
 J(v)+v^2J(v^{-1})=\tfrac12 L(v)^2.
$$

Define the explicit scalar two-digit term
$$
 B(z)=1+\frac{2q_p((1+z)/2)}{1+p q_p((1+z)/2)}
 \pmod {p^2},
$$
with $z$ taken Teichmüller modulo $p^3$. The binomial even
projection at $u=T(z)$ uses
$(1-u)^p+(1+u)^p=2^p/(1+z)^{p-1}$, so
$F(u^2)\equiv B(z)+p(J(u)+J(-u))\bmod p^2$.
The same holds at $u^{-2}$ after $z\mapsto-z$.
Replacing these arguments by their Teichmüller lifts changes
neither value modulo $p^2$: their difference lies in $p$ and
$F'$ vanishes at the critical residues. In the arithmetic
weight $u^2$ the exact combination is
$$
 F(\widetilde{x})+u^2 F(\widetilde{x}^{-1})
 \equiv B(z)+u^2 B(-z)
       +\frac p2\bigl(L(u)^2+L(-u)^2\bigr) \pmod{p^2}. \tag{4}
$$
Thus this weighted combination uses no dilogarithm. If the
pair is simultaneously stationary, its two lifts have depth
one, and (4) is zero, their first digits $a,b$ obey
$ab=-u^2b^2$. At $p\equiv3\bmod4$ the normalized pair product
is then nonsquare. The other reciprocal pair in this quartet
does not cancel it when $t\ne0$, by (3). This is conditional:
(4) alone does not determine both lift digits and does not
give the full discriminant character if other quartets
contribute angular factors.

## Actual split rows of arbitrary width

The scalar inversion projection also applies away from the half
row. Let $p=kn+1$ be prime, $k\ge2$, and $x=z^k\ne1$ for
scalar Teichmüller $z$. Put $w=\omega z$ for
$\omega\in\mu_k$, and $Q_w=q_p(1-w)$. Then
$$
 F_n(x)\equiv 1-\sum_{\omega\in\mu_k}(1-w)Q_w\pmod p.
 \tag{5}
$$
For the exact first two digits there is a transport from the
actual value to a shifted reciprocal harmonic section:
$$
 F_n(x)-1+k\sum_{j=0}^{n-1}\frac{x^{-j}}{kj+2}
 \equiv
 \sum_{\omega\in\mu_k}(1-w)^2
           \left(-Q_w+\frac p2 Q_w^2\right)\pmod {p^2}. \tag{6}
$$
To see this, the binomial scalar term of $L(w)$ is
$-(1-w)Q_w$. Also $q_p(1-w^{-1})=Q_w$ on the true lift,
and the weighted $J$ identity gives
$L(w)+w^2L(w^{-1})\equiv(1-w)^2(-Q_w+pQ_w^2/2)$.
Summing first over $\omega$ keeps indices divisible by $k$
in $L(w)$. In $w^2L(w^{-1})$ it keeps precisely the indices
congruent to 2 modulo $k$, giving the displayed offset section.
For $k=2$ the offset section is $x(F_n(x^{-1})-1)$ and (6)
is a second, wholly scalar formula for (4). For $k>2$ it is
not the actual inverse critical value; ignoring the offset
would be an invalid sign reconstruction. More precisely, the
$d=D_2(w)$ correction coefficient in $J(w)$ is $w/(1-w)$,
and the inversion formula gives coefficient $-1/w^2$ times
this in $J(w^{-1})$. When $k\ge3$, two values of $w^2$ differ;
thus only the zero linear combination of the **two actual**
unweighted critical values cancels all allowed corrections
using inversion alone. This argument does not assert that the
actual finite dilogarithms are independent. These identities
compress actual split-prime gates but do not force a
successful value of $k$ or a full nonsquare sign.

## Actual controls and joint failure

At $N=327^2=106929$, $p=213859=2N+1$, exactly two split
roots are stationary (129298 and 168354) and each has depth
one, with units 60269 and 201986. They lie in different
quartets. The full normalized discriminant unit is the
nonsquare 174388: valuation parity alone would miss this.
At $N=237^2=56169$, $p=112339=2N+1$, the unique stationary
root 45982 has first digit 58180. The full valuation is odd
although the normalized unit 92857 is square.

The joint proposed selector “try both $2N-1$ and $2N+1$
whenever both are prime” fails at strict-Q3
$N=951^2=904401$. Both primes are units:
$$
\begin{array}{c|r|l}
p & \operatorname{disc}(F_N)\text{ up to squares mod }p &
\text{square root of the reported unit}\\\hline
1808801 &374383 &486654\\
1808803 &195030 &442758
\end{array}
$$
These are actual ordinary resultants on $S_N=(X^N-1)/(X-1)$.
The second is independently the complete scalar product
from (2). The multiplicative prefactor is $N$, a square.
At $p=13$ the true normalized leading Band 2 resultant is
6 modulo 13, a nonsquare (compute both in the degree-two
quotient and by evaluating $S_N(-2)$). Thus this is a
counterexample to the joint selector only, never to the
conjecture.

## The failed split prime becomes a witness on its whole ramified tower

There is a general shallow constant-free transfer, including
positive depths. Let $p$ be odd, $m$ odd and prime to $p$,
$a=\lfloor\log_p m\rfloor$, and $G=p^a(F_m-1)$. Suppose
every $G(\alpha)$, $\alpha\in\mu_m$ including the identity,
is nonzero of depth at most $a+1$. For every even $k\ge2$,
the full discriminant of $F_{mp^k}$ has the same squareclass
over $\mathbb Q_p$ as the full discriminant of $F_m-1$.

Indeed write a critical root as $\alpha\beta$ with
$\beta^{p^k}=1$. The terms of $p^{a+k}F_{mp^k}(\alpha\beta)$
whose index is divisible by $p^k$ give exactly
$G(\alpha^{p^k})$. Its constant term $p^{a+k}$ and terms
with index valuation below $k-1$ have valuation at least $a+2$.
The first omitted shell consists of indices
$p^{k-1}(p j+r)$, $0\le j<m$, $1\le r<p$. Each has the
common scale $p^{a+1}$. Its residue after division by this
scale is
$$
 \left(\sum_{j=0}^{m-1}y^j\right)L(w),\qquad
 w=\overline{\alpha}^{\,p^{k-1}},\quad y=w^p .
$$
Here $\overline\beta=1$. The product is zero, by a geometric
sum for $\alpha\ne1$, and by $L(1)=0$ for $\alpha=1$.
Thus the total error has valuation **strictly** greater than
$a+1$ even at ramified $\beta$. This yields the correct depth
and leading unit whenever the stated shallow condition holds.
Simply transferring the constant-one $F_m$ would be false.

For squareclasses, divide the true normalized product by
its product of tame approximations. The ratio is rational
$p$-adically by Galois invariance and is a unit congruent to
1 modulo $p$, hence a square. The Frobenius power permutes
the tame roots. The tame identity occurs $p^k-1$ times (even),
and all other tame factors occur $p^k$ times (odd). The
discriminant prefactors give the same squareclass because
$k$ is even and both degrees are odd. This proves the
transfer, without assuming the tame factors are units.

There is also a corrected next shell at every nonidentity
tame root when $k\ge3$. Use $w=\alpha^{p^{k-1}}$ and $y=w^p$
before reduction. Expand
$(p j+r)^{-1}\equiv r^{-1}-p j r^{-2}\pmod{p^2}$.
The first term cancels *exactly* at every wild root because
its block multiplier is $\sum y^j=0$; the wild part in
$r$ is independent of $j$. The second gives
$$
 p^{a+k}F_{mp^k}(\alpha\beta)
 \equiv G(y)-p^{a+2}\frac{m}{y-1}D_2(\overline w)
       \pmod{\mathfrak p^{>a+2}},
 \quad \alpha\ne1. \tag{7}
$$
The notation on the right means error of valuation strictly
greater than $a+2$, not necessarily the next integral power.
Use any unramified lift of $D_2(\overline w)$. Here
$\sum j y^j=m/(y-1)$, the shell at $k-2$ vanishes at this
precision by the geometric sum over $mp$ blocks, and the
constant has depth at least $a+3$. On reindexing by $y$,
$w$ is its inverse Frobenius image, so the corrected tame
list in (7) is independent of $k$. If each corrected
nonidentity value has depth at most $a+2$ and $G(1)$ has
depth at most $a+1$, the same squareclass argument yields
a stationary full squareclass for every even $k\ge4$.
The restriction at the pure identity is important; (7)
does not assert this next precision there.

This correction is necessary on actual inputs: at $p=11$,
$m=85$, and the order-five Teichmüller lift of 3, the first
boundary digit changes from 4 to 2, switching the factor's
unit character. At $m=475$ and the same prime and root it
changes from 6 to 0, recovering the deep branch of #630.
These two controls concern a local factor, not a square
degree or a full discriminant witness.

At the very twin failure $m=951^2$, $p=1808803$, this
constant-free product has exactly one singular residue,
1669601, whose first lift digit is 992280. The other
critical roots multiply to 929942 modulo $p$ and the
identity has residue 713730. The full normalized unit
188507 is nonsquare and the depth sum is odd. Therefore
every $m p^{2h}$, $h\ge1$, has odd full valuation at this
same $p$ (and a nonsquare normalized unit). The original
degree had square unit at $p$; it was the constant change
under inflation that switched the behavior. This family
visits strict Q3 infinitely often; the term with $h=5$ is
already in strict-Q3 block 227. This does not choose a
witness at a new prescribed degree, since it only transfers
from a verified constant-free seed.

There are even infinitely many strict-Q3 members of this
one tower with **both** $p=1808803$ and 13 as witnesses.
The 13-adic part only needs leading Band 2, since
$m p^{2h}\equiv m\bmod12$, $13$ does not divide the degree,
and the normalized formula
$2^{1-N}(2^N+1)/3\bmod13$ depends only on $N\bmod12$ and
equals 6. The seed $m$ lies in the interiors of both
its dyadic Q3 interval and its base-13 Band 2 interval.
Apply simultaneous recurrence to the two fractional
coordinates of $2h\log_2 p$ and $2h\log_{13}p$;
both can return arbitrarily close to integers
infinitely often, with no log-independence assumption.
For example $h=47$ is in strict-Q3 block 1973 and
has base-13 height 533, both exact integer inequalities.

## Replay

    python3 Yamamura/Research/check_split_half_row_cayley.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Python 3.12.16 / FLINT 0.9.0 / SymPy 1.14.0: 23 polynomial
comparisons, 3016 exact scalar/weighted/angular rows, 1268
general split-row offset lifts, four strict-Q3 anchors, and
the joint failure including an independent full scalar product.
Exact replay took 53.81 seconds and 282172 KiB peak RSS.
Lean/Mathlib 4.36 checks the full homogenized polynomial
identity (1), the affine and reciprocal algebra, the distinct
square blocks, and the arithmetic of the stated anchor.
The binomial lift formula and normalization linkage are
written proofs and separately checked by exact arithmetic. The first unresolved obligation
is a degree-adapted prime selection or a full, uncancelled
angular sign for every prescribed strict-Q3 odd square.
Fixed half-row alternatives fail even jointly, and a signed
quartet alone cannot choose a full witness.
