# Many nonzero values in each fibre above a square degree

Mathematical research for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
[Finite lemmas](../../Yamamura/Research/OverlappingCauchyRows.lean) ·
[Exact checks](../../Yamamura/Research/check_overlapping_cauchy_rows.py).

## 1. A pointwise bound

Let $q\ge 2$ be an integer, $p>q^2$ a prime, and $y\ne0,c$ arbitrary
in $\overline{\mathbb F}_p$. Write
$$
 f(X)=c+\sum_{i=1}^{q^2}\frac{X^i}i,\qquad
 r=\#\{x:x^q=y,\ f(x)\ne0\}.
$$
For every positive integer $k$,
$$
             q\ge19456 k^3 \quad\Longrightarrow\quad
             r+16k>9k^2+2.                                      \tag{1}
$$
In particular $r\gg q^{2/3}$ as $q\to\infty$, uniformly in all three
parameters $p,y,c$. No zero hypothesis or splitting assumption is used.
For $q\ge1\,284\,239$ we can take $k=4$, giving $r\ge83$ in each fibre.
A second substitution in §5 gives **$r\ge102$** on this same range,
including $y=1$. Section 5 spells out the effect on the two
resultants at the actual constant $c=1$. Sections 6–7 treat each
conductor group separately and pass to integer matrices, including at
primes dividing the degree.

The disjoint blocks of
[#987, (2)](https://github.com/porarrirr/yamamura-conjecture/blob/b95bcb794737e4b6d83d266db52aa3e3eadd2443/research/strategies/long-cauchy-rows.md)
give a lower bound of order $q^{1/3}/\log q$ here. The
[moment determinant on main](harmonic-coefficient-structure.md)
already gives a stronger linear bound apart from at most one parent
when $q$ is an odd prime. The possible exceptional parent matters:
in particular Frobenius always fixes $1$. The argument below works
for that parent itself. It uses two families of overlapping rows and
makes all iterates polynomial by imposing divisibility **before**
translating. This saves a factor of order $H$ in the degree budget
when using $H^2$ monomials.

## 2. Finite criterion for any length

For this section and the next two replace the length $q^2$ by any
$1\le b<p$ and the fibre exponent by $2\le t\le b$. Keep the definitions
of $f,r$ with these changes. Write $b=tv+s$, $0\le s<t$. Take a nonempty
interval $I$ inside $[1,s]$ or $[s+1,t-1]$, of length $J$. Put $u=v+1$
in the first case and $u=v$ in the second. Use positive integers
$H,w,K,A$ and write $M=H^2$. The following conditions are incompatible:
$$
\begin{aligned}
  & H\ge2,\quad w\le J,\quad K\le M\le u,\\
  & KA+8wHM<MA,\\
  & MA+(r+2(H-1))u\le wu,\qquad wu+MA<p,\\
  & A+2wu<K(J+1-w).                                             \tag{2}
\end{aligned}
$$

### Choosing the rows

For $0\le i<w$ put
$$
 R_i(X)=\sum_{j=0}^{u-1}\frac{y^j}{X+i+jt}.
$$
If $[a,a+w-1]\subset I$, then
$$
 R_i(a)=\frac1t\sum_{x^t=y} f(x)x^{-a-i}.
$$
Indeed, averaging powers keeps exactly the exponents congruent to
$a+i$ modulo $t$. They lie strictly above zero, so the constant drops out.

Take coefficient vectors $v=(v_i)_{i<w}$ satisfying the $r$ homogeneous
equations $\sum_i v_i x^{-i}=0$ at the nonzero values in the fibre.
There is a subspace of dimension $\ell=2(H-1)$ of such vectors on which
every nonzero vector has at least $w-r-\ell+1$ nonzero entries.
Evaluate polynomials of degree $<r+\ell$ at $w$ distinct points, for
instance $0,\ldots,w-1$. By (2), $r+\ell<w$. Evaluation is injective,
the equations leave dimension at least $\ell$, and the root bound
gives the assertion. This is the argument of `dense_kernel`.

Use a basis of this subspace as rows of an $\ell$ by $w$ matrix $V$
and put $G=VR$. The $\ell$ functions all vanish at the $J+1-w$
starts $a$. Every nontrivial constant linear combination has at least
$(w-r-\ell+1)u>MA$ distinct simple poles. The $wu$ possible poles
$-i-jt$ are distinct since $w\le J<t$ and $w+(u-1)t\le b<p$, with
residues in each used row all nonzero.

## 3. Clearing all the translations simultaneously

For $0\le k<M$, in the variable **before** translating, put
$$
 B_{ik}(X)=R_i(X)-y^k R_i(X+kt)
 =\sum_{0\le j<k}\frac{y^j}{X+i+jt}
  -\sum_{u\le j<u+k}\frac{y^j}{X+i+jt}.
$$
Each difference is proper and has denominator dividing
$$
 D_i(X)=\prod_{j=0}^{M-1}(X+i+jt)(X+i+(u+j)t).
$$
Products include repetitions. Write $B_k=(B_{ik})_{i<w}$.
Split the coordinates of $Z$ into two groups of size $H-1$ and
prepend $1$ to each group, obtaining column vectors $Z_L,Z_R$.
Use the $M$ coefficients of
$$
          P(X,Z)=Z_L^{\mathsf T} C(X) Z_R,\qquad \deg C_{ij}<A.
$$
For each column $i$ of $V$ write $v_i,z_i$ for its two halves, now
prepended by **zero**. Impose the following polynomial divisibilities
entry by entry:
$$
          D_i^2\mid v_i^{\mathsf T} C,\qquad D_i^2\mid C z_i.     \tag{3}
$$
There are at most $w\cdot 2H\cdot 4M$ scalar conditions, by remainders.
For every pair $i,j$ they imply
$D_iD_j\mid v_i^{\mathsf T}C z_j$: the square of that scalar polynomial
is divisible by $(D_iD_j)^2$. This handles overlapping poles in the
corrections, even when $p$ is just above $b$.

Consequently all the coefficients in $Z$ of
$$
                    P(X,Z+VB_k(X))                              \tag{4}
$$
are polynomials of degree $<A$ for every $k<M$. In the expansion,
each single correction is cleared by one of (3), and every mixed
correction by the product divisibility. Properness gives the degree
at infinity. For $0\le k<K$ impose on the original coefficient space
the vanishing of the polynomial part at infinity of $P(X,VB_k(X))$.
This is linear and costs at most $KA$ conditions: one can use ordinary
division by a fixed common monic denominator for each $k$. By (2)
a nonzero $P$ exists, and (4) shows these $K$ functions vanish
identically. See `mixed_dvd` and `auxiliary`.

At $X=a-kt$ with $[a,a+w-1]\subset I$ we have $G(X)=VB_k(X)$, since
$G(a)=0$. These evaluations are defined: each row denominator there
is $a+i+(j-k)t$ with $0<a+i<t$ and $-p<a+i+(j-k)t\le b$. The
$K(J+1-w)$ grid points are distinct by reduction modulo $t$ over the
integers and the bound $J+(K-1)t\le b<p$ on the length of their
containing interval. Clearing the $wu$ pole factors twice in
$P(X,G(X))$ gives degree $< A+2wu$. The last line of (2) forces
$$
                          P(X,G(X))=0                           \tag{5}
$$
identically.

## 4. Why (5) is impossible

Work over the field of rational functions in $X$, with constants
$\overline{\mathbb F}_p$. On the space with the $M$ monomials used above
define the semilinear operator
$$
    \sigma Q=Q(X-t,y Z+VB_1(X-t)).
$$
This preserves the kernel of substitution $Z=G(X)$ and
$\sigma^j P=P(X-jt,y^j Z+VB_j(X-jt))$ for $0\le j<M$, by telescoping.
In particular all these rows have polynomial entries of degree $<A$
by (4). The span of all forward iterates has a basis consisting of the
first $d\le M$ rows: at the first linear dependence their span becomes
stable. Every row in it satisfies (5).

Order monomials by increasing total degree with any fixed tie-break.
Choose a nonzero row $Q$ in the span with the least possible leading
monomial and normalize its leading coefficient to one. It is unique
by subtraction. All its coefficients have representations with numerator
and denominator of degree at most $d(A-1)$. To see this, scan columns
from largest monomial down, keeping each rank increase. There are $d$
pivots. Kill the first $d-1$ by a polynomial combination of the basis
rows with weights of degree at most $(d-1)(A-1)$. This is possible:
the number of scalar unknowns exceeds the number of equations by
$$
 d((d-1)(A-1)+1)-(d-1)(d(A-1)+1)=1.
$$
This is `eliminate` with $m=d-1$. Independence makes the resulting row
nonzero. Its leading monomial is the last pivot, since every intervening
column is a combination of the preceding pivots. No nonzero row can
vanish on all pivots. Normalizing this row thus gives $Q$ and proves
the claimed bound.

The degree $e$ of $Q$ in $Z$ is 1 or 2, since no nonzero scalar
row satisfies (5). Triangularity and uniqueness imply
$\sigma Q=y^e Q$. Each coefficient of degree $e$ is fixed by translation
by $-t$. A finite pole would produce $p$ distinct poles, impossible
by the degree bound $d(A-1)<MA<p$. A polynomial of positive degree
less than $p$ cannot be fixed, by its first difference. So the leading
homogeneous part has constant coefficients.

Choose a variable in the leading monomial and delete it to obtain a
monomial $T$ of degree $e-1$. Let $R(X)$ be its coefficient. Comparing
that coefficient in the eigenvector equation gives
$$
 R(X-t)+\lambda\cdot VB_1(X-t)=y R(X),
$$
where $\lambda_i$ is the coefficient of $Z_i T$ in $Q$, or zero
if missing. There are no repeated variables in a monomial, and one
entry is 1. Hence
$$
 E(X)=R(X)+\lambda\cdot G(X)\quad\text{satisfies}\quad E(X-t)=y E(X).
$$
The second summand has more than $MA$ distinct finite poles by §2.
At least one survives addition of $R$, whose denominator has degree
$<MA$. Yet $E$ has a denominator of degree $<wu+MA<p$. Translating
the surviving pole gives $p$ distinct poles, a contradiction. This
proves (2). The pole argument does not require $y\ne 1$.

## 5. Substitution and application

Take $t=q$, $b=q^2$, $u=q$, $I=[1,q-1]$. If $r+16k\le9k^2+2$, use
$$
 H=8k,\quad w=18k^2,\quad M=64k^2,\quad K=37k^2,\quad A=2736k^3 .
$$
The dimension surplus $MA-KA-8wHM$ is $144k^5$.
The pole bound uses $MA=175104k^5\le9k^2 q$ and
$r+2(H-1)\le9k^2$. The grid surplus is
$k^2(q-666k^2-2736k)>0$. All numerical conditions follow from
$q\ge19456 k^3$; see `square_parameters`. Thus (2) proves (1).

At the residual threshold one can also take
$(H,w,K,A)=(28,253,507,160401)$, allowing $r\le101$. At
$q=1\,284\,239$ and $r=101$, the four differences
$MA-KA-8wHM$, $(w-r-2(H-1))q-MA$, $q^2-wq-MA$ and
$K(q-w)-A-2wq$ are respectively 229, 101038, 1648819142270 and
995567. They stay positive as $q$ increases or $r$ decreases.
See `threshold_parameters`.

Return to the actual $F_{q^2}$ with constant term 1. Take $k\ge2$
with $19456k^3\le q$ and put
$D=9k^2-16k+2$, and
$R_d=\operatorname{Res}(\Phi_d,L_{q^2} F_{q^2})$ as on main.
For $q\ge1\,284\,239$ we may replace $D$ by $\max(D,101)$.
For an odd prime $q$ and $p>q^2$, the LCM is nonzero modulo $p$.
The fibre at 1 contains the trivial root and the $q-1$ roots of order
$q$. Each of the other $q-1$ fibres over a $q$-th root of unity consists
of $q$ primitive $q^2$-th roots. Therefore:

* At least $D$ primitive $q$-th roots have nonzero value, so at least
  $\lceil D/\operatorname{ord}_q(p)\rceil$ irreducible factors of
  $\Phi_q$ are coprime to the reduction of $L_{q^2}F_{q^2}$.
* At least $D+1$ roots in **each** other fibre have nonzero value.
  This is a statement before multiplying the conjugate factors.
  In particular a primitive contact there requires
  $\operatorname{ord}_{q^2}(p)=\operatorname{ord}_q(p)$: a jump
  by $q$ gives all $q$ roots over the same parent in its Frobenius
  orbit over the parent field. The jump exclusion alone was known,
  for example from [#997](https://github.com/porarrirr/yamamura-conjecture/pull/997).
* For composite $q$ the fibre counts still hold. The primitive-root
  interpretation must change: when $y$ has order $q$, each of its
  $q$ children has order $q^2$ because $d/\gcd(d,q)=q$ implies
  $d=q^2$ prime power by prime power. At $y=1$ the count after
  removing 1 is over **all** nontrivial orders dividing $q$.

These estimates count distinct roots. They give no upper bound on
the depth at a particular root. One root of order $q$ and one of
order $q^2$ can still pass the necessary counts. Excluding full
cancellation at the given constant remains open, including the case
of even valuations in both layers. No existence of a residual root
is assumed.

## 6. A block with a left inverse at every parent

The same argument gives a statement for the actual matrices used in the
[binomial contact test of #856](https://github.com/porarrirr/yamamura-conjecture/blob/e37240d8df54ca8a9b582664a55839c417defc57/research/strategies/binomial-contact-cover.md).
This also applies if only one child is a contact. It permits removing a
block of unit pivots from each test, but does not show that the remaining
determinant is a unit.

Use either substitution from §5, with a nonnegative $s$ no larger than
the corresponding excluded endpoint ($9k^2-16k+2$ or 101). Now $s$
denotes the length parameter of a potential relation. Write
$$
 b_j(Y)=\sum_{v=0}^{q-1}\frac{Y^v}{j+qv},\qquad
 \mathcal H(Y)=(b_{a+i}(Y))_{1\le a\le q-1-s,\ 0\le i\le s}.
$$
**The matrix $\mathcal H$ has a left inverse over
$\mathbb Z[1/L_{q^2}][Y]$.** In particular, this assertion is simultaneous
in the parent, with no restriction to reduced coefficient rings.

First specialize to $y\ne0$ over $\overline{\mathbb F}_p$, $p>q^2$.
If the columns are dependent, let $C(Z)=\sum_{i=0}^s c_i Z^i\ne0$
give a relation. In the larger window with $w$ columns, take the map
$$
 (v_i)_{0\le i<w}\longmapsto
 \left(\sum_{i=0}^{w-1} v_i b_{a+i}(y)\right)_{1\le a\le q-w}.
$$
Its kernel contains every coefficient vector of $C(Z)D(Z)$ with
$\deg D<w-s$. Indeed a shift by $j\le w-s-1$ needs the original
relation only up to $a+j\le q-1-s$. Multiplication by $C$ is injective.
Thus the rank is at most $s$, regardless of which end coefficients
vanish. The pole inequality in (2) with $r=s$ gives $w>s$.
The map therefore imposes at most $s$ independent linear equations;
apply the same dense subspace construction as in §2. The resulting
rows $G$ vanish for all $1\le a\le q-w$ by construction. This was the
only use of the nonzero value count in §§2–4. The same contradiction
proves full column rank. The finite linear implication is formalized
in `shifted_rank` and `shifted_dense`.

At $y=0$ take the first $s+1$ rows, available since $2s+2\le q$
by the substitutions. A dependence would make
$\sum_{i=0}^s c_i/(X+i)$ vanish at $1,\ldots,s+1$. Clearing poles
leaves degree at most $s$, so the numerator is zero and each residue
is zero. This also gives full rank.

Every maximal ideal of the indicated coefficient ring gives a field
of characteristic $p>q^2$. Indeed a field of characteristic zero
generated as an algebra over $\mathbb Z[1/L_{q^2}]$ by one element
cannot occur. A transcendental generator leaves a polynomial ring.
An algebraic generator is integral after inverting a further integer,
so every element would be integral over that enlarged localization,
which is false for the reciprocal of a prime not inverted (clear the
monic equation and reduce modulo that prime). In positive
characteristic the generator must be algebraic for the same polynomial
ring reason. Thus no maximal ideal contains all maximal minors.
A linear combination of those minors is 1. Combining the corresponding
adjugates times the row selection matrices gives the asserted left inverse.

### Consequences for contacts

Consider multiplication by $f$ in the basis $1,T,\ldots,T^{q-1}$
modulo $T^q-y$. The columns for $T^{s-i}$ and the rows for $T^{s+a}$
give exactly $\mathcal H(y)$. Their index differences are $a+i$
between 1 and $q-1$. No constant or wrapped term contributes to this
block after the initial folding.

1. Let $U,V$ be polynomials of degrees at most $d\le s$, $U\ne0$.
   Among the roots of $T^q=y\ne0$ the identity $U(x) f(x)=V(x)$
   fails at **at least $s+1-d$** points. Otherwise multiply both sides
   by the monic product of the linear factors of all exceptions. The
   two new coefficients have degree at most $s$, the first remains
   nonzero, and the identity holds in the quotient by separability.
   The high rows of the product then contradict the left inverse.
   No division by $U(x)$ is needed, even at its zeros.
2. Let $B$ be any finite commutative ring in which $L_{q^2}$ is a unit.
   For each $y\in B$ the multiplication matrix has $s+1$ unit pivots
   in that block, after invertible row operations on the high rows.
   Indeed decompose $B$ into its finite local factors. On each, some
   maximal minor is a unit by reduction to the residue field. Row
   permutation, multiplication by its inverse matrix, and elimination
   give the desired operations, which combine componentwise. After
   also clearing the other entries in the pivot rows and columns,
   the determinant test reduces, up to a unit, to size $q-s-1$.
   This applies over prime powers and over the finite lower contact
   algebras of #856. It preserves the cokernel and the ideal of the
   determinant. No common choice of the same minor at all primes is
   asserted. At $s=101$ this removes **102** rows and columns in
   each upper test, even when a lower contact has already been fixed.
   Here the size claim concerns the remaining matrix; it is not a
   running time claim for finding the pivots.

### The actual product for all odd square roots

Let $q$ now be any odd integer in the range of the substitution, and
$s\ge1$. Work over $B=\mathbb Z/M\mathbb Z$ for any $M>1$ coprime to
$L_{q^2}$. Write $\Psi_q(T)=1+T+\cdots+T^{q-1}$. The exact factorization
$$
 \frac{T^{q^2}-1}{T-1}=\Psi_q(T)\prod_{\substack{d\mid q\\d>1}}\Phi_d(T^q),
 \qquad
 \Phi_d(T^q)=\prod_{\substack{e\mid q^2\\e/\gcd(e,q)=d}}\Phi_e(T)
 \quad(d\mid q)
$$
follows by taking the $q$-th power of each root and reading its order.
The factor for $d=1$ on the right of the second identity contains
$T-1$, which is deliberately omitted in the first identity. Thus the
lower group consists of all $e>1$ dividing $q$. The other groups partition
all conductors dividing $q^2$ that do not divide $q$. For a prime $q$
the two groups are exactly the conductors $q$ and $q^2$.

The lower algebra has modulus $\Psi_q(T)$, with basis indices
$0,\ldots,q-2$. The first $s$ columns of multiplication by $F_{q^2}$,
restricted to rows $s,\ldots,q-2$, have full column rank over every
residue field. Otherwise some $U\ne0$ and $V$ of degrees $<s$ satisfy
$UF_{q^2}=V$ modulo $\Psi_q$. Multiplication by $T-1$ gives the forbidden
relation in the full fibre over 1 with both degrees at most $s$. This
proves that $s$ unit pivots can be removed from the lower matrix. The
argument covers primes at which $F_{q^2}(1)$ vanishes.

For each $d>1$ dividing $q$ take $B_d=B[Y]/(\Phi_d(Y))$ and $T^q=Y$.
Eliminating $Y$ gives the quotient by $\Phi_d(T^q)$. Remove $s+1$ unit
pivots over $B_d$ as above. Upon writing each entry as its multiplication
matrix on the free $B$-module $B_d$, all invertible operations over
$B_d$ remain invertible over $B$. Multiplication by $L_{q^2}$ is a
unit throughout. The remaining sizes over $B$ are
$$
       q-1-s,\qquad \varphi(d)(q-s-1)\quad (d\mid q,\ d>1).
$$
Since $\sum_{d\mid q,\,d>1}\varphi(d)=q-1$, the original total size
$q^2-1$ drops by $q(s+1)-1$. In particular at $s=101$ this removes
$102q-1$ coordinates. All unit factors must be retained if one needs
angular components.

Taking $M=p^a$ preserves the valuation of each **group product**
truncated at $a$, since the determinant of multiplication in a monic
polynomial quotient is its resultant with that polynomial first,
and resultants are multiplicative in that argument. If all group
valuations are strictly below $a$, an odd sum is a witness for the
[full-product theorem](../../Yamamura/Research/TruncatedLogConductorProduct.lean).
A pair of odd valuations has even sum. For composite $q$ this reduction
need not recover the individual valuations within a group, but none
of their contributions to the total has been discarded.

## 7. Removing the restriction on the prime for the integral matrices

For the actual integral polynomial $A_n=L_nF_n$ one can remove the
coprimality restriction on the modulus in the **size reduction** of
§6. We no longer require the pivots to lie in the same high rows. In
fact the resulting smaller matrices can be taken over $\mathbb Z$
with determinants preserved up to sign, before selecting a prime.

### Characteristic at most the degree

Let $n=q^2$, let $p\le n$ be prime, and take any $y\ne0$ over
$\overline{\mathbb F}_p$. Write $q=p^a h$ with $p\nmid h$ and let
$p^e$ be the largest power of $p$ at most $n$. Put $t=\lfloor n/p^e\rfloor$.
Write $R$ for the rank of multiplication by $A_n$ modulo $T^q-y$.
The following bounds include inseparable fibres:
$$
 \begin{array}{ll}
 t<h & R\ge p^a\max\{h-t+1,\lceil t/2\rceil\}\ \ge q/3,\\
 t=h^2 & R\ge p^a>q^{2/3}.
 \end{array}                                                   \tag{6}
$$
These cases exhaust all possibilities, so $R\ge q^{2/3}$ for $q\ge27$.

For context, compare the small-prime Cauchy and incomplete-block
arguments of [#102](https://github.com/porarrirr/yamamura-conjecture/tree/2f0e76f9539b6564fbe1ca8ee432885fce49a3b1)
and [#169](https://github.com/porarrirr/yamamura-conjecture/tree/914f530ac340c999d648d8cb5fc61a0e3215c48f).
Here we take the entire $q$-dimensional multiplication algebra at a
fixed parent, retaining its nilpotents. Indeed, $e\ge 2a$ and
$P=p^{e-2a}$ is the largest power of $p$ at most $h^2$.
If $P=1$, then $p>h^2$ and $t=h^2$. Otherwise $P^2\ge pP>h^2$,
so $t=\lfloor h^2/P\rfloor<h$. Since $p\le q^2$, in the former
case $a>0$ and $p^a\ge p>h^2$, which implies $(p^a)^3>q^2$.

Only indices divisible by $p^e$ survive the clearing of denominators:
$$
 A_n(T)\equiv (L_n/p^e)H_t(T^{p^e}),\qquad
 H_t(X)=\sum_{j=1}^t X^j/j \pmod p .
$$
The scalar is a unit and $t<p$. Over the algebraic closure each
distinct root $x$ of $T^q-y$ contributes a factor of length $p^a$.
In this factor $T^{p^e}=x^{p^e}$, so multiplication acts by a scalar,
even when $p\mid q$. The points $x^{p^e}$ are precisely the $h$ distinct
roots of $X^h=z$ for $z=y^{p^{e-a}}$. Consequently
$$
 R=p^a\left(h-\deg\gcd(X^h-z,H_t)\right).                         \tag{7}
$$

If $t<h$, at most $t-1$ of the $h$ points are zeros because
$H_t(0)=0$. For $c=\lceil t/2\rceil$ the matrix
$(1/(1+i+j))_{0\le i,j<c}$ is nonsingular. Its entries are coefficients
of $H_t$ at exponents $1+i+j\le t<h$. By the same power averaging
as in §2, now with all exponents below $h$, the matrix is a sum of one
rank-one matrix per nonzero value. This proves both bounds in the first case.

If $t=h^2$, use the basis $X,X^2,\ldots,X^h$ modulo $X^h-z$, valid
since $z\ne0$. The coefficient vector of $H_t$ is
$$
 \left(\frac1{i+hj}\right)_{\substack{1\le i\le h\\0\le j<h}}
                  (1,z,\ldots,z^{h-1})^{\mathsf T}.
$$
The square matrix is nonsingular, so there is at least one nonzero
value. In both uses of a Cauchy matrix, distinct rows and distinct
poles are ensured by $t<p$. More explicitly, a dependence gives
a sum of simple fractions vanishing at as many distinct regular
points as there are poles. Clearing the poles leaves smaller degree,
forcing all residues to vanish. This argument is `cauchy_kernel`
in Lean. This proves (6).

### One reduction over the integers

Use a nonnegative $s$ as in §6. For $p>q^2$ the rank of multiplication
by $A_n$ is at least $s+1$ by §6. For $p\le q^2$ this follows from
(6), since the substitutions have $s+1\le q^{2/3}$ and $q\ge27$.
For the power substitution with $k\ge2$ one has $s+1\le9k^2$
and $q\ge19456k^3$. For the threshold substitution use $102^3<q^2$.

Over every prime field, passing from the full fibre at 1 to the lower
quotient by $\Psi_q$ loses at most one rank, since the quotient map
has one-dimensional kernel and intertwines multiplication. Thus the
lower integral matrix has rank at least $s$ modulo every prime. For
each upper group work over $\mathbb F_p[Y]/(\Phi_d(Y))$. Here $Y$ is
a unit. Every residue field has rank at least $s+1$ in the binomial
test, since extending a field preserves rank. As in §6 this gives an
identity block of size $s+1$ by invertible operations over the finite
ring, using both row and column operations. On restriction of scalars
we get rank at least $\varphi(d)(s+1)$ over $\mathbb F_p$. This
argument also covers $p\mid d$ and needs no splitting into distinct
roots of $\Phi_d$ in characteristic $p$.

An integer matrix of rank at least $b$ modulo every prime has its
first $b$ Smith factors equal to 1. Indeed, a zero or a prime divisor
at any of these positions would force rank below $b$ at some prime
by the divisibility chain. Removing the corresponding identity blocks
by unimodular operations therefore gives **integer** matrices of the
sizes in §6 with the same group determinants up to sign. No
coprimality condition on a testing prime remains. This is an existence
statement about the unit factors, not an efficient algorithm to
compute Smith forms. It does not force an odd valuation in the
remaining factors.

## 8. Verification boundary and reproduction

The Lean module treats the dense subspace for arbitrary linear
constraints, mixed divisibility even at overlapping poles, the
simultaneous auxiliary system with an arbitrary linear test, polynomial
elimination, the two numerical budgets and the passage from a family
of polynomial multiples in a kernel to dense rows. It also proves the
triviality of the kernel of a square Cauchy matrix. The Fourier identity,
the construction of the specific polynomial-part tests, the translation
and pole argument, the applications to the resultants and the high
rows in §6, and the rest of the integral argument in §7 are paper steps.
In particular the lower bound (1) is a proof candidate.

Run with Lean 4.36.0, the repository Mathlib pin and Python 3.12.16:

```sh
lake build Yamamura.Research.OverlappingCauchyRows
python3 Yamamura/Research/check_overlapping_cauchy_rows.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/overlap.json
```

The Python check takes every prime $p\le47$, $2\le t\le9$ dividing
$p-1$, $t\le b<p$ and every nonzero split fibre in the prime field.
It checks the nonconstant Fourier coefficients of $1+H_b$ and all
backward shifts $0\le k<u$ for each admissible single row. There
are 8,769 fibres counted with parameters, 718 zero values, 19,411
Fourier identities and 109,229 shifts. In three additional split
examples at $b=t^2$ it counts the nonzero values in each fibre above
the $t$-th roots of unity:

| $(t,p)$ | at parent 1 | at other parents |
| --- | ---: | --- |
| $(5,751)$ | 4 | 5 each |
| $(7,197)$ | 7 | 7 each |
| $(9,163)$ | 9 | one 8, seven 9 |

For the same three split examples the checker lifts all 21 parents
to the corresponding roots modulo $p^2$. It constructs each full
multiplication matrix directly from $1+H_{q^2}$, checks the high
block formula, and compares a direct determinant expansion with
unit elimination and the smaller determinant. It uses $s=(q-3)/2$
as an independent small test, outside the stated asymptotic range.
All 21 identities hold, including two matrices singular modulo $p$.
Two pivots require a row interchange.

A further test works directly with all conductors for odd integers
$q$. It forms the lower matrix by reducing the columns modulo
$\Psi_q$, removes $s$ unit pivots, and takes the product of the
compressed upper tests over the nontrivial parents. Here $s=(q-3)/2$
again, so for $q=3$ the lower matrix is unchanged. It checks each
result separately against the product over the corresponding lifted
roots, **including** the LCM scaling. The entries are residues modulo
$p^2$ for constant $1+\delta$.

| $q$ | $p$ | $\delta$ | lower | upper | valuations |
| ---: | ---: | ---: | ---: | ---: | :---: |
| 3 | 1,531 | 0 | 793350 | 1531000 | (0,1) |
| 3 | 9,649 | 0 | 3137311 | 90858406 | (0,0) |
| 5 | 751 | 0 | 94626 | 295279 | (1,0) |
| 7 | 197 | 0 | 29047 | 7269 | (0,0) |
| 9 | 163 | 0 | 1382 | 9291 | (0,1) |
| 15 | 1,801 | 0 | 3233387 | 2787941 | (0,0) |
| 5 | 151 | −88 | 19479 | 4530 | (1,1) |

The upper column combines all groups with $d>1$. The check also
compares each group separately. For $q=15$, parent orders $3,5,15$
give the conductor sets $\{9,45\},\{25,75\},\{225\}$ with respective
residues $2851868,265524,1997790$ modulo $1801^2$, and the lower
group is $\{3,5,15\}$. At $q=9$ the valuation 1 occurs at conductor
81, where the residue is $12388=163\cdot76$.

At $p=9649$ the value at 1 vanishes modulo $p$ but neither resultant
does. The last row reuses the [shifted collision](simultaneous-norm-contact.md):
both valuations are 1 and $129\cdot30$ is a square modulo 151. The
compression keeps the two odd valuations visible even though their
sum is even. The changed constant makes this a test of the reduction
only.

For (6)–(7) the check takes $q=2,\ldots,25$ and $q=33$, every prime
$p\le q^2$ and every distinct nonzero residue from $\{1,-1,2\}$.
It builds columns directly from the cleared integer coefficients and
compares row reduction with the gcd in (7). Of 3,867 tests, 3,823
have $t<h$, 75 have $p\mid q$, 89 are singular and 6 are singular
with $p\mid q$. For example $(q,p,y)=(15,3,1)$ has $h=5,t=2$ and
four nonzero values giving rank 12. No separability of the original
fibre is used.

The checks of (2) use $q=19456 k^3$ at the excluded endpoint
$r=9k^2-16k+2$ for $2\le k\le4096$ and the separate threshold
substitution. They do not construct matrices at those large degrees.
The small split examples verify identities and counts only.
