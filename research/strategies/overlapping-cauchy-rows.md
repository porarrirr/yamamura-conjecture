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
resultants at the actual constant $c=1$.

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

Return to the actual $F_{q^2}$ with constant term 1. Put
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

## 6. Verification boundary and reproduction

The Lean module treats the dense subspace for arbitrary linear
constraints, mixed divisibility even at overlapping poles, the
simultaneous auxiliary system with an arbitrary linear test, polynomial
elimination and the two numerical budgets. The Fourier identity,
the construction of the specific polynomial-part tests, the translation
and pole argument and the application to the resultants are paper steps.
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

The checks of (2) use $q=19456 k^3$ at the excluded endpoint
$r=9k^2-16k+2$ for $2\le k\le4096$ and the separate threshold
substitution. They do not construct matrices at those large degrees.
The small split examples verify identities and counts only.
