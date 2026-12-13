# Coprime square resultants even with exact primitive transport and all first-band jets

[Issue #870](https://github.com/porarrirr/yamamura-conjecture/issues/870),
graph node `odd-prime-witness`. This is a **refutation of an auxiliary inference**,
not a counterexample to Yamamura. It combines the transfer of
[#884](https://github.com/porarrirr/yamamura-conjecture/pull/884) with
the ray-class lemma of [#887](https://github.com/porarrirr/yamamura-conjecture/pull/887).

## Theorem

Let $q\ge5$ be prime, $n=q^2$ in strict Q3, $d=n-q$,
$L=\operatorname{lcm}(1,\ldots,n)$ and $A=LF_n$ with the original
constant term 1 in $F_n$. Put $K_i=\mathbb Q(\zeta_{q^i})$ for $i=1,2$,
$A_i=A(\zeta_{q^i})$ and $R_i=N_{K_i/\mathbb Q}(A_i)$.

Take any finite set $S$ including $2,q$ and all primes $r$ for which
$n/2<r^e\le n$ for some $e\ge1$. Require $R_1,R_2$ to be units
and squares in $\mathbb Q_r$ for each $r\in S$. This is automatic at
all the required primes: at 2 use strict Q3 and
[#868 §5](../strategies/fixed-prime-pair-removal.md);
at $q$ and at the other first-band primes the reduction is a unit
times a monomial, with resultant a nonzero square since both cyclotomic
degrees are even and the product of primitive roots is 1.
For any positive precisions $a_r$, there is $B\in\mathbb Z[X]$ of degree $n$
with the following simultaneous properties:

1. $B_0=L$, $B_n=L/n$ and $B\equiv A\bmod\prod_{r\in S}r^{a_r}$ coefficientwise.
2. The **exact** primitive transfer holds for every $x$ of order $q$:
   $$
   n(q-1)B(x)=nL+\sum_{y\text{ of order }q^2} K(x,y)B(y),\quad
   K(x,y)=\sum_{s=0}^{q-1}(s-(d+s)y^q)(x/y)^s.
   $$
3. The two positive integer resultants $N_{K_i/\mathbb Q}B(\zeta_{q^i})$
   are **coprime squares**. The lower one can be confined to two arbitrarily
   large rational primes, each of norm valuation two. In particular even the raw gcd
   is 1, so the overlap after [internal removal](../strategies/fixed-prime-pair-removal.md)
   is 1.
4. The two faithful split-depth columns of
   [#885](https://github.com/porarrirr/yamamura-conjecture/pull/885) have rank two.
   Indeed enlarge the requested $q$-precision to at least 3. The proof there
   that annihilation of the two columns forces both group-ring coefficients
   to vanish at the selected prime above $q$ uses only these actual
   $q$-adic jets, one first-band reduction and the unit argument. Alternatively
   the construction below exhibits two private nonzero faithful rows.

The construction can force $B\ne A$. It does **not** preserve the transfer at
$x=1$, the whole collection of omitted-parent identities in #884, or
the derivative $B'=L\Phi_q\Phi_{q^2}$. It concerns resultants against
the **fixed** cyclotomic polynomials, not a claim about the discriminant of $B$.

## Integral transfer

For $H\in\mathcal O_{K_2}$ use the power-basis representative
$H(X)=\sum_{j=0}^{d-1}H_jX^j$. Put $z=\zeta_q$ and define
$$
 U(H)=(q-1)H(z)+\sum_{s=1}^{q-1}sH_s z^s,\qquad
 T(H)=\frac{L+U(H)}{q-1}.
$$
Thus $U$ is integral linear. The interpolation calculation of #884 for
degree $<d$ gives $nU(H)=\sum_y K(z,y)H(y)$:
$nH(z)=q\sum_y(1-y^q)H(y)/(1-z/y)$ by Lagrange interpolation and
$nH_s=\sum_y(1-y^q)y^{-s}H(y)$ for $s<q$ by orthogonality.
We have $A_1=T(A_2)$ by #884 or by the coefficient calculation below.

Whenever $d\mid sH_s$ for $1\le s<q$, set
$$
 b_d=L+L/n-H_0,\qquad b_{d+s}=b_d+(sH_s-L)/d\quad(1\le s<q).
$$
Here $d\mid L$ since $d\le n$. Define
$$
 B(X)=H(X)+\Phi_{q^2}(X)\sum_{s=0}^{q-1} b_{d+s}X^s
          +(L/n)(X^n-1).
$$
This has the prescribed endpoints, evaluates to $H$ above and to $T(H)$
below, since $\sum_{s=1}^{q-1}z^s=-1$. The same recipe gives $A$ from
$A_2$: its reduced coefficients at $s>0$, $s<q$ are
$L/s-L/(d+s)$ and its coefficient at $d$ is $L/d$.
Consequently $H\equiv A_2\bmod r^{a_r+v_r(d)}$ on $S$ suffices to match
the required coefficient jets there and give local integrality there.
At primes of $d$ outside $S$, congruence to 1 at precision $v_r(d)$ suffices
for integrality.

## A norm-square family with full-rank transfer

Write $F=K_2^+$. Let $S_0$ consist of $S$ and all primes at most $n$.
For $r\in S_0$ choose precision
$b_r\ge 3+v_r(d)+a_r$ (put $a_r=0$ outside $S$).
By the ray-class lemma of #887 choose an integral nonzero $\xi\in K_2$
of square norm, congruent to $A_2$ at the chosen precisions on $S$ and
to 1 on $S_0\setminus S$. In detail, choose a CRT lift of these unit
targets. Its norm is 1 modulo 8 and a nonzero square modulo every odd
prime of the modulus other than $q$. For a generator $\sigma$ of
the cyclotomic Galois group, the principal ideal class in the ray group
lies in $(1+\sigma)C+2C$. Choosing degree-one primes in the two classes
gives a generator with ideal $J\sigma(J)H'^2$, with distinct arbitrarily
large underlying primes, in the prescribed congruence classes. This is
#887 with **no** prescribed singleton factor. We use the same lemma below.

Choose $X\in\mathcal O_{K_2}$ congruent to 1 at these precisions, so that
with $Y=\xi X^2$ the rational linear map
$$
 V:F\to K_1,\qquad w\mapsto U(Yw)
$$
is onto. To prove existence, pass to the algebraic closure and index the
$d$ coordinates of $K_2$ by primitive roots $y$. The columns of $U$ are
$(K(x,y)/n)_x$ over the $q-1$ primitive lower roots. A nonzero linear
combination of its rows, multiplied by $y^{q-1}$, is a nonzero polynomial
in $y$ of degree $\le2q-1$. Indeed its coefficients at degrees $2q-1-s$
are $-(d+s)\sum_x c_x x^s/n$ for $0\le s<q$, and these do not all
vanish by the Vandermonde identity. Thus at least $q^2-3q+1>2(q-2)$
columns survive any such row combination. Greedily choose $q-1$ independent
columns from distinct inverse pairs: after choosing $k\le q-2$, a row
functional killing the chosen columns but not identically zero has a
surviving column outside the $2k$ barred positions.

Each column of $V$ is the sum of the two columns of $U$ from an inverse
pair, weighted respectively by $\xi(y)X(y)^2$ and
$\xi(y^{-1})X(y^{-1})^2$. The minor from the selected pairs is not the
zero polynomial: its monomial choosing exactly the selected orientation
from each pair has nonzero coefficient. The $X(y)$ are independent
coordinates after base change. The CRT class of $X$ is a full-rank lattice
coset, hence Zariski dense. This proves existence. For all integral
$w\in F$, the norm of $Yw$ in $K_2$ is a square.

## Lattice correction and disjoint supports

Choose $J_0>0$ with $J_0\mathcal O_{K_1}\subset V(\mathcal O_F)$
by full rank, and take a nonzero $v\in\mathcal O_F\cap\ker V$
since $d/2>q-1$. Enlarge the set of local constraints to
$S_1=S_0\cup\{r:r\mid J_0\}$. Put $b_r=1$ at the added primes,
and $M=\prod_{r\in S_1} r^{b_r}$. Choose a rational integer $w_0$
congruent to 1 at the indicated precisions on $S_0$ and to 0 on
$S_1\setminus S_0$.

The rationally defined local target $T(Yw_0)$ is integral and its norm
a unit square at every prime of $S_1$:

* on $S$, it is congruent to $A_1$ to precision at least 3;
* on $S_0\setminus S$, it is congruent to $1+L/(q-1)$, a rational
  unit there: each prime $r\le n$ divides $L/(q-1)$ since, when
  $r\mid q-1$, $r^{v_r(q-1)+1}\le(q-1)r\le q^2$;
* on $S_1\setminus S_0$, it reduces to $L/(q-1)$, a unit since $r>n$.

Apply the same ray lemma in $K_1$ to choose $B_1$ matching these
targets modulo $MJ_0$ with ideal $J'\sigma_1(J')H''^2$. Choose the
two underlying primes arbitrarily large, avoiding all divisors of
$M J_0 N_{K_2/\mathbb Q}(Yv)$, and larger than both original resultants.
This is allowed since $Y,v$ are already fixed and nonzero.
Then $(q-1)B_1-L-V(w_0)\in MJ_0\mathcal O_{K_1}$, so for some
$u\in\mathcal O_F$ we have
$$
 (q-1)B_1-L=V(w_0+Mu).
$$
Vary $w=w_0+Mu+Mt v$ by a rational integer $t$. At either prime below
$J',H''$ each residue field coordinate of $w$ excludes at most one
residue for $t$ since $Mv$ is a unit. There are at most $d$ such
coordinates and the primes exceed $n$. CRT therefore permits $t$ with
$Yw$ a unit at both primes. Taking $H=Yw$ now proves the two claims
on norms, the exact transfer, integrality and the required congruences.

For a direct check of rank two, the lower auxiliary square prime gives one
nonzero faithful row on its own. The upper auxiliary square prime of
$\xi$, chosen split at level $q^2$, also does so if $X$ is a unit there,
which can be added at the initial CRT step. The factor $w\in F$ contributes
equal depths at conjugate primes, so contributes zero on all faithful
rows, also after the relative norm. These two rows are private by the
support separation and the fact that lower primes avoid all divisors of
$N(Y)$. This is a paper proof; the field and ray arguments are not Lean claims.
