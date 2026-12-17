# Dilates of a truncated logarithm and the order in the lower conductor

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) ·
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) ·
[Lean](../../Yamamura/Research/DilatedHarmonicRoots.lean) ·
[controls](../../Yamamura/Research/check_dilated_harmonic_roots.py)

## 1. Statements and scope

Let $K$ be an algebraic closure of $\mathbb F_p$, $1\le j<p$ and
$H_j(X)=\sum_{i=1}^j X^i/i$. For every $\alpha\in K\setminus\{0,1\}$
and every pair $u,v\in K$, the number of distinct **nonzero geometric**
solutions of
$$
 H_j(x)=u,\qquad H_j(\alpha x)=v
$$
is at most $5j^{7/8}$. The exponent is uniform in the characteristic and
does not require $j=p-1$.

For $d>1$ let $R_d(n)=\operatorname{Res}(\Phi_d,L_n F_n)$, where
$L_n=\operatorname{lcm}(1,\ldots,n)$ and $F_n=1+H_n$ over the rationals.
If $p\le n$, $p\nmid d$, and $p\mid R_d(n)$, put
$p^a\le n<p^{a+1}$ and $j=\lfloor n/p^a\rfloor$. Then
$$
 f=\operatorname{ord}_d(p)\quad\Longrightarrow\quad
 f^{16}\le 6^8 d^8 j^7.                                      \tag{1}
$$
In particular at a prime root $q$, **every** prime $p\le q^2$ dividing
the lower resultant $R_q(q^2)$ satisfies
$$
 \operatorname{ord}_q(p)^{16}<6^8 q^{15}.                     \tag{2}
$$
This bound applies even for positive even valuation. It excludes large
orders without testing the upper resultant. Section 5 applies it to
common odd valuations and to prescribed composite roots $bq$.
Section 6 improves the exponent $15/16$ of (2) to $8/9+\rho$ for
any fixed $\rho>0$ by simultaneous substitution of several powers.

These are unconditional paper arguments. Lean verifies the parameter
inequalities, the conversion to the exponent, the ratio count and the
implication from the uniform intersection bound to the orbit bound.
The two-logarithm argument and the application to integer resultants
remain to be formalized.

The auxiliary-polynomial method is related to the finite logarithm
argument surveyed by [Chen, Kayal and Wigderson, §8.4](https://www.math.ias.edu/~avi/PUBLICATIONS/ChenKaWi2011.pdf)
and to [#266](https://github.com/porarrirr/yamamura-conjecture/blob/cb33e94649080a96576aff15d2fa644b58894d63/research/strategies/stepanov-global-critical-orbit-capacity.md)
and [#434](https://github.com/porarrirr/yamamura-conjecture/blob/36ba60ccf9d7688add9ea6058c16217d8f4b5672/research/strategies/triangular-stepanov-global-cut.md).
Those estimates fix the high power $x^j$ together with one polynomial
value. Here $x^j$ is **free** and we use the two functions at $x$ and
$\alpha x$. The derivatives of the two formal logarithms have
different poles. This gives the nonvanishing argument below.

## 2. Independence of the truncated series

Let $A\ge1$, $0\le C<p$ and $T=(C+1)(C+2)/2$. If
$$
        TA+T(T-1)/2\le j,                                    \tag{3}
$$
the substitution
$$
 G(X,Y,W)\longmapsto G(X,H_j(X),H_j(\alpha X))\bmod X^j
$$
is injective on polynomials of $X$-degree $<A$ and total $(Y,W)$-degree
$\le C$.

**Proof.** Denote evaluation before reduction by $E$ and put
$$
 \lambda=(1-X)(1-\alpha X),\qquad
 \nabla=\lambda\partial_X+(1-\alpha X)\partial_Y+
                        \alpha(1-X)\partial_W .
$$
The identity $(1-X)H'_j(X)=1-X^j$ and its dilate give
$E(\nabla G)\equiv\lambda (EG)'\pmod {X^j}$.
If $EG$ vanishes to order at least $j$, then $E(\nabla^iG)$ vanishes
to order at least $j-i$ for $0\le i< T$ by induction.

Suppose $G\ne0$. Over $K(X)$ take the first $r$ independent consecutive
rows $G,\nabla G,\ldots,\nabla^{r-1}G$, stopping just before the first
dependence. We use the $T$ monomials of total degree at most $C$ as
coordinates. Thus $1\le r\le T$. The row span is stable under $\nabla$
by the product rule, including for rational coefficients. Row $i$,
numbering from zero, has polynomial coefficients of degree $\le A-1+i$.
Every maximal minor therefore has degree at most
$$
        M=r(A-1)+r(r-1)/2,\qquad M+r\le j<p.
$$

Order columns by decreasing total degree with any fixed order for ties.
Reduce the row matrix to reduced row echelon form over $K(X)$. The
last nonzero row $P$ has a leading 1 in the rightmost pivot column.
All its coefficients are ratios of maximal minors with a common
nonzero denominator $\Delta$, the determinant in the pivot columns.
Indeed, left multiply by the inverse of that pivot matrix.
The leading 1 differentiates to zero and partial derivatives in $Y,W$
strictly lower total degree. Thus $\nabla P$ is supported strictly
to the right of the last pivot. As it belongs to the row span,
$\nabla P=0$.

Write $P_s$ for the highest homogeneous part in $Y,W$. Its coefficients
have derivative zero, hence they are constants in $K$. To see the last
step in characteristic $p$, reduce each rational coefficient to coprime
numerator and denominator, both of degree $\le M<p$. If its derivative
vanishes, the numerator divides its derivative and likewise for the
denominator, forcing constants. If $s>0$, the degree $s-1$ equation is
$$
 \partial_X P_{s-1}
 =-\frac{\partial_Y P_s}{1-X}
  -\frac{\alpha\,\partial_W P_s}{1-\alpha X}.
$$
A rational derivative has zero residue at every finite pole, by
differentiating its Laurent series. The distinct poles $1$ and
$\alpha^{-1}$ force both partial derivatives of $P_s$ to vanish.
This contradicts $0<s\le C<p$. Hence $P=1$ by its normalization.

It follows that $\Delta$ is a polynomial linear combination of the
original rows, by the adjugate formula. Applying $E$ would make this
nonzero polynomial of degree $\le M$ vanish to order at least
$j-r+1>M$, a contradiction. This proves (3).

## 3. Common roots of two dilates

If $j<4\cdot3^8$, the bound follows from $j<5j^{7/8}$. Otherwise take
$h\ge3$ with $4h^8\le j<4(h+1)^8$ and choose
$$
       A=D=h^3,\qquad B=h^2,\qquad C=2h^2,\qquad
       T=(2h^2+1)(h^2+1).
$$
These satisfy (3), $C,D<p$ and
$$
 6DAB+3D^2(A+2B)+4D^3 < 6ABT.                               \tag{4}
$$
The inequalities (3) and (4) for these parameters are the Lean
declaration **parameters**.

Use a polynomial $P(X,Z,Y,W)$ of degrees $<A$ in $X$, $<B$ in $Z$,
and total degree $\le C$ in $Y,W$. The $ABT$ coefficients are free.
Substitute $Z=X^j$, $Y=H_j(X)$, $W=H_j(\alpha X)$, writing $\Psi$ for
the resulting polynomial. This substitution is injective. For a nonzero
$P$ divide by its lowest occurring power of $Z$ first, then reduce the
substitution modulo $X^j$ and apply §2 to the constant coefficient in $Z$.

The operator
$$
 \mathcal D=X\lambda\partial_X+j Z\lambda\partial_Z
   +X(1-\alpha X)(1-Z)\partial_Y
   +\alpha X(1-X)(1-\alpha^j Z)\partial_W
$$
becomes $X\lambda\,d/dX$ after substitution, exactly. It raises the
$X$-degree by at most 2 and the $Z$-degree by at most 1. Require the
polynomials $(\mathcal D^iP)(X,Z,u,v)$ to vanish identically for
$0\le i<D$. The number of homogeneous linear equations is at most
$$
 \sum_{i=0}^{D-1}(A+2i)(B+i)
 \le DAB+D^2(A+2B)/2+2D^3/3 < ABT .
$$
Choose a nonzero solution. By injectivity $\Psi$ is nonzero.
Away from $0,1,\alpha^{-1}$ each common root has multiplicity at least
$D$ in $\Psi$. Indeed the first $D$ iterates vanish there, so ordinary
derivatives of orders below $D$ vanish by triangularity and $D<p$.
The degree of $\Psi$ is at most $A-1+j(B-1+C)$, so the number $L$ of
distinct nonzero common roots is at most
$$
 2+\frac{A-1+j(B-1+C)}D\le 3+3j/h .
$$
Now $L^8\le5^8 j^7$ by **intersection_exponent**. Concretely,
$24h\le j$ gives $8hL\le25j$ and $5^8j\le(8h)^8$ follows from
$j<4(h+1)^8$ and $h\ge3$.

## 4. Passing to one orbit

Let $S$ consist of $s$ distinct $d$-th roots of unity in one fiber of
$H_j$. For each ratio $\alpha\ne1$ in this group, there are at most
$L=\lfloor5j^{7/8}\rfloor$ choices of $x\in S$ with $\alpha x\in S$.
The ratio of an ordered pair of different elements has at most $d-1$
possibilities. Hence
$$
 s(s-1)\le (d-1)L,\qquad s^2\le d(L+1)\le 6d j^{7/8}.
$$
Lean's **ratio_bound** and **orbit_bound** prove the combinatorial
implication over an arbitrary field given the bound for each ratio.

If $p\le n$ divides the integer resultant $R_d(n)$, then $\Phi_d$ and
$L_n F_n$ have a common root modulo $p$. The degree drop of the second
polynomial is harmless by monicity of $\Phi_d$. In characteristic $p$
the latter polynomial is a unit times $H_j(X)^{p^a}$ because only
indices divisible by $p^a$ survive. When $p\nmid d$ the common root has
order $d$ and its Frobenius orbit has $f=\operatorname{ord}_d(p)$
distinct members, all zeros of $H_j$. This gives (1).
For $n=q^2$ and $d=q$, the prime $p=q$ has $j=1$ and cannot divide the
resultant. Otherwise $j<q$, since $j<p$ for $p<q$ and $q^2/p<q$ for
$p>q$. This proves (2).

## 5. Restrictions on actual cancellation

**Prime root.** Let $u$ be the odd part of $q-1$. The number of primes
$p\le q^2$ of odd valuation in **both** $R_q(q^2)$ and $R_{q^2}(q^2)$
is at most
$$
 \sum_{\substack{f\mid u,\ f>1\\ f^{16}<6^8 q^{15}}}\varphi(f).       \tag{5}
$$
Indeed, if $p$ divides the upper product, the order modulo $q^2$ is at
most $j-1<q$ by the degree of $H_j/X$. It must then equal the order $f$
modulo $q$, since the reduction of unit groups has kernel of size $q$.
The valuation is a multiple of the order. For example, filter the
$p$-primary part of the cokernel of multiplication by $L_n F_n$ on
$\mathbb Z[X]/(\Phi_{q^2})$ by powers of $p$. The sum of the dimensions
of the quotients over $\mathbb F_p$ is the valuation of the determinant.
Each simple constituent has dimension $f$, the degree of any irreducible
factor of $\Phi_{q^2}\bmod p$. Thus $f$ is odd. Order 1 would give
$p\equiv1\bmod q^2$, impossible. Each other order has $\varphi(f)$
classes in the cyclic unit group modulo $q^2$, each containing at most
one such $p$. Now apply (2) to the lower product.

If $q-1$ has a prime divisor $r$ with $r^{16}\ge6^8 q^{15}$, (5)
is at most $u/r-1$ for odd $r$, since $r^2>q-1$ and the remaining
orders divide $u/r$. For $u=r$ it is zero. For example, this covers
$q=4r+1$ with both $q,r$ prime and $q$ sufficiently large. The elementary
constraint $2f\le j-1$ from the two disjoint orbits, as in
[#301](https://github.com/porarrirr/yamamura-conjecture/blob/102d19ef57d464186310fd00a8da1150d7f49df1/research/strategies/prime-square-lifted-support-budget.md),
does not on its own exclude $f=(q-1)/4$ by $j<q$.
The safe-prime case $q=2r+1$ was already settled for these small common
primes in [#308](https://github.com/porarrirr/yamamura-conjecture/pull/308).
For general $q$ the uniform upper-layer bounds in
[#970](https://github.com/porarrirr/yamamura-conjecture/pull/970) can be
stronger than (5). We make no assertion of infinitude of any family
defined by the shape of $q-1$.

**Composite root.** In the notation of
[#980, (2)](https://github.com/porarrirr/yamamura-conjecture/blob/b09c40e6a302397c0f37b53483b5ba50bac5db0f/research/strategies/mixed-cofactor-cut.md),
the remaining shared primes through the degree have $m<p\le m^2$,
$f=\operatorname{ord}_q(p)$ and $j<bq^\epsilon f$. They divide a
resultant of conductor $qe$ with $e\mid b^2$. Since $p>m$, $p\nmid qe$.
Using (1) at this conductor and $f\mid\operatorname{ord}_{qe}(p)$ yields
$$
 f^9\le6^8 b^{23}q^{8+7\epsilon}.
$$
For any fixed odd $b\ge3$ and $\eta>0$, the two arguments therefore
confine the shared weight through $m^2$ up to $o(m)$ to orders
$$
                 q^{1/2-\eta}< f < q^{8/9+\eta}.
$$
Take $\epsilon>0$ sufficiently small compared to $\eta$ to absorb the
fixed constants. For instance if the odd part of $q-1$ is prime and
comparable to $q$, there are no such orders for sufficiently large $q$.
The estimate on the discarded weight does not need a hypothesis on
zeros of L-functions. To conclude that a square discriminant would force
weight at least $(c\log3-o(1))m$ above the degree in this example, one
must still supply the band tests at height $3^{\lfloor cm\rfloor}$
from #980.

Even complete exclusion of small shared primes leaves the possibility
of cancellation above the degree. The prime-root case also permits both
products to be squares individually. The first open goal is to handle
these possibilities at a specified residual root.

## 6. Stronger order bounds from several powers in the same orbit

The explicit constants in §§1–5 are convenient for a specified root.
For the exponent alone we can do better. In the setting of (1), for
every $\rho>0$ we have
$$
                  f\ll_\rho d^{5/9+\rho} j^{1/3}.             \tag{6}
$$
In particular **$f\ll_\rho q^{8/9+\rho}$** at the lower conductor of
a prime root. For fixed $b$ the upper endpoint of the interval in §5
for the composite root can be replaced by **$q^{5/6+\eta}$**.
This section is a paper proof. It does not use the two-dilate estimate
as a black box.

### Choosing small exponents

Fix $k\ge2$, put $\gamma=(k-1)/(4k)$ and
$M=\lceil 2k\tau(d)d/f\rceil$. We will prove
$$
             f\ll_k M^{1+\gamma} j^{1-\gamma}.               \tag{7}
$$
If $j/M$ is bounded by a sufficiently large constant depending only
on $k$, this follows from $f\le j-1$. Otherwise $M<j<p$. By
inclusion-exclusion at least $M\varphi(d)/d-\tau(d)$ integers in
$[1,M]$ are units modulo $d$. This is at least $k\varphi(d)/f$ since
$\varphi(d)/f\ge1$. There are $\varphi(d)/f$ cosets of the subgroup
generated by $p$ modulo $d$. Choose $k$ distinct positive integers
$a_i\le M$ in one coset. Take $v$ inverse to $a_1$ modulo $d$.
For a root $\zeta$ of order $d$ of $H_j$ supplied in §4, all $f$
distinct points $x=\zeta^{v p^r}$, $0\le r<f$, satisfy
$$
                   H_j(x^{a_i})=0\quad(1\le i\le k).
$$
Indeed $v a_i$ is a power of $p$ modulo $d$. Every $x^{a_i}$ has
order $d$, so none of these points is zero or a pole below.

### Independence with overlapping poles

Write $Y=(Y_1,\ldots,Y_k)$, $P_i(X)=H_j(X^{a_i})$,
$\lambda=\prod_i(1-X^{a_i})$, $R=\sum_i a_i\le k M$ and
$T=\binom{C+k}k$. On polynomials of $X$-degree $<A$ and total
$Y$-degree at most $C<p$ the substitution $Y_i=P_i(X)$ is injective
modulo $X^j$ provided
$$
           T(A-1)+R\,T(T-1)/2 < j.                           \tag{8}
$$
To prove this, replace the operator in §2 by
$$
 \nabla=X\lambda\partial_X+
           \sum_i a_i X^{a_i}\frac{\lambda}{1-X^{a_i}}\partial_{Y_i}.
$$
After evaluation it agrees with $X\lambda\,d/dX$ modulo $X^j$ since
the omitted factors are $1-X^{a_i j}$. Unlike an ordinary derivative,
$X\,d/dX$ preserves divisibility by $X^j$. All the evaluated rows
therefore still vanish modulo $X^j$ if the first row does. Each application
increases the coefficient degree by at most $R$, giving the minor bound
in (8). The row reduction in §2 again produces a horizontal polynomial
whose top homogeneous coefficients are constants since all the minors
have degree below $p$.

For a positive top degree $s$, the next equation, after dividing by
$X\lambda$, involves the rational functions
$$
                     \frac{a_i X^{a_i-1}}{1-X^{a_i}}.
$$
In a nonzero combination with constant coefficients, take the largest
exponent with nonzero coefficient. At a primitive root of unity of this
order its term has residue $-1$ before multiplication by that coefficient,
and all smaller exponents are regular. This uses $a_i<p$. Thus a
rational derivative cannot equal such a combination. Apply this
coefficient by coefficient to the partial derivatives of the top part.
They must all vanish, impossible for $0<s\le C<p$. The horizontal
polynomial is again 1, contradicting (8) by the adjugate argument.
This proves the needed independence even when some $a_i$ divide others.

### Vanishing and optimization

Adjoin $Z=X^j$ as in §3. In the operator just used, add
$jZ\lambda\partial_Z$ and multiply the coefficient of each
$\partial_{Y_i}$ by $1-Z^{a_i}$. This gives the exact derivative
operator after evaluation. The degrees in $X,Z$ increase by at most
$R,M$ respectively. A polynomial of degrees $<A,<B$ in $X,Z$
and total $Y$-degree at most $C$ has $ABT$ coefficients. Vanishing of
the first $D$ iterates at $Y=0$ as polynomials in $X,Z$ requires at most
$D(A+RD)(B+MD)$ equations.

Take small positive constants $\delta,\kappa$ depending only on $k$,
and use
$$
 C=\left\lfloor \kappa(j/M)^{1/(2k)}\right\rfloor,\quad
 D=\left\lfloor\delta C^{(k+1)/2}\right\rfloor,\quad
 A=MD,\qquad B=MC.
$$
By increasing the original cutoff on $j/M$, we have $C\le D<p$.
Choose $2(k+1)\delta^2<1/k!$. Then
$$
 D(A+RD)(B+MD)\le 2(k+1)M^2 D^3
                  < M^2DC^{k+1}/k!\le ABT.
$$
The left side of (8) is $O_k(M C^{2k})$, since
$T=O_k(C^k)$ and $D\le C^k$. Thus a sufficiently small $\kappa$
ensures (8). Substitution is injective by the lowest power of $Z$
argument. Each of the $f$ points has multiplicity at least $D$
in the nonzero substituted polynomial. Hence
$$
 f\le \frac{A-1+j(B-1+MC)}{D}
   \ll_k Mj C^{-(k-1)/2}
   \ll_k M^{1+\gamma}j^{1-\gamma},
$$
proving (7). In particular
$$
 f^{2+\gamma}\ll_k (\tau(d)d)^{1+\gamma}j^{1-\gamma}.
$$
As $k$ increases the exponents of $d,j$ after taking the root tend
to $5/9,1/3$ respectively. To justify (6) with exactly the displayed
power of $j$, first discard $j\ge d^{4/3}$ by $f\le d$. Otherwise
absorb the excess power of $j$ into $d^\rho$ by choosing $k$ large
but fixed, and use $\tau(d)=d^{o(1)}$.

At a prime root apply $j<q$. In the composite case of §5 apply (6)
to $d=qe$ and the full orbit order there, which is at least
$f=\operatorname{ord}_q(p)$. Now $e\le b^2$ and $j<bq^\epsilon f$ give
$f^{2/3}\ll_{b,\rho} q^{5/9+\rho+\epsilon/3}$. Choosing $\rho,\epsilon$
sufficiently small proves the claimed endpoint.

## 7. Checks

Run with Lean 4.36.0 and the pinned Mathlib, CPython 3.12.16 and
SymPy 1.14.0.

~~~sh
python3 Yamamura/Research/check_dilated_harmonic_roots.py
lake build Yamamura.Research.DilatedHarmonicRoots
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/dilate-audit.json
~~~

* At $p=17,47,97,193,257$, use $\alpha=2,3,-1,(p-1)/2,(p+1)/2$,
  $C=1,\ldots,4$, $A=1,2,5$ and $j$ equal to the left side of (3)
  when below $p$. All 205 coefficient matrices modulo $X^j$ have
  column rank $AT$ when monomials index the columns.
* For (8) use the exponent lists $(1,2),(2,3),(2,4),(1,2,3),(2,3,5)$,
  $(2,4,8),(1,3,4,6)$ with $C,A$ independently 1 or 2. Take $j$ one
  above the left side of (8) and $p$ the next prime after $j$. All 28
  matrices have full rank. The largest length is 1,486.
* For every odd prime $p<61$, every $1\le j<p$ and every
  $\alpha\in\mathbb F_p\setminus\{0,1\}$, count the nonzero geometric
  common roots at $u=v=0$ by the degree of the gcd after removing repeated
  factors. The degrees are below $p$. Among 15,470 cases, 473 are
  nonempty, 26 include a root outside the base field, and the maximum
  count is 8, attained at $(p,j,\alpha)=(59,58,55)$. At these small
  lengths the trivial degree bound is already stronger than $5j^{7/8}$.
* The integer check uses $q=11\,031\,521\,092\,850\,429$ and
  $r=2\,757\,880\,273\,212\,607$. Both are prime below $2^{64}$
  (within the deterministic range of the primality routine), $q=4r+1$,
  $q^2$ lies in the third dyadic quarter, $2r<q-1$, and
  $r^{16}>6^8q^{15}$. This checks the numerical hypotheses for the
  empty sum in (5). No test of residual membership is needed or claimed.
