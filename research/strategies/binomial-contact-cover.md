# Cover all upper binomials from the actual lower contact algebra

Scope [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7660769349),
[refinement](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7660797097).
Extend [#849](https://github.com/porarrirr/yamamura-conjecture/pull/849)'s
singleton weighted jet and [#853](https://github.com/porarrirr/yamamura-conjecture/pull/853)'s
checked composite-ring Euclidean cuts to prime-square degrees, including the
part where the lower first jet is **not** a unit. This isn't the already
known Gram first-moment test or a bound on entire upper fibres: it detects
even **one** upper contact at any prime in the lower support.

## Exact cover and same-ideal specialization

Let $q>2$ be prime, $n=q^2$, $A=L_n F_n$, and
$W_q=\operatorname{Res}(\Phi_q,A)$. Take the part $M$ of $W_q$ supported on
$p>n$; no factorization is required (remove the full support of $L_n$
by successive gcds). For each prime factor of $M$ a lower contact exists:
some root $a$ of $\Phi_q$ has $A(a)=0$ over $\overline{\mathbb F}_p$.
Its powers $a^j$, $1\le j<q$, list **all** primitive lower parents.
An upper root $z$ of exact order $q^2$ has one of these parents, $z^q=a^j$.
Conversely each of the $q$ roots of $T^q-a^j$ has order $q^2$.
Thus each parent can be tested by one degree-$q$ reduction, not
by the degree-$q(q-1)$ integer upper norm.

On the saturated first-jet-unit part of $M$, the weighted first jets recover
the unique lower contact $a=J_X/J_1$, including the residue modulo every prime
power of this part. To get the jets, compute $U=W_q/A$ in
$\mathbb Q[X]/(\Phi_q)$, verify $U$ is integral and $UA=W_q$ in the quotient,
then $J_1=\operatorname{Tr}(U)$ and $J_X=\operatorname{Tr}(XU)$.
This follows either by differentiating the norm or by the first-order product
formula. If $p\nmid J_1$ at $p\mid W_q$, exactly one lower root is a contact
over the residue algebraic closure: the first-jet coefficient would vanish
if at least two roots vanished. Conversely a single contact gives a nonzero
jet. At that place the exact $p$-adic root value of $A$ is divisible by the
whole $p$-part of $W_q$, because the other root values are units. In the trace
of $U$ the selected summand is a unit, while all others are divisible by that
$p$-part. The ratio is therefore the selected root modulo the corresponding
prime power. The checker also verifies $\Phi_q(a)=A(a)=0$ modulo the carrier
using $a^q=1$ and invertibility of $a-1$.

Here the upper cut is a verified composite-ring Bézout identity after reduction
by $T^q-a^j$. We can pair $j,-j$: in the $j$-fibre test the product
$A(T)A(T^{-1})$. Inversion maps the inverse fibre bijectively onto this
fibre, so this loses orientation but no support information. The inverse
row vector is obtained by folding $T^{-k}=a^{-j}T^{q-k}$ for
$1\le k<q$ and evaluating the rows at $a^{-j}$. This halves the number
of gcd tests without assuming equality of upper values at inverse roots.
The separate-direction option keeps both labels.

## Higher-rank lower support, without a chosen root

On the remaining modulus (where $J_1$ is a nonunit), split the carrier
on nonunit coefficients as needed, until each leaf has a **monic**
polynomial $C$ with
$$
  C=U_0\Phi_q+V_0 A,\qquad C\mid\Phi_q,\qquad C\mid A
$$
in its residue ring. A verified identity gives the exact lower gcd
at every field reduction of that leaf, irrespective of the factorization
of the carrier. If generic half-gcd fails, guarded unit-normalized
Euclidean division either certifies the gcd or exposes a proper divisor
of the modulus. Both divisor and quotient are covered even when not
coprime. This is support classification, not a power multiplicity claim.

For every $j=1,\ldots,q-1$, form the relative norm of $A(T)$ in
$$
  \left((\mathbb Z/M)[Y]/(C(Y))\right)[T]/(T^q-Y^j).
$$
It is a polynomial $D_j(Y)$ reduced modulo $C$. A common root of
$C,D_j$ over the residue algebraic closure is equivalent to an upper
contact over a parent in the $j$-image of the actual lower roots.
Unlike comparing two rational norms independently, this keeps both the
lower anchor and the fibre equation valid at the **same** residue root.
Taking the union of all $j$ is exact for geometric common-prime support.

No root choice or inverse of a polynomial over the coefficient ring is
needed for the relative determinant. Multiplication by $T^i$ in the
binomial basis has trace zero for $1\le i<q$ and $q$ for $i=0$.
Compute the constant coefficients of powers of the folded vector by
cyclic multiplication with wrap factor $Y^j$; multiply by $q$ for the
power traces. The Newton identities then recover the determinant as the
last elementary coefficient. Each integer $1,\ldots,q$ is invertible
because only $p>n$ is kept here. These determinant identities are
polynomial identities valid over the composite coefficient ring; no
field or squarefree-modulus assumption is used.

## The coefficient step is a Cauchy product, not $q^2$ giant coefficients

Work with $F_n=A/L_n$ on this modulus. At a fixed parent $u=a^j$, the
coefficient of $T^r$ for $1\le r<q$ is
$$
  \sum_{i=0}^{q-1} \frac{u^i}{r+qi}
    = \frac{N_u(r)}{D(r)},\quad
  D(Z)=\prod_{i=0}^{q-1}(Z+qi),\qquad
  N_u(Z)=\sum_i u^i\!\!\prod_{\ell\ne i}(Z+q\ell).
$$
The denominator is a unit at every evaluation point. Build $N_u,D$
by balanced numerator/denominator merges, and evaluate them with monic
multipoint remainder trees. Batch-invert the denominator values by one
unit inverse. The constant row is $1+\sum_{k=1}^{q}u^k/(qk)$.
This uses softly linear polynomial work in $q$ for each row vector
(over the coefficient ring, with fast polynomial multiplication),
rather than $q^2$ full-size modular scalar products. It does not make
the subsequent relative Euclidean certificate cheap.

At the lower parent $u=1$, $N_1=D'$ exactly. The implementation evaluates
$D'$ and $D$ over the integers and then clears $L_n$, so computation of
the lower rows and the default modular upper rows does not require
materializing the full $q^2$-coefficient cleared polynomial. The small
dense path independently checks the row formula and the small direct
integer upper resultants. For the actual low primes $p\le n$, only those
dividing $W_q$ must be tested: the normalized residue is the short
$H_b(X^{p^e})$, and Frobenius preserves the two conductor orders.
The degree prime $q$ is a monomial unit on torsion (the leading row
reduces to $(L_n/n) X^n$).

## Exact consequences and scope

For each $q=5,7,29,41,59$, the actual two norms $W_q,W_{q^2}$ have
disjoint prime support. No upper integer norm is needed for these
certificates, except the independent tiny controls $q=5,7$.
At $q=5$, the non-singleton lower sector has modulus $31^2$,
two lower roots and no upper contact; the higher-rank test actually
runs on this sector. Below degree the only lower support in these
five examples is $11$ at $q=5$, $59$ at $q=29$, $83$ at $q=41$, and $827$ at $q=59$,
all with no upper contact. At $q=7$ no low lower support occurs.

The prime-to-$L_n$ part of the lower norm is nonsquare for each of the
five degrees. Thus each has a protected above-degree odd-valuation
prime in the full discriminant (whose squareclass is $W_qW_{q^2}$).
In the optional sieve to $10^8$, the degrees $41^2,59^2$ have no lower
prime in the eligible progression below the bound, so each has a
protected **unidentified prime above $10^8$**. [#674](https://github.com/porarrirr/yamamura-conjecture/pull/674) previously
proved separate lower and upper witnesses above the square of the degree at both
$41^2,59^2$ by different exact norm calculations; the larger lower cutoff here
and the compressed reproduction are the delta for those degrees. At $5^2,7^2,29^2$ the named primes $751,88725463,9281$
respectively have rational discriminant valuation 1, confirmed by full
stationary gcds and separate Teichmüller lifts; the residual lower part
is nonsquare after the sieve at each of those degrees as well. No
first-discovery claim is made for the named primes. The method proves absence of **cross-layer**
cancellation there; it does not exclude collisions within a single
packet, or force any private prime for an arbitrary prescribed $q$.

Synthetic controls explicitly distinguish a positive companion at $101$
from no companion at $151$ on a composite rank-two carrier. A separate
control puts the only upper contact in the inverse branch and checks
that the paired gcd sees it. The Newton determinant is independently
compared with the Leibniz formula in 18 composite-ring tests, including
prime powers and without assuming the lower coefficient algebra is reduced.
The Cauchy row calculation is separately checked in 48 modular controls.

## Replay

Python 3.12.16, python-flint 0.9.0 / libFLINT 3.6.0, SymPy 1.14.0, x86-64 Linux.

~~~sh
curl -fsSLo /tmp/bez853.py https://raw.githubusercontent.com/porarrirr/yamamura-conjecture/573c671f01daee600900452aa95878a4dbecdcf8/Yamamura/Research/check_anchor_bezout_cross_cut.py
python3 Yamamura/Research/check_binomial_contact_cover.py /tmp/bez853.py --q 5 7 29 41 59 --jobs 6 --bound 100000000
python3 -m unittest discover -s tests
python3 scripts/verify.py
~~~

Lean proves the covering by parent powers, inverse-parent rule, residue
row evaluation, diagonal shift trace, Cauchy coefficient merge, Bézout obstruction and coprime squareclass transfer. The norm,
prime-support specialization and determinant-link arguments are written
mathematics and exact external tests, not Lean endpoint proofs.
The remaining #796 obligation is still rational nonsquareness for every
prescribed strict-Q3 odd-square root in its residual sector, not more
finite coverage. A next use of the method is to derive structural
constraints on any **nontrivial** common support rather than merely
scaling an all-orientation census.
