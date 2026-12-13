# Two independent first-band constraints on actual collision orientations

[Issue #870](https://github.com/porarrirr/yamamura-conjecture/issues/870).
This is a paper argument, not a Lean result. It uses #301's log tent,
#477's restriction to split primes, #789/#790's quadratic descent
and dyadic calculations, and #889's orientation idea. The quantitative
claim requires explicit GRH assumptions described below. In particular
the two estimates in #252 alone are **not** asserted to imply it.

Let $q>50\,000\,000$ be prime, $n=q^2$ in strict Q3, and suppose
$$
                   q\equiv3\bmod4\quad\text{or}\quad q\equiv17\bmod24.
$$
Set $\Delta=(-1)^{(q-1)/2}q$, $E=\mathbf Q(\sqrt\Delta)$,
$A=L_nF_n$, and
$$
 a=N_{\mathbf Q(\zeta_q)/E}A(\zeta_q),\qquad
 b=N_{\mathbf Q(\zeta_{q^2})/E}A(\zeta_{q^2}),\qquad
 R=N_{E/\mathbf Q}a,\quad S=N_{E/\mathbf Q}b.
$$
In the remainder suppose $RS$ is square. This is the hypothetical
failure of a full-product odd witness, not the stronger assertion
that both layers are squares. No Band-2 witness is assumed.

## The three disjoint squarefree supports

At a split rational prime, write the two valuation parities of each
of $a,b$ as a row. Their row sums coincide modulo 2. Define three
pairwise coprime squarefree products:
* $U$ multiplies the split primes where both rows have odd sum and
  the two odd coordinates are **opposite**.
* $V$ multiplies those with odd sum and the **same** odd coordinate.
* $I$ multiplies split primes with even sums but distinct rows,
  and inert primes with $v_{\mathfrak p}(a)+v_{\mathfrak p}(b)$ odd
  at their unique place. Thus an $I$-prime is invisible in rational
  parity on both layers. It need not be absent from either layer.

Write $C_0=ab,\ C_1=a\bar b$, with the bar the nonidentity automorphism
of $E$ (not complex conjugation in the real case). Let $c_i$ be the
squarefree part of the positive rational content of $C_i$, i.e. the
gcd of its coordinates in an integral basis, up to a square.
Then **unconditionally** under the square hypothesis
$$
       \operatorname{sf}(R)=\operatorname{sf}(S)=UV,\qquad
                       c_0=IU,\qquad c_1=IV.
$$
Indeed the content valuation is the minimum of the two split
valuations, which have the same parity for $C_i$, or the unique
inert valuation. The displayed table follows by switching the
coordinates of $b$. Neither $2$ nor $q$ contributes by the actual
unit monomial reductions.

The quantitative conclusion, under the Dirichlet GRHs below, is
$$
 \boxed{\qquad \log I+\min(\log U,\log V)
           >0.14608q-\log q-4.\qquad}                     \tag{1}
$$
In particular a single fixed orientation of *all* odd rational
collisions forces this much log mass entirely within $I$, regardless
of how many primes collide. This also applies when $UV=1$.
Alternatively if $\log I\le\beta q$ for fixed $\beta<0.14608$, **each**
orientation must have log mass at least $(0.14608-\beta-o(1))q$
*above the degree*, by the $o(q)$ below-degree bound in
[#301 §1](https://github.com/porarrirr/yamamura-conjecture/pull/301).
Thus small internally cancelling support requires at least two
different above-degree odd rational collisions with different labels.
This does not presume a factorwise nonsquare test.

## The two actual rational characters

Because $N(C_i)=RS$ is square, write
$$
       C_i=r_i w_i^2,\qquad r_i=\epsilon_i c_i,\qquad
       \epsilon_i\in\{1,-1\},\quad w_i\in\mathcal O_E .
$$
For a direct proof take $B=\sqrt{RS}$. One of the identities
$C_i(\operatorname{Tr} C_i\pm2B)=(C_i\pm B)^2$ has nonzero trace
factor. Remove rational squares and then any factor $q$ by
multiplication by $\Delta$, a square in $E$. Away from $q$ every
ramification index is one, so the valuation parities of the remaining
signed squarefree scalar are precisely the content parities. At $q$
the stationary weights are units. This proves the formula, including
integrality of $w_i$ by valuations.

* **Imaginary case.** Both choices give $C_i\equiv-1\bmod4$.
  Indeed for $M$ the greatest power of 2 below $n$, putting
  $z=x^{M/2}$ at each stationary root gives
  $MF_n(x)\equiv z^2(1+2(z+z^{-1}))\bmod4$.
  Inversion interchanges the quadratic cosets, so either selected
  half contributes the same full primitive sum of $z+z^{-1}$
  over inverse pairs: $-1$ at conductor $q$, zero at $q^2$.
  The odd scalar $L_n/M$ has even total exponent and the product
  of the monomial terms is 1 (there is no nontrivial $q$-power
  root of unity in $E$). Now $\mathcal O_E/2$ is reduced, so
  $w_i\equiv1\bmod2$ and $r_i\equiv-1\bmod4$. Modulo the
  unique prime over $q$, each chosen half gives the corresponding
  power of $L_n/n$, with total exponent $(n-1)/2$ even.
  Hence $(r_i/q)=1$, and $c_i=1$ would force $r_i=-1$, impossible.
  Equivalently $(q/c_i)=-1$ by reciprocity, for **both** $i$.
* **Real case.** Both $C_i$ are totally positive by inverse pairing,
  hence $r_i=c_i$. At either embedding above 2, $C_i\equiv5\bmod8$.
  To recall the calculation of
  [#790](https://github.com/porarrirr/yamamura-conjecture/pull/790),
  put $z=x^{M/4}$. In strict Q3 the reciprocal pair contributes
  $1+4(z^3+z^{-3}+z^4+z^{-4})\bmod8$ after clearing the scalar.
  Each layer scalar has even exponent. At the lower conductor the
  two exponent sums occupy opposite quadratic cosets because
  $(3/q)=-1$, giving the total $-1$. Both upper sums vanish
  regardless of orientation by summing the full lifting fibres.
  As 2 splits in $E$, this gives $c_i\equiv5\bmod8$.

Let $\eta$ be the quadratic character of discriminant $\Delta$.
For each $i$ let $\xi_i$ be the primitive character of
$\mathbf Q(\sqrt{r_i})$. Its conductor is $D_i=4c_i$ in the
imaginary case, $D_i=c_i$ in the real case. Each is nontrivial
and coprime in conductor to $\eta$.

Here the use of the actual harmonic polynomial is important.
For **every odd prime power** $n/2<p^j<n$, the unique surviving
term modulo $p$ is $(L_n/p^j)X^{p^j}$. In each $C_i$ the scalar
exponent is even and the other factor has odd order. At split $p$
both are therefore square units in the residue field; at every $p$
they are units. It follows that $p\nmid c_i$ and
$\eta(p)=1\Rightarrow\xi_i(p)=1$. In particular
$$
 (1+\eta(p^j))(1-\xi_i(p^j))=0
$$
also when $j$ is even. The prime $q$ has no power strictly in
the interval. At 2 a unit need not be a dyadic square, so its
one possible power is accounted for separately.

## An explicit split-prime-power lemma

For each $i$ assume RH for zeta and GRH for the primitive Dirichlet
characters $\eta,\xi_i,\eta\xi_i$. More generally take a primitive
character $\eta$ of order $e>1$ a power of two modulo $q$, and
a nontrivial primitive quadratic character $\xi$ of conductor $D$
coprime to $q$. Assume the corresponding hypotheses for all
$\eta^r,\eta^r\xi$, $0\le r<e$, taking $\eta^0$ to mean the
trivial primitive character of conductor 1. Assume either that
$\xi$ is even or that $\eta$ is odd. Finally suppose
$$
 \sum_{r=0}^{e-1}\eta^r(p^j)(1-\xi(p^j))=0
$$
for each odd prime power in the open interval above. It suffices
that each such $p$ be coprime to $D$ and that $\xi(p)=1$ whenever
$\eta(p)=1$: for odd $j$ the $j$-power map is injective on the
group of $e$-th roots, and for even $j$ use $\xi(p)^j=1$.

Then
$$
         \log D>\frac{0.29216q}{e}
               -2(1-1/e)\log q-3.                        \tag{2}
$$
For $e=2$ one can replace the last 3 by $2.25$.
In the stated quadratic applications $\eta$ is odd in the
imaginary case, and $\xi_i$ is even in the real case; (2)
at $e=2$, with $\log4<1.4$, proves (1).

Here are constants and normalization. Set $H=(\log2)/2$,
$L=\log(n/\sqrt2)$, $T(v)=(1-|v|/H)_+$,
$J=\int T(v)e^{v/2}dv=8(\cosh(H/2)-1)/H$.
Write $\widehat f(t)=\int f(v)e^{itv}dv$.
Then $\widehat T\ge0$, $J<0.348$, $J/2^{1/4}>0.29216$;
for the last bound use $J\ge H+H^3/48$,
$H>\sum_{j=0}^7 3^{-2j-1}/(2j+1)$ and $2^{1/4}<1.189208$.

Use the Guinand–Weil formula in the normalization of
[#274](https://github.com/porarrirr/yamamura-conjecture/pull/274);
see [Zhao, Lemma 4 (13)](https://arxiv.org/pdf/2508.13301#page=6)
for the Dirichlet normalization and Iwaniec–Kowalski, Theorem 5.12.
For a primitive character $\chi$ of conductor $Q$ and parity
$\nu\in\{0,1\}$, and an even real test $f$, the sum over
nontrivial zeros is
$$
 \sum_{\gamma_\chi}\widehat f(\gamma_\chi)
 =f(0)\log(Q/\pi)+\mathcal A_\nu(f)
 -2\sum_{m\ge2}\frac{\Lambda(m)\operatorname{Re}\chi(m)}{\sqrt m}
 f(\log m)
 +2\,\mathbf 1_{Q=1}\int f(v)e^{v/2}dv.
$$
The triangular tests have entire transforms with quadratic decay
in any fixed horizontal strip. For $f=T$, no prime term occurs.
The common digamma integral in this formula is
$$
 \mathcal A_\nu(T)=-\gamma_E+\int_0^\infty
  \frac{e^{-v}-e^{-(1/4+\nu/2)v}T(v/2)}{1-e^{-v}}\,dv,
$$
where $\gamma_E$ is Euler's constant. This follows by the
digamma integral and Fourier inversion as in #274; near zero the
cosine difference integrated against $\widehat T\ge0$ is proportional
to $1-T(v/2)=O(v)$. Up to $2H$ the numerator is at most $v/(2H)$
and the denominator at least $v/(1+v)$; the rest contributes
$-\log(1-e^{-2H})=\log2$. Thus
$\mathcal A_\nu(T)-\log\pi\le1+H+\log2-\log\pi<0.9$
for **either** parity.

Use $f(v)=T(v-L)+T(v+L)$ in the sum of the untwisted formulas
minus the sum of twisted formulas. The conductor terms vanish
at $f(0)=0$. The archimedean terms cancel since the parities
agree termwise when $\xi$ is even, and otherwise each side
has equally many even and odd characters. Only zeta contributes
a pole. After division by 2 its contribution is
$2\cosh(L/2)J>0.29216q$. The prime sum is at most
$2e\sqrt2\log2/q$ because only the one possible power of 2
remains. The zero sums after division by 2 are bounded in
absolute value by the sum of the $2e$ unshifted zero masses
since $\widehat f(t)=2\cos(Lt)\widehat T(t)$ and GRH holds.
The unshifted bounds give
$$
 0.29216q < e\log D+2(e-1)\log q+
       1.8e+2J+2e\sqrt2\log2/q .
$$
Here $\eta^r$ for $r\ne0$ is primitive of conductor $q$ and the
twists have conductor $qD$ by coprimality. This proves (2).

## More general whole-profile exclusion

In the final section of [#889](https://github.com/porarrirr/yamamura-conjecture/pull/889)
take its real cyclic degree $e=2^a$ field split at 2 with
$1+X^j$ of order $s<e$ in $t=1+X$. For **every** unit
$h\in\mathbf F_2[t]/(t^e)$, not just a ratio at a chosen prime,
form the rows $c_\ell=a_\ell+h b_\ell$ of the combined element.
They have zero augmentation by the square-product assumption.
The dyadic word still has order $s$ since the upper word vanishes.
The odd narrow class-number argument of #889 therefore gives
$m=\min_\ell\operatorname{ord}_t c_\ell\le s$ and $m\ge1$;
otherwise multiplication by $t^{e-1-s}$ would give all-even
ideal and nonzero dyadic word. The squarefree rational
$d_h=\prod_{\operatorname{ord}_t c_\ell=m}\ell$ is nontrivial,
$1\bmod4$, and the combined element raised by $t^{e-1-m}$
is $d_h$ times a square, as in #889.

At every odd first-band prime power the monomial argument still
works: each combined scalar exponent is even since $h$ has odd
augmentation and the two relative degrees have ratio $q$.
Thus the primitive quadratic character of $d_h$ satisfies the
lemma for a character $\eta$ cutting out this field. Under the
corresponding Dirichlet GRHs the log mass of primes **outside**
the whole profile $a_\ell\equiv h b_\ell\bmod t^{s+1}$
is at least the right side of (2), since none in that profile
can occur in $d_h$. The lower bound is useful when $e$ is
small relative to $q/\log q$; it is not a positive lower bound
for all possible growing $e$.

These requirements do not contradict an unrestricted supply
of internally cancelling or large above-degree sites. They
neither assert a uniform odd rational valuation nor require any
Band-2 witness. The unresolved arithmetic is to bound the
actual mismatched support, or to show neither pair of orientations
can supply the mass simultaneously.
