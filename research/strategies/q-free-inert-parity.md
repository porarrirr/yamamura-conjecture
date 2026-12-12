# A q-free angular criterion that forces an uncancelled inert valuation

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7652182252).
This uses the quadratic norm viewpoint of [#788](https://github.com/porarrirr/yamamura-conjecture/pull/788)
on composite odd squares. It also gives an independent proof ingredient
for the [#329](https://github.com/porarrirr/yamamura-conjecture/pull/329)
$81\cdot2917^{2e}$ tower, with a witness away from 2917 rather than relying
on the parity of the discriminant valuation there.

## Exact criterion, including when the leading diagnostic is zero

Let $n=h q^{2e}$ with $h$ an odd square coprime to the odd prime $q$,
and $e\ge1$. Let $A=L_nF_n$, and let $W$ be the product of $A(x)$ over
the nontrivial stationary roots, so its rational square class is
the discriminant square class. Factor $W=W_0W_1$ into the product
over the nontrivial $h$-th roots and the product over all remaining
roots, respectively. Put
$$
 K_q=\mathbb Q(\sqrt{q^*}),\qquad
 q^*=(-1)^{(q-1)/2}q,\qquad
 U_q(w)=w/q^{v_q(w)}.
$$
If $W=0$ there is no nonzero squareclass to test; for the actual
constant-one polynomial $W>0$. Indeed $(1-X)F_n$ has constant term 1,
nonconstant coefficients nonpositive with absolute values summing to
1, and nonzero coefficients in consecutive degrees 2 and 3 for $n$ here.
Equality in the triangle inequality at a unit root would force
$x^2=x^3=1$, hence $x=1$, not a stationary root. Thus the conjugate
pair products in $W,W_0,W_1$ are positive.

**Criterion.** If
$$
 \left(\frac{U_q(W_0)}q\right)=-1 ,
$$
then the full discriminant is nonsquare at $q$, and there exists
a different odd prime $p$ inert in $K_q$ whose full discriminant
valuation is odd.

Each conductor occurring in $W_1$ is divisible by $q$ and contains
$K_q$ in its cyclotomic field. Therefore $W_1$ is a norm from $K_q$.
At an inert prime such a norm has even valuation. The negative
symbol of $U_q(W_0)$ forces a prime factor $p\ne q$ with negative
symbol and odd valuation in $W_0$. The prime cannot be 2 because
$A\bmod2$ is a unit monomial on all stationary roots. Quadratic
reciprocity gives $(p/q)=(q^*/p)$, so $p$ is inert. This proves
the independently surviving valuation without locating or factoring it.

At the ramified prime of $K_q$, use uniformizer $\sqrt{q^*}$. A
unit's norm has square residue since conjugation fixes the residue
field. The angular unit of $N(\sqrt{q^*})=-q^*$ is also a square
modulo $q$: it is $-1$ for $q\equiv1\bmod4$ and $1$ otherwise.
Consequently the refined angular character of the **full** product
is exactly the refined character of its $q$-free part, even if
either leading residue is zero. The scalar factor between $W$ and
the discriminant is a rational square and does not alter this angular
character. The same argument proves that the criterion is specifically
about the full $q$-angular character; it is not a universal characterization
of nonsquareness at other primes.

## First leading gate and the short exact calculation

Take $a=\lfloor\log_q h\rfloor$, $D=q^{2e+a}$ and
$b=\lfloor h/q^a\rfloor$ (so $1\le b<q$). Modulo $q$, the normalized
polynomial $q^{2e+a}F_n(X)$ is $S_b(X^D)$ where
$S_b(Z)=\sum_{j=1}^b Z^j/j$. Since exponentiation by $D$ permutes the
nonidentity $h$-th roots, their product is the exact resultant
$$
 R_{h,q}=\operatorname{Res}_{\mathbf F_q}
    \left(\frac{Z^h-1}{Z-1},\,S_b(Z)\right).
$$
The unit used to rescale back to $A$ is raised to the even degree
$h-1$, so if $R_{h,q}\ne0$ its character gives the entire criterion.
No assumption $q>h$ is needed. The resultant can be evaluated with
polynomial dimension at most $b$: drop the factor $Z$ (the product
of the other roots is 1), reduce $Z^h-1$ by $(Z-1)$ times the monic
part of $S_b/Z$, divide out $Z-1$, and exchange the resultant
arguments. This is also valid when $S_b(1)=0$, without inverting
$Z-1$ in the quotient. If the resultant is zero, use the first
nonzero $q$-adic digit of the low-dimensional $q$-free determinant
instead.

For comparison, [Cullinan–Gajek-Leonard, Theorem 5](https://math.colgate.edu/~integers/z39/z39.pdf)
uses a large prime occurring to exponent one and a nonvanishing
condition involving the harmonic sum. The formula above concerns
even prime exponents, uses a different noncancellation mechanism,
and deliberately includes a harmonic-zero branch.

## An even-valuation branch where the angular test still works

Suppose $q>h$, $H_h=\sum_{j=1}^h1/j$ has $v_q(H_h)=1$, and
$R_{h,q}$ is a unit. Let $r=2e$. In each critical orbit with
nontrivial $h$-part, reduction of the normalized weight is
$S_h(y)\ne0$. For the identity $h$-part the $q^r-1$ nonidentity
$q$-power critical roots instead have exact valuation one in
the normalized polynomial: their top term is precisely $H_h$,
and the next level, after dividing by $q$, reduces to
$h\sum_{j=1}^{q-1}1/j=0$ in the residue field. Indeed every
$q$-power root reduces to 1 and the indices with $q$-valuation
$r-1$ run through $h$ full sets of nonzero residues. All other
terms, including the constant, are of valuation at least two.
It follows that the actual discriminant has
$$
 v_q(\operatorname{disc}F_n)=q^r-1-r(n-2),
$$
an even integer. Thus an odd-valuation test at $q$ fails here,
yet a negative $R_{h,q}$ gives a negative angular character and
a second witness away from $q$.

For $h=9$, $q=7129$, this applies since $H_9=7129/2520$ and
$R_{9,7129}=2860$ is a nonresidue. It proves all degrees
$9\cdot7129^{2e}$. For $e=1$, $n=457403769$ lies in strict Q3;
the exact normalized $q$-free resultants modulo $13^2$ and $103^2$
are $104$ and $1236$, respectively. Both primes are inert and
both full valuations are **exactly one**. There are infinitely
many strict-Q3 exponents with the same two explicit witnesses:
use return of the three fractional coordinates
$\log_2 n,\log_{13^3} n,\log_{103^3} n$ about the anchor on the
torus. Each of 13 and 103 has order 3 modulo 9. Their last two
coefficient levels depend only on the leading two-digit band
and the valuation band modulo 3, unchanged in the resulting
open windows. The $q$-free project proves all exponents without
needing this recurrence or any explicit witness. Eight additional
harmonic-zero tower seeds have exact residues and a strict-Q3 anchor,
with $v_q(H_h)=1$ checked in every case. Each also has infinitely
many strict-Q3 exponents since $\log_2(q^{2})$ is irrational.

## Genuine higher-q digit and a limitation

If $q>h$ and $q\equiv1\bmod h$, the $q$-free resultant modulo
$q^2$ is independent of $e\ge1$. Its two-level fold is formed
from indices $j=sq^{2e-1}$, $1\le s\le hq$, and their residues
modulo $h$ are just $s\bmod h$. The coefficients at this precision
are $(s/q)^{-1}$ when $q\mid s$, and $q/s$ otherwise; the constant
vanishes. Consequently:

- At $h=81,q=2917$, $R=0$ but the folded resultant is $2917\cdot1995$
  modulo $2917^2$. The angular unit is nonsquare, so every
  $81\cdot2917^{2e}$ has an **away-2917** odd-valuation prime,
  independently of the known 2917-adic valuation proof.
- At $h=9,q=37$, the same refined gate gives the square unit $11$,
  and does not force such a witness. [#329](https://github.com/porarrirr/yamamura-conjecture/pull/329)
  succeeds by the different valuation condition. A positive angular
  symbol must not be treated as a global square.

This gate does not apply to a pure prime square ($h=1$) and does not
establish incompatibility of the original two global Hasse signs at
all collision primes. Its pointwise continuation is to select a divisor
$q$ or higher digit for a composite square, and for cases where all
degree-prime tests fail to use a genuinely independent angular or
norm obstruction.

## Verification

    python3 Yamamura/Research/check_q_free_inert_parity.py
    python3 scripts/verify.py

The Python script (Python 3.12, python-flint, SymPy) checks all nine
prime and strict-band anchors, both resultant constructions, both
harmonic digits, three exponents of both higher-digit seeds, and
the exact modulo-square valuations at 13 and 103. The Lean module
proves the scalar Legendre odd-prime-support theorem, protected product
parity, and stripping a power of $q$. Some anchor arithmetic is also
kernel-checked. The cyclotomic norm, local ramification and recurrence
arguments are written mathematics, not a formal final endpoint.
