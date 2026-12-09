# A fixed ramified prime that witnesses every exponent of a split tower

Refs #1 (exploration, scope comment 7545486241), #40, #105, #293,
#309 and #329. The p-adic formula is a paper argument. The finite 2917-adic
seed certificate is separately kernel-checked in Lean. The point beyond valuation parity is
to recover the actual normalized unit in a shallow singular class.

## Exact split seed formula

Let $p$ be an odd prime, let $m$ be odd with $1\le m<p$, and
assume $m\mid p-1$. Write
$$
 H_m(X)=\sum_{j=1}^m X^j/j.
$$
The $m$th roots of unity $\xi$ are split in $\mathbb Q_p$.
Assume $H_m(1)$ is a unit and for every $\xi\ne1$ set
$e_\xi=v_p(H_m(\xi))\in\{0,1\}$.
Let $s=\sum_{\xi\ne1}e_\xi$ and
$$
 U=\prod_{\xi\ne1}\overline{p^{-e_\xi}H_m(\xi)}
   \quad\in\mathbb F_p^\times.
$$
For $r\ge2$, $q=p^r$ and $N=mq$, the rational discriminant
$\Delta_N$ has exactly
$$
 v_p(\Delta_N)=s q-r(N-2),\qquad
 \overline{p^{-v_p(\Delta_N)}\Delta_N}
    =(-1)^{(N-1)/2}\,\bar m\,U .
$$
In particular, both parity and unit can be checked using only
the $m$ seed evaluations modulo $p^2$.

### Proof

Let $B_N=p^rF_N$ and write each critical root of $F_N$ as
$z=\xi\eta$, where $\xi^m=1$ and $\eta^q=1$, omitting $z=1$.
Work in a p-adic splitting field with valuation normalized by $v_p(p)=1$.
The terms of $B_N(z)$ with denominator divisible by $q$ sum
exactly to $H_m(\xi)$, because $\eta^q=1$ and $\xi^q=\xi$.
The constant coefficient and every lower denominator layer except
the first are divisible by $p^2$ in the valuation ring.

The first lower denominator layer is
$$
 p \sum_{a=0}^{m-1}\sum_{b=1}^{p-1}
   \frac{(\xi\eta)^{p^{r-1}(pa+b)}}{pa+b}.
$$
For $\xi\ne1$, reduce the inner reciprocal part modulo $p$ in the
valuation ring: $(\xi\eta)^{p^r a}=\xi^a$ and $1/(pa+b)\equiv1/b$.
The sum of $\xi^a$ is zero, so the layer is divisible by $p^2$.
Consequently
$B_N(\xi\eta)\equiv H_m(\xi)\pmod{p^2\mathcal O}$
on every nonidentity fiber. Under $e_\xi\le1$, this determines
both the exact valuation and the residue after normalization,
even at a ramified point. On the identity fiber reduction modulo
$p$ already gives the unit $H_m(1)$.

Let $Q_N=1+X+\cdots+X^{N-1}$ and
$R=\operatorname{Res}(Q_N,B_N)$. Multiplying the values gives
$v_p(R)=s q$ and normalized residue
$U^q \overline{H_m(1)}^{\,q-1}=U$:
Frobenius fixes $\mathbb F_p$ and $p-1\mid q-1$.
The discriminant identity following from $F_N'=Q_N$ is
$$
 \Delta_N=(-1)^{(N-1)/2}\,N\,p^{-r(N-1)}R
$$
because $N$ is odd. This adds $r-r(N-1)$ to the valuation and
multiplies the normalized residue by $(-1)^{(N-1)/2}\bar m$.

## Five further square-tower certificates and one every-exponent witness

The checker finds exactly one nonidentity row of valuation 1
in each displayed seed. The first row independently reproduces
the formal example in #329. The columns list the singular root
modulo $p$, its lift and harmonic value modulo $p^2$, the normalized
discriminant unit for even/odd $r$, and the first hard-quarter
square exponent $k=r/2$.

| $m$ | $p$ | Root | Lift | $H_m$ | unit even | unit odd | first hard $k$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 9 | 37 | 26 | 581 | 999 | 25 | 25 | 1 |
| 25 | 401 | 331 | 56872 | 107869 | 311 | 311 | 7 |
| 25 | 296251 | 225024 | 67319709762 | 94800320 | 103335 | 192916 | 3 |
| 49 | 491 | 378 | 93668 | 144845 | 77 | 414 | 7 |
| 49 | 63799 | 59383 | 177356804 | 3345874756 | 21433 | 42366 | 11 |
| 49 | 7166839 | 606898 | 36464827271025 | 33327808064920 | 5373957 | 1792882 | 2 |
| 81 | 2917 | 2434 | 629589 | 7429599 | 1160 | 1160 | 12 |

For $(m,p)=(81,2917)$, the normalized unit 1160 is a nonsquare
by Euler's criterion: $1160^{1458}\equiv-1\bmod2917$.
Here $p\equiv1\bmod4$, so there is no sign change for odd $r$.
It follows that **every degree $81\cdot2917^r$, $r\ge2$, has
a nonsquare rational discriminant** witnessed at the same prime.
For even $r$ the valuation is odd; for odd $r$ the valuation is
even and the unit gives the obstruction. In the other six rows,
the odd-exponent unit is a square and the valuation is even, so
the designated prime is then a local square: parity alone did
not decide that converse.

Each square sub-tower meets the hard quarter infinitely often,
by the irrationality of $\log_2 p$. The first such degree in the
81-base square tower is $81\cdot2917^{24}$ (283 bits). The odd
sub-tower also visits that dyadic interval infinitely often but
its members are not squares. No coverage of arbitrary hard-quarter
squares is implied.

## Reproduction

Python 3.12.16, standard library only:

~~~sh
python3 Yamamura/Research/check_split_seed_unit_witness.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
~~~

The checker trial-divides each named prime and factors $p-1$,
verifies the primitive generator, lifts all $m$ roots modulo
$p^2$, tests every seed valuation and the normalized units, and
finds the first hard-quarter square exponent by exact integers.
The paper proof is applied uniformly to every $r\ge2$; this is
not a check of finitely many tower degrees.

The standalone Lean module **SplitSeed2917** checks all 81 lifted
roots and harmonic values for the last row, that their residues are
distinct, the unique exceptional row (index 56), and the normalized
unit and Euler exponent. The full verifier passed 4,200 jobs and
kernel replay of that source. This certifies the finite input, not
the uniform analytic argument in the displayed p-adic formula.

## Lean geometric layer input

`Yamamura.Research.GeometricLayerVanishInput` kernel-checks the algebraic core of the denominator-layer vanishing behind the paper-level unit theorem: `(p·t)·(p·t) = 0` in `ZMod p²` and first-order linearization `(1 + p·t)^j = 1 + j·(p·t)`, so the first lower layer is linear in the exponent on nonidentity fibers. The geometric-sum collapse assembly, normalized-unit constancy across the full ramified fiber, and the uniform valuation formula remain unformalized.
