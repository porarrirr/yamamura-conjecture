# Which odd valuations survive the product of the actual conductors?

Research for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The branch is based on main at f03c6620. The polynomial and route are unchanged.

## Result and limits

Fix any odd $m\ge3$, $n=m^2$ in the third dyadic quarter, and a positive
integer $B_0$. Put $L=\operatorname{lcm}(1,\ldots,n)$, $A=LF_n$,
$R_d=\operatorname{Res}(\Phi_d,A)$ for $1<d\mid n$, and $W=\prod_d R_d$.
These are positive, by complex conjugation and nonvanishing (also seen
modulo 2 below). The discriminant is $nW/L^{n-1}$.

The construction gives a primitive pair $x_d,y_d$ and an odd modulus
$P_d$ for each conductor. It has the following properties.

* The $P_d$ are pairwise coprime. The primes occurring to odd order in
  their product are **exactly** the primes $p\nmid B_0$ occurring to odd
  order in $W$. This includes primes shared between arbitrarily many
  conductors, with arbitrary depths.
* Among the shifts $v$ at which all entries are nonzero, the sign vectors
  $((x_d+v y_d\,/\,P_d))_d$ take all choices of signs on the nonsquare
  $P_d$, independently and equally often over a period. Here and below
  the symbols are Jacobi symbols. Square coordinates are fixed at $+1$.
  Thus a single negative coordinate certifies an odd valuation of $W$,
  and simultaneous negatives certify **distinct** such primes.
* The symbols admit a reciprocal test on a linear form and the discarded
  part of its norm. At an individual coordinate this test detects some
  shift whenever $P_d$ is nonsquare.

This makes [#422](https://github.com/porarrirr/yamamura-conjecture/pull/422)'s
coprime basis usable **in the original quadratic coordinates**. Instead
of testing each abstract basis element separately we assign it to one of
its original conductors. The quadratic fields may all be different.
Compare the whole prime-power products of
[#789](https://github.com/porarrirr/yamamura-conjecture/pull/789),
[#790](https://github.com/porarrirr/yamamura-conjecture/pull/790) and
[#807](https://github.com/porarrirr/yamamura-conjecture/pull/807),
and the component test of [#808](https://github.com/porarrirr/yamamura-conjecture/pull/808).
We do not have a uniform negative sign. For $B_0=1$, the existence of
one is equivalent to the unresolved nonsquareness, so the independence
statement alone cannot be used as an existence proof.

## 1. Integral coordinates at every conductor

For each $d$ choose any squarefree $r>1$ dividing $d$ and put
$D=(-1)^{(r-1)/2}r$. Write $\zeta=\zeta_d$ and $\delta=\sqrt D$,
with the embedding given by the quadratic Gauss sum at $\zeta^{d/r}$.
The character is $(a/r)$ on $(\mathbb Z/d)^\times$, with kernel $H$.
Indeed the sum changes by this character under substitution by a unit.
Its squared absolute value is $r$ by the finite Fourier identity
(all coefficients at nonunits vanish by primitivity, the unit coefficients
have equal absolute value). Conjugation acts by $(-1/r)$, giving $\delta^2=D$.

Let $M$ be the largest power of two at most $n$. Take
$$
 C_d=\prod_{a\in H}\zeta^{-aM} A(\zeta^a).
$$
It lies in $\mathcal O_{\mathbb Q(\delta)}$ and its norm is $R_d$
since the monomial has norm one. Write $\lambda=L/M$, odd. In the
range $3M/2\le n<7M/4$ the only coefficients of $A$ that can survive
modulo 4 have indices $M,M/2,3M/2$. Thus
$$
 Z^{-M} A(Z)\equiv\lambda(1+2(Z^{-M/2}+Z^{M/2}))\pmod4
$$
on these roots. If $D<0$, inversion exchanges the halves and the sum
of the parenthesized pairs over $H$ is $\mu(d)$ since $(M/2,d)=1$.
If $D>0$, inversion preserves the half and this sum is twice an
algebraic integer. Consequently $C_d$ is an odd rational integer
modulo $4\mathcal O_{\mathbb Q(\delta)}$. The congruence descends from
the cyclotomic field by integrality of the quotient by 4.

Since $\mathcal O=\mathbb Z[(1+\delta)/2]$, this gives
$C_d=X+Y\delta$ with $X$ odd and $Y$ even. Set
$$
 c_d=\gcd(X,Y)>0,\qquad x_d=X/c_d,\quad y_d=Y/c_d,\qquad
 t_d=x_d^2-Dy_d^2=R_d/c_d^2\equiv1\pmod4.
$$
In particular $\gcd(y_d,t_d)=1$. A vanishing $Y$ gives $t_d=1$.
No unramifiedness or squarefreeness condition on the resultants is needed.

## 2. A disjoint assignment without factoring

Compute pairwise coprime integers $b>1$ with
$R_d=\prod_b b^{e_{db}}$. Start with the $R_d$ and their unit
exponent vectors. Merge equal bases by adding vectors. Whenever distinct
bases have gcd $g>1$, replace them by the two quotients and $g$, giving
$g$ the sum of their vectors. Drop ones. The product of the distinct
bases decreases by at least a factor of two at each split. This
terminates even if some $b$ is itself a large perfect power.

Let $s_b=\sum_d e_{db}$. For each odd $s_b$, assign $b$ to the least
$d$ with $e_{db}$ odd. Leave it unassigned if $s_b$ is even. Define
$$
 E_d=\prod_{b\text{ assigned to }d} b,\qquad
 B_d=\prod_{b\text{ not assigned to }d} b,\qquad
 U_d=\prod_{s_b-e_{db}\text{ odd}} b.
$$
Then $W=C^2\prod E_d$ for $C=\prod b^{\lfloor s_b/2\rfloor}$, and
$$
 W=t_d c^2 U_d,\qquad
 c=c_d\prod_b b^{\lfloor(s_b-e_{db})/2\rfloor},\qquad U_d\mid B_d .
$$
The symbol $c$ in the Lean application includes the square part removed
from the complement. Also $(E_d,B_d)=1$, and $E_j\mid B_d$ for $j\ne d$.
These are precisely the inputs to §4's unique_cut theorem. If $p$ is odd
in $W$, its unique base has both $s_b$ and $v_p(b)$ odd, so $p$ is odd
in the assigned $t_d$ and divides no other unscreened part. Conversely
$p\nmid B_d$ forces the parities of $W$ and $t_d$ at $p$ to agree.

For the additional exclusion $B_0$ take
$$
 B=B_d B_0,\qquad G_d=\gcd(t_d,B^k),\qquad P_d=t_d/G_d,\qquad 2^k\ge t_d .
$$
Every prime of $B$ occurs in $G_d$ to its **full** depth in $t_d$.
Equivalently iterate $g\gets\gcd(t_d,g^2)$ starting from
$\gcd(t_d,B)$ until stable. The $P_d$ have disjoint support, including
at primes of even multiplicity. In particular
$$
 \{p\nmid B_0 : v_p(W)\text{ odd}\}
 =\coprod_d\{p : v_p(P_d)\text{ odd}\}.
$$
For $B_0=L$ this tests primes strictly above the degree. One must take
$B_0=1$ to retain unconditional coverage of all primes. A shared prime
with depths $(1,1,1)$ remains in one $P_d$, even though it would be
lost if each conductor were screened against its entire complement.

## 3. Simultaneous shifts and a reciprocal test

Work modulo $\prod_d\operatorname{rad}(P_d)$. At each prime $p$ in
this product the affine map $v\mapsto x_d+v y_d$ for the unique relevant
$d$ is bijective. Excluding its zero leaves equally many squares and
nonsquares. The Chinese remainder theorem now proves the stated
independence, with $2^h$ equally frequent sign vectors if $h$ of the
$P_d$ are nonsquares. This statement uses the **reduced** denominators.
Do not impose extra nonvanishing conditions at discarded primes
simultaneously on all the coordinates.

For one coordinate abbreviate $x=x_d,y=y_d,t=t_d,G=G_d$. If
$a=u x+v y$ is positive odd, $\gcd(u,a)=\gcd(y,a)=1$, and $(a,t)=1$,
then
$$
 \left(\frac a{P_d}\right)
 =\left(\frac{v^2-Du^2}{a}\right)\left(\frac aG\right).
$$
Indeed $t\equiv1\bmod4$ and $u^2t\equiv(v^2-Du^2)y^2\bmod a$.
The correction multiplies by the discarded sign once more, squaring
it. A negative right side already guarantees the required nonvanishing.
The choice $a=|x+v y|$ uses $u=1$ or simultaneous negation of both
coefficients. For this single coordinate, one can also avoid the zeros
at all primes of $G$ by CRT, since $(G,P_d)=1$. If a negative shift
exists modulo $P_d$, choose a representative with $x+v y>0$ by adding
a multiple of the full period, using $y\ne0$. This proves completeness
of the one-coordinate test. For simultaneous signs the absolute value
can change an individual symbol when $P_d\equiv3\bmod4$. The check
below uses the positive $a$ separately at every coordinate.

## 4. Verification boundary

[QuadraticParityCuts.lean](../../Yamamura/Research/QuadraticParityCuts.lean)
proves the negative prime with odd multiplicity (negative_odd), dual
reciprocity (reciprocity), saturation (screened), the parity equivalence
with unique assignment from the displayed integer hypotheses (unique_cut),
and the transfer from a corrected negative sign to the actual full
product (full_odd) and symmetric group (symmetric). Construction of the
inputs from cyclotomic norms, simultaneous CRT, and the following
calculations are paper or computational results. Neither the graph
nor the Lean theorems assume a uniform sign exists.

[The checker](../../Yamamura/Research/check_quadratic_parity_cuts.py)
uses exact cyclic polynomial products, reduction modulo $\Phi_d$, and
a direct scalar resultant check for every $d\le150$. It tries all
squarefree $r>1$ dividing each $d$ and uses the largest for the shift
table. Each row displays the least nonnegative $v$ giving all negative
reciprocal tests for $B_0=L$. Direct Jacobi evaluations on $P_d$
check the signs again.

| $m$ | $v$ | nontrivial $G_d$ as $(d,G_d)$ | distinct odd valuations above $n$ |
| ---: | ---: | --- | ---: |
| 5 | 4 | (5,11) | at least 2 |
| 7 | 8 | none | at least 2 |
| 21 | 104 | (3,103), (21,43), (63,127) | at least 8 |
| 29 | 1 | (29,59) | at least 2 |

These small cases have pairwise coprime $R_d$. To exercise **actual
overlap**, take $m=260630742889935$ in the third quarter. We compute
only the 19- and 331-parts here. For $p=19,331$ write $e=\lfloor
\log_p n\rfloor$, $j=\lfloor n/p^e\rfloor$. In both cases $p\nmid n$,
$e\ge2$, and $\lfloor n/p^{e-1}\rfloor=jp$. The gcd of $X^n-1$ with
$H_j=\sum_{i=1}^j X^i/i$ modulo $p$ has exactly the listed simple roots.
For a root $a$ of order $d$ its lift $z=a^p\bmod p^2$ satisfies
$z^d=1$. The last column is $p^e F_n(z)/p\bmod p$.

| $p$ | $e$ | $j$ | $(a,d,\text{digit})$ |
| ---: | ---: | ---: | --- |
| 19 | 22 | 5 | (7,3,18), (17,9,15) |
| 331 | 11 | 13 | (329,15,12), (126,55,173), (272,165,129) |

Indeed reduction modulo $p$ gives $H_j^{p^e}$. Modulo $p^2$ only the
terms indexed by $i p^{e-1}$ remain. They contribute $z^i/(i/p)$
if $p\mid i$, and $p z^i/i$ otherwise, since $z^p=z$. All listed
digits are nonzero. Simplicity of $X^n-1$ modulo $p$ separates the
linear factors by Hensel lifting and the other factors are units in
the resultant. Also $L/p^e$ is a unit. Hence $v_{19}(W)=2$ and
$v_{331}(W)=3$. The latter prime has no private conductor and is
retained at $d=15$. Compare the 331 digit of
[#1019](https://github.com/porarrirr/yamamura-conjecture/pull/1019).
This does not assert the root passes the second-band tests.

Run with Python 3.12.16, python-flint 0.9.0 and Lean 4.36.0.

~~~sh
python3 Yamamura/Research/check_quadratic_parity_cuts.py
lake build Yamamura.Research.QuadraticParityCuts
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/qcut.json
~~~

The missing step for an arbitrary residual root is to force a negative
coordinate using the harmonic coefficients without assuming any $P_d$
is nonsquare. The finite tests do not bound the size of such a shift.
