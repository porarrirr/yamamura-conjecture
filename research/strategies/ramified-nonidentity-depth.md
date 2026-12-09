# All-depth ramified transfer, including singular nonidentity roots

Refs #1 (exploration; scope comment 7544277202), #40, #80, #105,
#184, #249 and #291. Primary role: mathematical research. The new
part beyond #105 is an all-height difference formula, the exact
quadratic and cubic cases when the first derivative vanishes, and
the resulting one-valuation-per-unramified-orbit square-class formula.
The remaining unramified resultant need not be a unit.
This is a paper proof candidate, not a formal Lean theorem.

## Statement

Let $p\ge5$ be prime, $n$ positive odd with $p\nmid n$, and
$N=np^r$ with $r\ge1$. Let $e=\lfloor\log_p n\rfloor$, and put
$B=p^{e+r}F_N$, $Q_n=1+X+\cdots+X^{n-1}$.
For an $n$th root $\xi\ne1$ in the unramified splitting field put
$v_\xi=v_p(B(\xi))$. In the residue field define
$L_p(X)=\sum_{b=1}^{p-1}X^b/b$. Define the Frobenius-invariant index
$$
 \kappa_\xi=
 \begin{cases}
  1,&L_p(\bar\xi)\ne0,\\
  2,&L_p(\bar\xi)=0,\ \bar\xi\notin\mathbb F_p,\\
  3,&L_p(\bar\xi)=0,\ \bar\xi\in\mathbb F_p.
 \end{cases}
$$
For every primitive $p^h$th root $\eta$, with $1\le h\le r$, write
$d=r-h$. Then
$$
 v_p(B(\xi\eta)-B(\xi))=e+2d+2+\frac{\kappa_\xi}{p-1},\qquad
 v_p(B(\xi\eta))=\min\!\left(v_\xi,e+2d+2+\frac{\kappa_\xi}{p-1}\right).
$$
Here $v_p(0)=+\infty$. The constant and fractional values cannot tie.

Assume the unramified evaluations $B(\xi)$ are nonzero for $\xi\ne1$,
as required for a nonzero resultant. For each nonidentity Frobenius
orbit $\mathcal O$ let $f_{\mathcal O}$ be its size and take
$$
 J_\xi=\min(r,\max(0,\lfloor(v_\xi-e-1)/2\rfloor)),\qquad
 J_1=\min(r,\max(0,\lfloor(v_p(B(1))-e)/2\rfloor)).
$$
The identity formula is #291: its pure-root block proof uses only the
base-$p$ coefficient layers, so it also applies for $e=0$ and does not
require an assumption on other roots. If the valuation at 1 is
infinite, use $J_1=r$. The exact square-class identity in
$\mathbb Q_p^\times/(\mathbb Q_p^\times)^2$ is
$$
 [\Delta(F_N)]
 =
 \left[(-1)^{(N-1)/2}\,N\,\operatorname{Res}(Q_n,B)
 \,p^{\,J_1+\sum_{\mathcal O\ne\{1\}} f_{\mathcal O}\kappa_\xi J_\xi}\right].
$$
It applies even when the leading-band residue vanishes at several
nonidentity roots. For square $N$ the displayed $N$ is a known
square. The unit and valuation of the remaining unramified
resultant still need to be evaluated, and no pointwise prime selection
is implied.

## Weighted reciprocal blocks

With $P=p^j$, $j\ge1$, $p\nmid b$, let $u\ne1$ be an unramified
root of unity of order dividing $n$. The unramified valuation ring
contains $(1-u)^{-1}$, since reduction is injective on these roots.
For $d\ge0$ we have
$$
 \sum_{a=0}^{np^d-1}\frac{u^a}{b+Pa}
 \equiv\frac{np^{j+d}}{b^2(1-u)}\pmod{p^{j+d+1}}.
$$
For $d=0$ expand the reciprocal to first order modulo $p^{j+1}$.
The constant sum is zero and $\sum_{a=0}^{n-1}a u^a=-n/(1-u)$.
For $d\ge1$ let $a=a_0+knp^{d-1}$ with
$0\le a_0<np^{d-1}$ and $0\le k<p$; the weight is $u^{a_0}$.
Put $\delta_k=k n p^{j+d-1}$. The sum over $k$ of
$(b+P a_0+\delta_k)^{-1}-(b+P a_0)^{-1}$ is divisible by
$p^{j+d}$, and modulo $p^{j+d+1}$ is independent of $a_0$:
the linear term has the extra factor $p\mid\sum k$, and the
quadratic and higher terms have valuation at least $j+d$.
In every term that survives at precision $p^{j+d+1}$ the unit
denominator depends only on $b\bmod p$. This error therefore
vanishes after summing the weights $u^{a_0}$, which sum to zero.
The block sum is $p$ times the previous one modulo $p^{j+d+1}$.

## Exact fractional layer

In $B(\xi\eta)-B(\xi)$ the constant coefficient and all indices with
valuation at least $h$ cancel. For each remaining denominator
layer $\ell=d+1,\ldots,r$, set $w=\xi^{p^{r-\ell}}$ and
$t=\eta^{p^{r-\ell}}$, of order $p^j$ with $j=\ell-d$.
Grouping the unit indices modulo $p^j$ gives terms
$$
 p^{e+\ell}\sum_{\substack{1\le b<p^j\\p\nmid b}}w^b(t^b-1)
  \sum_{a=0}^{np^d-1} \frac{(w^{p^j})^a}{b+p^j a}.
$$
The weighted congruence shows valuation at least
$e+\ell+j+d=e+2\ell$ for all these layers.
At the first layer $j=1$, so modulo $p^{e+2d+3}$ the difference is
$$
 \frac{np^{e+2d+2}}{1-w^p}\sum_{b=1}^{p-1}w^b(t^b-1)/b^2.
$$
Write $\lambda=t-1$, with $v_p(\lambda)=1/(p-1)$.
After reduction, the first derivative of the polynomial in $t$ at 1
is $L_p(\bar w)$. Its second derivative, when the first vanishes,
is $\sum_{b=1}^{p-1}\bar w^b=(\bar w^p-\bar w)/(\bar w-1)$.
If both vanish, the third derivative is
$\sum b\bar w^b=-\bar w/(\bar w-1)$, using $\bar w^p=\bar w$.
This is nonzero. The factorials $1!,2!,3!$ are units. The
first nonzero Taylor coefficient therefore has index $\kappa_\xi$,
since $\bar w$ is a Frobenius iterate of $\bar\xi$.
The strict inequality $\kappa_\xi<p-1$ makes all higher terms
and the error strictly larger in valuation. This proves the
difference formula and the minimum rule.

## Exact-order norms and parity

For a fixed $\xi$ and height $h$, if the unramified scalar dominates,
the $p^h$th primitive-root product has valuation
$\varphi(p^h)v_\xi$, an even number, and normalized unit reducing to
a scalar in the residue field raised to $\varphi(p^h)$. If the fractional
term dominates, divide each factor by
$p^{e+2d+2}\lambda^{\kappa_\xi}$; the normalized factors have the
same nonzero residue, the first surviving Taylor coefficient times
$n/(1-\bar w^p)$. The product of the $\lambda$ is exactly
$p^{p^{h-1}}$, so the valuation parity is $\kappa_\xi$.
In either case the remaining unit, after taking the unramified
orbit norm as well, is $1\bmod p$: it is the finite-field norm of
that residue raised to $\varphi(p^h)$, divisible by $p-1$.
The height switches precisely when $v_\xi\ge e+2d+3$.
Thus there are $J_\xi$ switches, with the orbit-size weight
$f_{\mathcal O}$, and the identity-orbit contribution is $J_1$.
The height-zero evaluations form $\operatorname{Res}(Q_n,B)$.
The usual resultant identity from $F_N'=Q_N$ multiplies by
$(-1)^{(N-1)/2}Np^{-(e+r)(N-1)}$; its last factor is a square
since $N$ is odd. This gives the claimed formula.

## Controls and square-degree families with zero leading residue

Let $(n,p,\bar\xi)=(9,37,26)$ or $(25,11,9)$.
The Euclidean gcd of the leading harmonic factor and $Q_n$ modulo
$p$ is exactly $X-\bar\xi$, vanishing to first order in $Q_n$.
A Hensel lift and direct evaluation give
$$
 p^e\sum_{j=1}^n \xi^j/j
 \equiv
 \begin{cases}27p\bmod p^2,&(n,p)=(9,37),\\
 4p\bmod p^2,&(n,p)=(25,11).
 \end{cases}
$$
In both cases the exceptional root lies in $\mathbb F_p$, hence
$\xi^{p^r}=\xi$. For $r\ge2$ the actual scalar $B(\xi)$ has the
same residue modulo $p^2$: the constant is divisible by $p^2$,
and every nonzero denominator layer in the nonidentity evaluation
has valuation at least $e+2$ by the weighted block congruence
with $d=0$, $j=\ell$. All other nonidentity scalars have valuation
zero by the gcd. The harmonic value at 1 is a unit. Thus the
unramified resultant has valuation exactly 1 and no height switches.
It follows that the discriminants at degrees $9\cdot37^{2k}$
and $25\cdot11^{2k}$ have odd valuation at 37 and 11 respectively,
for all $k\ge1$. Their first hard-quarter terms have $k=1$ and $k=11$,
and each family hits the hard quarter infinitely often by irrational
rotation (as in #291). These are controls for the general theorem,
not a claim of previously unverified finite degrees.

The deterministic checker (Python 3.12.16, standard library only)
compares seven pairs of exact orbit determinants, including
$\kappa=2$ over the quadratic unramified orbit at $(n,p)=(3,11)$
and $\kappa=3$ at the order-29 root 48 modulo 59.
It separately replays #105's example with $n=475$, $p=11$ and
$r=h=3$ using the Eisenstein uniformizer power basis, confirming
$v_p(B(\xi))=5$ but $v_p(B(\xi\eta))=4+1/10$.
Lean 4.36.0 now contains `Yamamura.Research.RamifiedNonidentityDepth`: kernel-reduced exact orbit-determinant valuation rows for the linear, quadratic, and cubic controls, the fractional-control cross multiplication and parameters, unit-normalized singular seed congruences, and exact hard-quarter inequalities for the first hard members of both square families. The weighted reciprocal-block congruence, Taylor cutoff, orbit-norm square-class synthesis, and pointwise prime-selection obligations remain unformalized. Local verification: PASS exact stdlib Python checker (seven exact orbit determinant pairs and two singular square seeds); PASS 8 repository unit tests; `python3 scripts/verify.py --report .lake/imports.json` passed (4196 build jobs plus kernel replay and audit).

Use:

~~~sh
python3 Yamamura/Research/check_ramified_nonidentity_depth.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
~~~

## Remaining obligations

The new local identity does not provide a ramified prime for
every odd square. The local formula is an exact reduction, not a
replacement for pointwise witness selection. In particular,
odd squares with no prime factor at least 5 are not addressed
by this ramified criterion. A useful follow-up is
to test the unramified degree-$n$ resultant and shallow valuation
conditions across hard-quarter squares with a large square prime
factor. A natural Lean entry point is the weighted block congruence,
before the Taylor and orbit-norm arguments.

## Lean cutoff input

`Yamamura.Research.CubicTaylorCutoffInput` kernel-checks the exact quadratic/cubic/quartic Taylor expansion identities carrying the coefficient orders `κ = 1, 2, 3`, and that the small block denominators `2`, `3`, `6` are units in `ZMod p` for `p ≥ 5` (indeed every positive `m < p` is nonzero). The weighted reciprocal-block congruence over the unramified valuation ring and the orbit/Frobenius square-class combination remain unformalized.
