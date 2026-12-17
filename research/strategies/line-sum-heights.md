# Line sums and the fully split part of the harmonic norm

Paper proof candidate for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
Only the finite estimates specified in §3 are formalized.
We adapt the many-band specialization of
[#925 §§4–6](https://github.com/porarrirr/yamamura-conjecture/blob/6459dc3bf962c5d6269a9a1c1fbf554ac56fbdcd/research/strategies/multilinear-harmonic-bands.md)
and use the upper and lower layers of
[#1009](https://github.com/porarrirr/yamamura-conjecture/blob/dbd7b31de9633278e2cae0765dd31cb4bf50d9bd/research/strategies/split-order-intersections.md).
The main estimate below is independent of the order estimate in #1009.

## 1. A bound simultaneous in the prime-power conductors

Let $q$ be an odd prime, $d=q^a>1$ and $d\mid n$. The degree $n$ can have
other factors. Write $Z=\zeta_d$, $K=\mathbb Q(Z)$, $O=\mathbb Z[Z]$,
$N=\varphi(d)$, $\sigma_t Z=Z^t$ for units $t\bmod d$ and
$$
 f_j(X)=\sum_{h=1}^j X^h/h,\qquad L=\operatorname{lcm}(1,\ldots,n),
 \qquad A=L(1+f_n),\qquad z=A(Z).
$$
Set $R_d=|N_{K/\mathbb Q}z|$ and let $E_d$ be the norm of the integral ideal
$(z)((z)+(\bar z))^{-1}$. Use $B_{[d]}$ for the factor of a positive integer
$B$ supported on primes $p\equiv1\bmod d$, with all multiplicities.
Thus $(E_d)_{[d]}$ counts only split primes after cancelling equal
depths at conjugate places. The contribution of $p=q$ is never counted.

For real $\ell\ge 2$ put
$$
 h(\ell)=(1-1/\ell)\ell^{-1/(2(\ell-1))}.
$$

**Theorem.** For each fixed $k$, as $d\to\infty$ with
$\omega(\varphi(d))\le k$, uniformly for every multiple $n$ of $d$,
$$
 \frac{\log (E_d)_{[d]}}{n\varphi(d)}
 \ \ge\ \frac1e\prod_{\substack{\ell\mid\varphi(d)\\ \ell\ {\rm odd\ prime}}}
          h(\ell)-o_k(1).                                             \tag{1}
$$
Here $e=\exp(1)$. This includes $q$ fixed and $a\to\infty$.
All limits are unconditional.

In particular, take $n=q^{2\nu}$, $\nu\ge1$, and keep the polynomial
at degree $n$ in **every** layer. Write
$$
 V=\prod_{1\le j<2\nu} E_{q^j}, \qquad
 U(q,\nu)=\frac{(E_n)_{[n]}}{\gcd((E_n)_{[n]},V)}.
$$
For each fixed $k\ge1$, as $q\to\infty$ with $\omega(q-1)\le k$,
$$
 \inf_{\nu\ge1}\frac{\log U(q,\nu)}{q^{4\nu}}
 \ge \frac1e\prod_{\substack{\ell\mid q-1\\\ell\ {\rm odd\ prime}}} h(\ell)
       -o_k(1)
 \ \gg\ \frac{1}{\sqrt{k}\,(\log(2k))^{3/2}}.                         \tag{2}
$$
The last implied constant is absolute, but the starting value of $q$ may
depend on $k$. In particular this does not allow setting $k=\omega(q-1)$
without a fixed bound. The dependence on the fixed bound improves on
$2^{-k}$ for large $k$. For small $k$ one can keep the better of the
two estimates. The lower conductor $d=q$ also satisfies (1) separately,
with split meaning $p\equiv1\bmod q$ there.

Indeed $\log R_d=(1+o(1))nN$ uniformly. For $u^n=1$ one has
$$
 1-\log 2\le |1+f_n(u)|\le 1+\sum_{h\le n}1/h ,
$$
since $f_n(u)=\int_0^1(1-x^n)u/(1-xu)\,dx$ and the real part of the
quotient is at least $-1/(1+x)$. Apply the prime number theorem to
$\log L$. Hence $\log V\le (1+o(1))n(n/q-1)$, and the extra factor
$h(q)$ in (1) tends to one. The function $h$ increases on $[3,\infty)$.
The worst product for at most $k$ factors uses the first $k$ odd primes.
For the largest such prime $y\ll k\log(2k)$, [Mertens' estimates](https://math.mit.edu/classes/18.785/2016fa/ProblemSet9.pdf)
give $\prod_{3\le p\le y}(1-1/p)\gg 1/\log y$ and
$\sum_{3\le p\le y}\log p/(p-1)=\log y+O(1)$, as required.

For the square hypothesis in #870 and #871, at $p\equiv1\bmod n$
the change from $R_d$ to $E_d$ removes twice the minimum at each
conjugate pair. Thus if the full product is square then $U$ is
square. The estimate forces a large *square* in that case. It still
allows repetition at one place and pairing across distinct places.
It gives no positivity statement for the squarefree kernel.

## 2. A lattice of exponent tables

Choose a list of distinct odd prime divisors $\ell_i$ of $\varphi(d)$,
one subgroup generator $u_i$ of order $\ell_i$ for each, and sizes
$2\le s_i\le \ell_i$. We first hold the list length and **sizes** fixed.
Put
$$
 T=\prod_i\{0,\ldots,s_i-1\},\quad D=\prod_i s_i,\quad
 r=\prod_i(s_i-1),\quad t(v)=\prod_i u_i^{v_i}\pmod d .
$$
The $2D$ indices $\pm t(v)$ are distinct by coprimality and oddness.
Empty products are allowed. Let $\Lambda\subseteq\mathbb Z^T$ consist
of tables with sum zero on each coordinate line. For a fixed integer
$C>0$, let $\mathcal A=\Lambda\cap[-C,C]^T$, $M=|\mathcal A|$, and
$$
 \delta=\prod_i s_i^{1/(2(s_i-1))}.
$$
Then
$$
 \operatorname{rank}\Lambda=r,\qquad
 \operatorname{covol}(\Lambda)=\delta^r,\qquad
 M\ge (1-o(1))(2C/\delta)^r\quad(C\to\infty).                      \tag{3}
$$
In each coordinate use the $s_i-1$ vectors $e_j-e_{s_i-1}$
for $0\le j<s_i-1$. Their tensor products give an integral basis:
they prescribe the entries off all last faces, then the line sums
determine the other entries successively. The Gram matrix is the
tensor product of the matrices $I+\mathbf 1\mathbf 1^t$ of determinants
$s_i$, proving the covolume. The volume of the central $r$-section
of $[-1,1]^T$ is at least $2^r$ by
[Vaaler's theorem](https://doi.org/10.1112/blms/bdp062).
Counting lattice points by Riemann sums in the basis just given proves
(3), since the polytope has boundary of measure zero. No estimate
uniform in the dimension is used for this limit.

## 3. The cost at each prime

For $b\in\mathcal A$ let the monomial in $2D$ variables be
$$
 H_b(\mathbf X)=
 \prod_{v\in T} X_{t(v)}^{C+b_v}X_{-t(v)}^{C-b_v}.
$$
All have degree $2CD$. Form $G=\sum_b(H_b((\sigma_t z)_t))$ in $O$,
the common ideal divisor. Define
$$
 \mathcal P=\{p\ne q:\ \gcd(\operatorname{ord}_d p,2\prod_i\ell_i)=1\}.
$$
Write $E_d(\mathcal P)$ for the part on these primes.
Then
$$
  2CD\log R_d-\log\mathcal N G \ \le\ 2CD\log E_d(\mathcal P).       \tag{4}
$$

At a place $P$, set $d_x=v_P(\sigma_x z)$ and $B_x=d_x-d_{-x}$
for $x$ in the Galois group. Relative to $H_0$, the largest decrease
at $x$ equals $\max_b\sum_v b_v B_{t(v)x}$ by symmetry of $\mathcal A$.
For even residue degree, complex conjugation is in the decomposition
group because the unit group modulo $d$ is cyclic. The decrease is zero.
At $q$ there is only one place, with the same conclusion. If $\ell_i$
divides the residue degree, $\sigma_{u_i}$ fixes $P$, so $B_{t(v)x}$
is constant along direction $i$. The line sums again give zero,
even when $s_i<\ell_i$. In the other rows the decrease summed over $x$
is at most
$$
 CD\sum_x|B_x|=2CD\sum_x(d_x-\min(d_x,d_{-x})).
$$
The sum over $x$ counts each place with its residue degree, also for
the right side at every unramified prime. Multiply by $\log p$ and
sum over the finite support. The ramified contribution to the
difference is zero. This proves (4).

[LineSumHeights.lean](../../Yamamura/Research/LineSumHeights.lean)
checks the real-valued finite argument. Use the depths times $\log p$,
$w_v(x)=t(v)x$, $c(x)=-x$. Omit zero rows before summation. For each
remaining excluded prime the label map sets one coordinate to zero,
choosing a direction corresponding to a prime divisor of the residue degree.
The lemmas `dot_eq_zero` and `gain_eq_zero` handle a whole fibre,
`gain_le` and `conjugate_variation` bound an arbitrary row,
and `total_le` sums the bounds. The ideal interpretation is on paper.

## 4. Interpolating with the dimension of the exponent lattice

Here is the strengthening needed beyond an application of the
two-monomial bound of #925. Suppose $\rho>0$ satisfies
$$
                \left[e(1+\rho/r)\right]^r < M.                   \tag{5}
$$
We claim
$$
           \liminf_{d\to\infty}
     \frac{2CD\log R_d-\log\mathcal N G}{nN}\ \ge\ \rho             \tag{6}
$$
for fixed sizes and $C$. Subsequence choices in this proof are
permitted by starting on a sequence approaching the liminf.

### Specialization

Label the distinct $2D$ units by $t_j$, in the fixed order of
the signed grid. Pass to a subsequence on which $q$ is fixed or
tends to infinity and each fixed integer combination $Z^{v\cdot t}$
is eventually constant or has order tending to infinity. This is
possible by diagonal extraction using finiteness at bounded orders.
The constant combinations form a saturated subgroup of $\mathbb Z^{2D}$,
since roots of a fixed power with bounded order also have bounded order.
Their eventual values belong to $\mu_m$ for a fixed $m$ by finite
generation. Extend this character to $\mathbb Z^{2D}$ by splitting
the free quotient. Denote its values on the coordinate vectors by
$\eta_j$. Choose an integral linear functional on the quotient
separating distinct images of these vectors from one another and
from zero, by avoiding finitely many hyperplanes. Write its values
as $c_j$. All $c_j\ne0$ since the individual orders diverge, and the
pairs $(c_j,\eta_j)$ are distinct by the distinctness of the $t_j$.

For any fixed polynomial $P$ over $\mathbb Q$,
$$
 P((\eta_j Y^{c_j})_j)\ne0
 \quad\Longrightarrow\quad P((Z^{t_j})_j)\ne0\quad\text{eventually}.   \tag{7}
$$
Group its monomials by the constant-combination subgroup. Within
each group the same ratios occur in both substitutions. At least
one coefficient after grouping is nonzero. If $q$ is fixed, choose
a fixed $h\ge1$ with $m\mid q^h$. Representatives of different
groups have exponents distinct modulo $q^{a-h}$ eventually, and
$1,Z,\ldots,Z^{q^{a-h}-1}$ are a basis over $\mathbb Q(\zeta_{q^h})$.
If $q\to\infty$ then $m=1$. A nonzero polynomial of degree less than
$d$ divisible by $\Phi_d$ must have at least $q$ terms, by the explicit
prime-power cyclotomic formula. Reduce the exponents modulo $d$ to
finish (7).

Choose distinct increasing primes $w_i$ larger than all $|c_j|$, $m$,
and also larger than $q$ if the base is fixed, taking consecutive
primes after that threshold. Each fixed initial segment gives units
modulo $d$ eventually. The pairs $(w_i c_j,\eta_j^{w_i})$ are
distinct, since the large primes in the first component separate
different blocks and the powers on $\mu_m$ are invertible.
Moreover $\sum_{i\le b}w_i=O(b^2\log(2b))$.

### Counting conditions

Use $b$ blocks of variables $X_{i,t}$. Choose a polynomial $P$ in
the $M^b$ distinct monomials $\prod_{i\le b} H_{a_i}(\mathbf X_i)$
where $a_i\in\mathcal A$. For each $1\le j\le J$ fixed, impose
vanishing to order $s=\lfloor b\rho\rfloor$ around the array
$$
                  X_{i,t}=j!\,f_j(Y_t^{w_i})
$$
as identities in the $2D$ variables $Y_t$. Use multiplicative Taylor
coordinates, replacing each displayed entry by itself times
$1+U_{i,t}$. Require all coefficients of total $U$-degree $<s$ to vanish.

For a monomial with exponent vector $\beta$, the coefficient of
$U^\alpha$ is its evaluated monomial times
$\prod_\lambda\binom{\beta_\lambda}{\alpha_\lambda}$. The latter
is a polynomial of total degree $|\alpha|$ on the $br$ free coordinates
of the tables. This works for both signs $C\pm a_{i,v}$.
For a **fixed** power of $\mathbf Y$ the evaluated coefficient only
scales the corresponding column, independently of $\alpha$. Thus the
number of independent rows for that power is at most
$\binom{br+s-1}{br}$, by the dimension of polynomials of degree
less than $s$ in $br$ variables. The number of powers is polynomial
in $b$ since the total degree is at most $2CDJ\sum w_i$ in a fixed
number of variables. The rank of all conditions is at most
$$
 O_J(\operatorname{poly}(b))\binom{br+s-1}{br}
 \le O_J(\operatorname{poly}(b))\left[e(1+\rho/r)\right]^{br}
 < M^b
$$
for large $b$, by (5). Fix such a $b$ and take a nonzero solution
over $\mathbb Q$, clearing denominators. The point of this count is
that increasing $C$ can increase $s/b$ linearly in $C$.

### Nonvanishing and norms

For some fixed $j_*>J$, the evaluation at the comparison array is
nonzero after substituting $Y_t=\eta_tY^{c_t}$. Indeed §5 of
[#925](https://github.com/porarrirr/yamamura-conjecture/blob/6459dc3bf962c5d6269a9a1c1fbf554ac56fbdcd/research/strategies/multilinear-harmonic-bands.md)
applies to the distinct pairs just constructed, with $j_*$ restricted
to multiples of $m$. The factorial is a common nonzero scalar by
homogeneity. For clarity, the sequence argument is as follows.

Over $\mathbb C(Y)(h,T)$, substitute $T=Y^{mh}$ at positive integers
$h$. Every nonzero rational function is defined and nonzero eventually,
by separation of the $Y$-degrees for distinct powers of $T$ after
clearing denominators. The shift $h\mapsto h+1,\ T\mapsto Y^mT$
has constants $\mathbb C(Y)$ by expanding in $T$ at zero: a nonzero
rational coefficient in $h$ has shift ratio tending to one and a
periodic rational function is constant. For the sequences
$f_{mh}(\eta Y^c)$ the increments are
$T^c\sum_{u=1}^m\eta^uY^{cu}/(mh+u)$. No nonzero constant linear
combination of increments is the shift difference of a rational
function. In the coefficient of $T^c$, each orbit of finite poles
under integer translation would have at most one pole on the increment
side and either zero or at least two on the other side, from the two
extreme translates. Vandermonde in the distinct $\eta$ then forces
all coefficients to vanish. A monic eventual polynomial relation of
least graded lexicographic leading monomial, shifted with these increments
and subtracted from itself, would give a smaller relation unless the
difference were the zero polynomial. In the latter case its top part
has constant coefficients. Comparing one degree lower gives the
forbidden shift difference from a nonzero partial derivative of the
top part. This proves the required sequence claim in characteristic zero.

By (7), at $j_*$ the resulting algebraic integer with $Y_t=Z^t$
is nonzero eventually. All its conjugates are bounded by a fixed
constant. At primes $n/(j+1)<p\le n/j$ with $j\le J$ or $j=j_*$,
exclude $p=q$. For large $n$ we have $p^2>n$ and
$$
                 A(Z^{tw_i})\equiv
       \frac{L}{p\,j!}\,\sigma_p(j! f_j(Z^{tw_i}))\pmod{pO}.
$$
The scalar is a unit there. Keep only primes where all comparison
entries are units at every place. For $d\le\sqrt n$, the log loss
is $O_j(N)$ from the nonzero norm of $j!f_j(Z)$, nonzero since
$N>j$ eventually. For $d>\sqrt n$ the excluded primes have order
at most $j$ modulo $d$, hence lie in at most $\sum_{i\le j}i$
residue classes by cyclicity. This loses $O_j((1+n/d)\log n)$.
Thus the product $P_j$ of retained primes satisfies
$\log P_j=(1/(j(j+1))+o(1))n$.

Set $\theta=P((\sigma_{w_i t}z)_{i,t})$. If it were zero, the
nonzero comparison integer for $j_*$ would belong to $P_{j_*}O$
by applying $\sigma_p^{-1}$ for each retained prime and removing
the unit scalar. Its conjugate bounds preclude that. For $j\le J$
the multiplicative Taylor coordinates are in $pO_{(p)}$ after
removing the common scalar and the translate. Hence
$\theta\in p^sO$. Each monomial also lies in $\prod_i\sigma_{w_i}G$,
coprime to those retained primes. Norms and the archimedean bound
$|\sigma\theta|\le\|P\|_1(L(1+\sum_{h\le n}1/h))^{2CDb}$
give
$$
 \liminf\frac{2CD\log R_d-\log\mathcal N G}{nN}
        \ge \frac{\lfloor b\rho\rfloor}{b}\left(1-\frac1{J+1}\right).
$$
Let $b$ and then $J$ tend to infinity after taking the liminf.
This proves (6).

## 5. The limit in the table width

By (3), for any fixed $\varepsilon\in(0,1)$ and all sufficiently
large $C$, (5) holds with
$\rho=(1-\varepsilon)2Cr/(e\delta)$. Combining (4) and (6), and
then sending $\varepsilon$ to zero, gives
$$
 \liminf\frac{\log E_d(\mathcal P)}{nN}
      \ge \frac{r}{eD\delta}=\frac1e\prod_i h(s_i).                  \tag{8}
$$
Take all odd prime divisors of $\varphi(d)$, so $\mathcal P$
consists precisely of the completely split primes. With a fixed cap
$H\ge3$ choose $s_i=\min(\ell_i,H)$. There are finitely many size
lists under the hypothesis of (1). The error from replacing $h(s_i)$
by $h(\ell_i)$ is at most $k(1-h(H))$. Send $H$ to infinity after
the liminf. This proves (1) and completes (2).

## 6. A whole upper group at a fixed odd cofactor

This also handles the following cancellation before taking rational
norms, related to the independent conjugations in
[#935](https://github.com/porarrirr/yamamura-conjecture/pull/935).
Fix an odd integer $b\ge1$, let $B=b^2$, $Q=q^{2\nu}$, $q\nmid B$,
$n=BQ$, $\nu\ge1$, and now use $K=\mathbb Q(Z)$, $Z=\zeta_Q$.
For **each** $v\mid B$ choose an arbitrary unit $r_v\bmod Q$.
For any nonempty subset $S$ of the divisors of $B$ form
$$
 z_S=\prod_{v\in S}\prod_{\operatorname{ord}(\xi)=v} A(Z^{r_v}\xi)
 \ \in O_K,\qquad
 F_S=\mathcal N\big((z_S)((z_S)+(\bar z_S))^{-1}\big).
$$
The inner product is a relative norm. Its rational norm is $R_{Qv}$
since $Q$ and $v$ are coprime. The exponents $r_v$ affect the
common part deleted in $F_S$. For $V=\prod_{d\mid n,\ d>1,\ Q\nmid d}R_d$
put $U_S=(F_S)_{[Q]}/\gcd((F_S)_{[Q]},V)$. Uniformly in $S$, the
orientations $r_v$ and $\nu$, for $\omega(q-1)\le k$ and $q\to\infty$,
$$
 \frac{\log U_S}{n^2}
 \ge\frac1{eB}\prod_{\substack{\ell\mid q-1\\\ell\ {\rm odd\ prime}}}h(\ell)
       -o_{b,k}(1).                                                  \tag{9}
$$
When $S$ contains all divisors, squareness of the full conductor
product forces $U_S$ square for **every** orientation. For a smaller
$S$ this implication needs squareness of $V\prod_{v\in S}R_{Qv}$.

To check the interpolation, take $d=Q$ in §§2–5 and work with $z_S$.
The finite inequality (4) is unchanged with $R_d$ replaced by
$\prod_{v\in S}R_{Qv}$ and $E_d$ by $F_S$. Fix $S$ on the subsequence.
In the polynomial of §4 replace each variable at a signed index $t$
by the product of $s_0=\sum_{v\in S}\varphi(v)$ variables at
$$
                         Z^{t r_v}\xi,\qquad
             v\in S,\quad \operatorname{ord}(\xi)=v .
$$
These sets of roots are disjoint for different $t$ by the coprime
orders and the unit condition. They all have order at least $Q$.
The exponents on the expanded variables are still affine in exactly
the same $L_0r$ free coordinates for $L_0$ interpolation blocks
(writing $L_0$ for the block count of §4).
The total degree per block is multiplied by $s_0$, a fixed constant,
and the exponent arrays are still distinct.

For (7) adjoin $\mu_B$ to the constants, extending the character by the
fixed twists $\xi$. More explicitly, take a common primitive $B$th root
and represent each term as its fixed power times $Z^{a_j}$, using
the new list of exponents $a_j=t r_v$. Apply the saturated-subgroup
argument to the latter list. Equal $a_j$ are allowed since different
twists give different pairs. The independence over $\mathbb Q(\mu_B)$
in (7) follows from $[\mathbb Q(\mu_{BQ}):\mathbb Q(\mu_B)]=\varphi(Q)$.
Enlarge $m$ by taking its least common multiple with $B$ and choose the
block primes greater than $m$. In the band argument all roots of the
same order $Qv$ give the same degree test. The finitely many orders
are comparable with $n$, so the discarded primes have total log weight
$o(n)$. The products after powering by $w_i$ and by the band prime
are in $K$ since these powers permute the primitive twists.
Divisibility in $\mathbb Q(\mu_{BQ})$ descends to $O_K$ by intersection,
or by applying integrality to the quotient by a rational integer.
The extra degree factor $s_0$ is present in both the common ideal
calculation and the archimedean bound, so (6) still gives $\rho$.
This yields (8) with denominator $n\varphi(Q)$. Finally every lower
conductor divides $n/q$ and $\log V\le (1+o(1))n^2/q$, proving (9).

For example if $b=3$, $q\ne3$, this combines $Q,3Q,9Q$ with
independent orientations. The only contribution subtracted at the end
comes from divisors of $9Q/q$. Neither the assertion nor the argument
requires the three individual rational squareclasses to be distinct.

## 7. Reproduction and limits

Use Lean 4.36.0 with the committed Mathlib pin, Python 3.12.16 and SymPy
1.14.0 from the repository root.

```sh
lake exe cache get
lake build Yamamura.Research.LineSumHeights
python3 Yamamura/Research/check_line_sum_heights.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/line-sums.json
```

The script checks the tensor basis and Gram determinant, including
empty and three-dimensional grids. For one three-cell line and $C=3$
it checks the Taylor row space through degree four on all 37 tables.
The 210 rows span the same 15-dimensional space as the free-coordinate
moments. It also checks (4)'s finite calculation on one nonnegative
coset-constant test profile per possible Frobenius in six grids at
$d=9,25,49,31,31,121$ (238 rows). This last test uses artificial
depths. No search over residual roots or numerical cutoff for (1) is
asserted. The first missing arithmetic step is to rule out an even
total at every prime after removing all the indicated overlaps,
including the case where the original layers were squares separately.
