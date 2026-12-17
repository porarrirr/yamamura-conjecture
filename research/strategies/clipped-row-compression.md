# Ordinary shifts for harmonic rows of two different lengths

Mathematical research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871#issuecomment-7802335290),
towards `odd-composite-witness`.
[Lean proof of the rank step](../../Yamamura/Research/ClippedRowRank.lean) ·
[Exact checks](../../Yamamura/Research/check_clipped_row_compression.py).

For $b\ge t\ge3$ define
$$
 H_b(X)=\sum_{i=1}^b X^i/i,\qquad
 P_i(Y)=\sum_{j\ge0,\ i+tj\le b}Y^j/(i+tj)\quad(1\le i\le t),
 \qquad u=\lceil b/t\rceil .
$$
Write $\delta_p$ for the degree of the gcd of **all** $P_i$ over
$\mathbf{F}_p$, for each prime $p>b$. The following is a paper claim.

$$
 \sum_{p>b}\delta_p\log p\ \le\ \log C(b,t)
 \ \ll\ \frac{u^2}{t}\log(2t)
 \ \ll\ \frac{b^2}{t^3}\log(2t).                    \tag{1}
$$

Here $C$ is a single positive integer. The degree counts multiplicities.
There is no restriction on the order of a common root $y$, and $t$ need
not divide $b$. Indeed $P_i(y)=0$ for every $i$ iff $X^t-y$ divides $H_b$
for $y\ne0$, by reduction in the basis $X,\dots,X^t$. In particular
a whole fibre over an element of degree $g$ costs at least $g\log p$.
This gives no estimate for a fibre with just one vanishing point.

The two-row method of [#557](https://github.com/porarrirr/yamamura-conjecture/blob/16335242356559ace796a2170b7daab85fda2c13/research/strategies/bertrand-harmonic-row-resultants.md)
gives a nonzero resultant with the direct height bound $O(u^2\log(2b))$.
We use its auxiliary prime. The boundary elimination in
[#911](https://github.com/porarrirr/yamamura-conjecture/blob/bbb3a2eedc2eb79fc580648b7e585b9c53991be9/research/strategies/periodic-cauchy-fibres.md)
works with cyclic shifts and prescribed roots of unity for $1+H_n$.
We work with ordinary shifts in a growing space for the leading digit $H_b$.
The extra column at one end and the missing coefficients in the shorter
rows both enter the dimension estimate.

## 1. Reaching full rank

Write $b=At+c$ with $0\le c<t$. The two lengths are $A+1$ and $A$.
A common zero forces $c\le A$ and $t-c\le A-1$. In fact, for each group
of length $l$, clear the denominator of
$\sum_{j<l}y^j/(Z+tj)$ by $\prod_{j<l}(Z+tj)$. The resulting polynomial
has degree at most $l-1$, is nonzero at zero and vanishes at every index
$i$ of that group. All these indices and poles are distinct within their
respective sets and the evaluated denominators lie in $[1,b]$. Ignore an
empty group. Thus
$$
 t+1\le 2A,\qquad t(t+1)\le 2b.                        \tag{2}
$$
If the first inequality fails take $C=1$. Henceforth $t<2u$ and $u\ge2$.

Take a prime $b/2<Q\le b$ by Bertrand. Clear each row by the lcm of its
own denominators. Exactly one row contains $Q$ and becomes a nonzero
monomial modulo $Q$. Every other row has both endpoints nonzero modulo
$Q$. Pair the distinguished row with a different one so that at least
one of the two has degree $u-1$ over $\mathbf Q$. This is possible even
if the distinguished row is the unique longest one. Homogenizing each
to its own degree gives no common projective zero modulo $Q$, including
at infinity. The resultant is nonzero. Call the maximal degree row $f$
and the other $g$.

Over $\mathbf Q$ let $S_j$ be the span of $Y^sP_i$ for $0\le s\le j$,
all $i$, with dimension $r_j\le u+j$. It has the following properties.

* Since $S_{j+1}=S_j+YS_j$ and $YS_j\subseteq S_{j+1}\cap YS_{j+1}$,
  injectivity of multiplication by $Y$ gives $r_{j+2}+r_j\le2r_{j+1}$.
* Eventually $r_N=u+N$. Divide a polynomial of degree below $u+N$
  by $f$ and express the remainder times $1$ using a fixed Bézout
  relation on $f,g$. The quotient has degree at most $N$ and the
  coefficient degrees in the remainder part are bounded independently of $N$.
* Set $k=\lfloor(u-1)/(t+1)\rfloor$. In the matrix at shift $k$ the
  coefficient columns $k,\dots,u-2$ have entries $1/(r+t l)$ for
  node $r=i-ts$ and column $l$. Every row contributes in this range.
  Nodes are distinct and $(k+1)t\ge u-1-k$. The Cauchy determinant
  formula gives $r_k\ge u-1-k$.

Consequently at $k$ the dimension deficit is at most $2k+1$. As long
as there is a deficit the next increment is at least two, since otherwise
the nonincreasing increments can never catch up. At
$h=3k+1$ the span has dimension $u+h$. Here $h\le u-1$, directly for
$k=0$ and by $u-1\ge4k$ otherwise.

`ClippedRowRank.polynomial_fill` proves this last inference in Lean,
including the Bézout and concavity arguments. Its inputs include the
shift recursion, coprime pair, degree bound and initial rank inequality.
The construction of those data for the harmonic rows, determinants,
height bounds and arithmetic applications below remain paper arguments.

## 2. Compressing the determinant

Put $m=u-1-h$. Use the $m$ largest nodes $t,t-1,\dots,t-m+1$ as
base rows. On the central columns $h,\dots,u-2$ these give an invertible
Cauchy matrix $A_0$. Extend the base rows to an invertible square matrix
$T$ of size $u+h$ by selecting $2h+1$ more of the actual shifted rows.
Modulo every $p>b$ all rows belong to the space of multiples of the gcd
in degree less than $u+h$. Therefore
$v_p(\det T)\ge\delta_p$, by lifting row reduction over $\mathbf{F}_p$
to invertible operations over $\mathbf Z_{(p)}$.

For each additional node $r$ let $E$ consist of the base nodes and $r$.
Replace that row by the sum over $i\in E$ of the old rows with weights
$$
 \lambda_i(E)=
 \frac{\prod_{l=h}^{u-2}(i+t l)}{\prod_{v\in E,\ v\ne i}(i-v)}.
$$
The central columns vanish by Lagrange interpolation of polynomials
of degree $m-1$. Write $B_0$ for the remaining square block of size $2h+1$.
Up to sign
$$
 \det A_0\det B_0=\det T\prod_r\lambda_r(E_r).
$$
For $m>0$, $\Delta=(h+1)t\le(u-1)t<b$, so all node differences,
central numerators and Vandermonde differences for the central columns
are units at $p>b$. Thus $v_p(\det B_0)\ge\delta_p$.
For $m=0$ take $B_0=T$ with all weights one.

Let $L_s=\operatorname{lcm}(1,\ldots,s)$, $l=\min(b,\Delta)$ and put
$$
 D_0=L_\Delta\prod_{\ell\mid t,\ \ell\ {\rm prime}}\ell^{v_\ell(\Delta!)},
 \qquad D_1=L_l^2\binom{b}{l}.
$$

* $D_0$ clears every weight. For a prime $\ell\mid t$ the denominator
  divides $\Delta!$, by taking the factorials of the distances to
  the two endpoints of the full node interval. For $\ell\nmid t$ its
  valuation is at most $v_\ell(m!)+\lfloor\log_\ell\Delta\rfloor$.
  For an extra node the differences are $m$ consecutive integers.
  For a base node the differences with the other base nodes divide
  $(m-1)!$ in product and there is one more difference. The numerator
  gains at least $v_\ell(m!)$ by counting multiples of each prime
  power in a progression of step $t$.
* The nonzero entries in the boundary columns have denominators
  in $[1,l]$ or $[b-l+1,b]$, since the right columns start at $u-1$.
  The product of the last $l$ integers is $l!\binom bl$.
  Remove any one of the last $l$ integers. For each prime power
  $q$ dividing the removed integer, at least
  $\lfloor l/q\rfloor-1$ multiples remain, and for other prime powers
  at least $\lfloor l/q\rfloor$ remain. Thus for each prime the deficit
  relative to $l!$ is at most $\lfloor\log_\ell l\rfloor$.
  It follows that $L_l\binom bl$ clears these denominators and $D_1$
  suffices.

Take $C=|\det(D_0D_1 B_0)|$. This integer is nonzero and contains
the required prime powers. For the size bound use
$u\le l\le\Delta\le3u+2t\le7u$ and
$2h+1\le6u/t+3\le12u/t$.
The elementary Chebyshev bound $\log L_s=O(s)$ follows by bounding
$L_s/L_{\lceil s/2\rceil}$ by $\binom{s}{\lfloor s/2\rfloor}$
and iterating. Also
$\sum_{\ell\mid t}v_\ell(\Delta!)\log\ell\le\Delta\log t$
over prime divisors, and $\binom bl\le(eb/l)^l\le(et)^l$.
Each weight has absolute value at most $b^m2^m/m!$ by distinct
integer differences, at most $(2et)^u$ for $m\le u$.
Each entry of $D_0D_1 B_0$ thus has logarithmic height $O(u\log(2t))$.
Hadamard gives (1).

## 3. All small prime divisors in two congruence classes

Let $n$ be odd, $1<d\mid n$, $B=n/d$, and
$R_d=\operatorname{Res}(\Phi_d,L_n(1+H_n))$.
Suppose $p\le n$ is a prime divisor of $R_d$, $p\nmid d$, and
$p\equiv\sigma\bmod\operatorname{rad}(d)$ with $\sigma=1$ or $-1$.
We prove
$$
 p\not\equiv1\bmod d
 \quad\Longrightarrow\quad
 a^2w\log p\ll B^2\log(2w),\qquad
 D=(d,p-\sigma),\quad w=d/D,\quad a=(p-\sigma)/D.          \tag{3}
$$
In particular the assertion concerns **positive valuations of either parity**.

Take $p^e\le n<p^{e+1}$ and $b=\lfloor n/p^e\rfloor$. Reduction modulo
$p$ gives a unit times $H_b(X)^{p^e}$, by retaining only indices divisible
by $p^e$. Hence some $x$ of order $d$ satisfies $H_b(x)=0$ and $b\ge2$.
In particular $p\ne2$. Also $D\ge3$ and $a$ is positive and even.
At each prime dividing $d$, lifting the exponent in $p^j-1$ for the plus
sign and $p^{2j}-1$ for the minus sign gives
$\operatorname{ord}_d(p)=w$ or $2w$, respectively. The degree of $x^w$
is one or two, respectively, since it has order $D$. Over that field
the orbit of $x$ fills the whole fibre of size $w$.

For $w>1$ we have $b>w$ by the degree of $H_b/X$, and (1) yields
$\log p\ll b^2\log(2w)/w^3$. For $w=1$ in (3) only the minus sign
is possible. Then $x^p=x^{-1}$, so $p$ divides the resultant of
$L_bH_b/X$ and its reciprocal. This resultant is nonzero. In fact if
$|z|\le1$ is a zero of $H_b/X$, multiplication by $1-z$ gives
$$
 1=\sum_{j=1}^{b-1}\frac{z^j}{j(j+1)}+\frac{z^b}b.
$$
The weights sum to one, forcing $z=1$, which is impossible over
$\mathbf C$. The Sylvester matrix and $\log L_b=O(b)$ give
$\log p\ll b^2$. In both cases substitute
$$
 p\ge(5/6)aD>D,\qquad b\le n/p\le (6/5)Bw/a
$$
to obtain (3). Independently of the sign and including the split case,
(2) or $w=1$ gives
$$
 w+1\le (12/5)B/a,\quad w\le(6/5)B,\quad p>n/(2B^2).       \tag{4}
$$

In particular for $B\le c_0\sqrt{\log n}$, with a sufficiently small
absolute $c_0>0$, every such prime splits completely modulo $d$.
Indeed $\log p\ge\tfrac12\log n$ for large $n$ by (4), and
$\log(2w)/w$ is bounded. Smaller $n$ are covered by decreasing $c_0$.

For $n=3^K$ this handles **every** $p\le n$ dividing $R_d$.
At $p=3$ the leading digit is one, giving a monomial and hence a unit
resultant even for $3\mid d$. Every other odd prime has one of the
required signs. For $1\le Y\le n^{1/2-\varepsilon}$ the number of
distinct nonsplit primes (counting a prime if nonsplit for at least
one relevant $d$) across $B\le Y$ is
$$
 O_\varepsilon\left(Y/\sqrt{\log n}\right).             \tag{5}
$$
Indeed $\log p\gg_\varepsilon\log n$ for large $n$. For fixed $B,w$
there are at most $O_\varepsilon(B\sqrt{\log(2w)/(w\log n)})$
choices of $a$ per sign. Sum first over powers $w=3^j$, using
$\sum_{j\ge0}\sqrt{(j+1)/3^j}<\infty$, then over powers $B$.
The split candidates have the form $1+ad$ and contribute $O(Y)$
possible integers. Compare [#988](https://github.com/porarrirr/yamamura-conjecture/blob/198bc37da42d237b3a547489c6c96d834df3cf32/research/strategies/ternary-conductor-rank.md)
for an $O(Y)$ list for odd valuations and
[#1011](https://github.com/porarrirr/yamamura-conjecture/blob/603e38596d75013b34aac111e40f496dfc380181/research/strategies/actual-relative-degree.md)
for a relative-order bound and the absence of *all* small divisors
in the first two rows.

## 4. An explicit cut with no upper bound on the exponent

For **every $K\ge17$**, $n=3^K$, $r=0,\ldots,4$, put
$B=3^r$ and $d=n/B$. Every prime $p\le n$ dividing $R_d$ is
$$
 p=1+ad,\qquad 2\le a\le B/2,\quad a\text{ even}.          \tag{6}
$$
This uses a finite computation with ordinary pair resultants in place
of the asymptotic constant in (1).

By (4), $w=3^j\le B$, $j\le r$, $a\le2B$, and $3\nmid a$ if $j>0$.
Now $D=3^{K-r-j}>Bw+1$ and $(2D-1)^2>n$ since $r+j\le8$.
Thus $e=1$ and
$$
 b=\left\lfloor\frac{BwD}{aD+\sigma}\right\rfloor
  =\lfloor Bw/a\rfloor .
$$
Indeed $Bw$ is odd and $a$ even, so the distance in the numerator to
either adjacent multiple of $a$ is at least one before multiplication
by $D$. The quotient and the next integer are both smaller than $D$.
For the split sign at $w=1$, $b\ge2$ gives (6).

For each remaining triple $(j,a,\sigma)$ with $b\ge2$ and
$w(w+1)\le2b$ we compute a nonzero integer $z$ divisible by $p$.
Use the reciprocal resultant of section 3 when $w=1$. Otherwise take the
gcd of the two resultants of row 1 with rows 2 and 3, clearing each
row by its own lcm. The script asserts nonvanishing on the entire
finite list. Remove all factors supported on primes $\le b$, preserving
divisibility by $p$. As $K$ increases by one, $D$ triples with the
same $z$. Test divisibility until $aD+\sigma>z$. There are **zero**
divisibilities, even without requiring primality of each test integer.

| $B$ | Nonsplit triples | Divisions tested | Maximum bit length of stripped $z$ |
|---:|---:|---:|---:|
| 1 | 0 | 0 | 0 |
| 3 | 0 | 0 | 0 |
| 9 | 6 | 0 | 18 |
| 27 | 18 | 208 | 335 |
| 81 | 64 | 2864 | 3249 |

Run `python3 Yamamura/Research/check_clipped_row_compression.py`
(CPython 3.12.16, standard library, assertions enabled). Separately the
script constructs (1), checks the block determinant identity and integral
entries whenever (2) permits, and compares with a polynomial gcd for
$t=3,5,7,9$, $t\le b\le55$, every prime $b<p<200$. Across 7,176
comparisons the only positive degree is $(b,t,p,\delta_p)=(10,3,11,1)$.
This last test checks the implementation on small inputs.

### When the top four retain their square classes above the degree

Suppose $K\ge17$ and $K\bmod12\in\{2,4,6,8\}$. Put $d=3^{K-3}$.
Then for **every subset** of the four rows with conductors
$d,3d,9d,27d$, the product $N$ is a square if and only if
$v_p(N)$ is even for every $p>n$. Thus restriction to primes above
the degree preserves the rank of these four rows. This strengthens
the three-row argument of [#988, section 2](https://github.com/porarrirr/yamamura-conjecture/blob/198bc37da42d237b3a547489c6c96d834df3cf32/research/strategies/ternary-conductor-rank.md)
on four of the six even residue classes. It does not assert rank four.

First $N\equiv1\bmod8$. To see this for a single row of conductor
$D\in\{d,3d,9d,27d\}$, put $M=2^{\lfloor\log_2 n\rfloor}$ and
$c=L_n/M$ odd. For each primitive $D$-th root $\zeta$, working at 2,
$
 \frac{L_n(1+H_n(\zeta))}{c\zeta^M}
 \equiv 1+2U(\zeta)+4V(\zeta)\pmod8,\qquad
 U(\zeta)=\zeta^{-M/2}+\frac{[3M/2\le n]}{3}\zeta^{M/2}.
$
Here $V$ is the sum of $\zeta^{(j-4)M/4}/j$ over odd $j$ with
$1\le j\le7$ and $jM/4\le n$. The constant term is zero modulo 8
after normalization since $8\mid M$. Each nonconstant term in
$U,V,U^2$ sums to zero over the primitive roots. Indeed its exponent
is not divisible by $D/3$ and the sum is the difference of the sums
over all $D$-th and $(D/3)$-th roots. Thus
$
 \sum U=\sum V=0,\qquad
 \sum_{\zeta<\xi}U(\zeta)U(\xi)
 =-\tfrac12\sum U^2=-[3M/2\le n]\varphi(D)/3
$
for any ordering. The last quantity is even. The product of the leading
factors is $c^{\varphi(D)}\equiv1\bmod8$. This proves the congruence
by expanding through degree two in the correction terms.

Assume all valuations above $n$ are even. The resultants are positive
by conjugate pairing and nonvanishing. By (6), their possible prime
factors up to $n$ are $p_a=1+ad$ for even $2\le a\le12$. For $a=10,12$
the only possible row has leading digit two (also for the occurrence
of $a=12$ at conductor $3d$). The root would be $-2$, which has
nonsquare character because $d\equiv3\bmod8$ and $p_a\equiv7,5\bmod8$,
respectively. It cannot have odd order.

If $p_8$ occurs, the digit is three. A nonzero root requires
$2x^2+3x+6=0$ over $\mathbf F_{p_8}$ since $d\mid p_8-1$.
Then $-39$ is a square there, and $(-3/p_8)=1$ since $p_8\equiv1\bmod3$.
Quadratic reciprocity gives that $p_8$ is a square modulo 13. The
following table rules this factor out in all four cases, and rules out
at least one of $p_2,p_4$. All listed divisors are proper.

| $K\bmod12$ | Exclusion for $p_8$ | Another exclusion |
|---:|---|---|
| 2 | $p_8\equiv8\bmod13$, a nonsquare | $5\mid p_2$ |
| 4 | $5\mid p_8$ | $13\mid p_4$ |
| 6 | $7\mid p_8$ | $5\mid p_2$ |
| 8 | $5\mid p_8$ | $7\mid p_4$ |

The remaining squarefree part could contain $p_6\equiv3\bmod8$ and
at most one of $p_2\equiv7$, $p_4\equiv5\bmod8$. No nonempty
subproduct is 1 modulo 8. Since $N$ is odd, its square multiplier
is 1 modulo 8, so the squarefree part is empty. The reverse implication
is immediate.

[`TernaryFour.square_of_top_four`](../../Yamamura/Research/TernaryFour.lean)
checks the table and the last implication from a decomposition as
a square times the four optional factors, the square test modulo 13
on the last factor and $N\equiv1\bmod8$. The reduction to these inputs,
including the cyclotomic expansion and reciprocity, is a paper argument.

## 5. Removing the split candidates on many exponents

Here is a consequence of `clipped-split` which also controls products.
Fix a positive integer $H$ and an infinite arithmetic progression of
positive even exponents. For any $0<\eta<1$ there is $c>0$ such that,
for every sufficiently large $X$, at least $X^{1-\eta}$ of its members
$K\le X$ have all the following properties at $n=3^K$.

1. Every $R_{n/B}$ with $B=3^r\le c\log X$ has **no prime divisor
   at most $n$**. This includes even valuations.
2. At second-band primes $p\ge5$ ($2p^e<n<3p^e$ for some $e\ge1$),
   all $2^{2H+1}$ simultaneous Legendre sign patterns occur on
   $$
    R_{3^i}\ (1\le i\le H),\qquad R_{n/3^r}\ (0\le r<H),
    \qquad V_n=\prod_{1<d\mid n}R_d .
   $$
3. The degree is in the strict binary interval
   $3M/2<n<7M/4$, $M$ the largest power of two below $n$.

Consequently the displayed classes are independent over $\mathbf F_2$
in rational square classes. Every nonempty product of the **top $H$**
has odd valuation at some prime **above the degree**, by property 1
and sign separation. The full product gives the nonsquare discriminant
and hence the symmetric group by the
[conductor identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
and [odd-square bridge](../../Yamamura/Research/OddSquareGalois.lean).
The independence assertion uses fixed $H$. The support assertion
uses a growing number of rows. No Riemann hypothesis is used.

Compare [#1021, sections 5–6](https://github.com/porarrirr/yamamura-conjecture/blob/5ee5e5c14f69d396ab960f9e287abe7ffe716339/research/strategies/binary-split-rows.md)
for moving blocks with growing rank and for relative norms. Here the block
starts at the highest conductor and all prescribed signs also include the
lowest conductors and the product, in any given progression. Using (3)
before forcing compositeness leaves only split candidates, and allows
all valuations to be excluded through the degree for the stated range.

### Obtaining one exponent with all the signs

We detail the finite-prime argument to specify the inputs. Compare
the [six-exponentials method in #702](https://github.com/porarrirr/yamamura-conjecture/blob/213ce6f1c9b418bfcd0dec3cc670595412f10bf4/research/strategies/exponent-density-six-exponentials.md)
and [period transfer in #999](https://github.com/porarrirr/yamamura-conjecture/blob/996e14f813c68ab5541f1c1285c153b87e4e2000/research/strategies/prime-power-period-transfer.md).

Choose $K_*>2H$ in the progression. Put
$$
 b_j=\Phi_{3^j}(-2)=x^2-x+1,\qquad x=2^{3^{j-1}}.
$$
Here $b_1=3$. For $j\ge2$ we have $v_3(b_j)=1$ by $x\equiv-1\bmod3$,
and $b_j/3\equiv3\bmod8$. Each such quotient therefore has an odd
prime divisor to odd exponent, private to this $j$ because away from
3 any such prime has $-2$ of order exactly $3^j$.

At a second-band prime $p\equiv2\bmod3$, the sign of $R_{3^j}$ is
that of $b_j$. Indeed modulo $p$ use the leading digit 2 reduction
from section 3. The scalar and the denominator 2 have even norm
exponents, the primitive roots have product 1, and the Frobenius
power is odd. None of these $b_j$ vanishes modulo $p$, since $3\nmid p-1$.
The sign for $V_n$ corresponds to $\prod_{j=1}^K b_j=(2^n+1)/3$.

For each requested pattern prescribe the signs on $b_1,\ldots,b_{K_*}$.
Leave one middle index to adjust the product. These prescriptions are
possible at primes $p\equiv2\bmod3$ by quadratic reciprocity and CRT.
First choose $p\bmod4$ to set $(3/p)$. Then prescribe a nonzero class
at every other prime of the $b_j$, using the private odd-exponent prime
at each $j\ge2$ to adjust its sign. By
[Dirichlet's theorem in reciprocal-sum form](https://mathdept.byu.edu/~nick/ucla/205a/205a-notes.pdf#page=50)
we can select a finite pool per pattern, with the pools disjoint,
having arbitrarily large
$\mu=\sum_p\log(3/2)/\log p$ in each pool. Fix all pools and restrict
$K$ to the progression through $K_*$ with step a common multiple of the
original step and all $\varphi(p-1)$. This preserves the upper and product
signs when the respective band is hit, since $3$ is invertible modulo
$p-1$ and the exponents $3^{K-r}$ and $3^K$ repeat there.

For $p$ in a pool the second band is a phase interval of length
$\log(3/2)/\log p$ for $K\theta_p$ modulo one, where
$\theta_p=\log 3/\log p$. Each $\theta_p$ is irrational. For fixed
$p$ there is at most one other pool prime $q$ for which
$1,\theta_p,\theta_q$ are rationally dependent. Otherwise, for three
different primes $s$ including $p$, one could write
$\theta_s=A_s\theta_p+B_s$ with rational $A_s\ne0,B_s$.
All six exponentials of products of $1,\theta_p$ with the three
$\log s$ would be algebraic, since
$\theta_p\log s=(\log3-B_s\log s)/A_s$. Both lists are rationally
independent within themselves. This contradicts the
[six exponentials theorem](https://mathworld.wolfram.com/SixExponentialsTheorem.html).

By the [Weyl criterion](https://www.epfl.ch/labs/pde/wp-content/uploads/2020/03/Lecture2.1.pdf),
individual phases and all independent pairs are equidistributed on the
restricted progression. The number of hits in each pool has limiting
mean $\mu$ and variance at most $2\mu$ (each indicator has at most one
partner with a nonzero covariance, bounded by its mean). Thus the upper
density of no hit is at most $2/\mu$. The binary interval alone has
density $\log_2(7/6)$. Choose the pools so that the sum of all miss
bounds is smaller. This gives an exponent $S$ in the progression
satisfying properties 2 and 3, well inside the finitely many required
intervals. Fix one successful prime for each pattern.

### A growing set of rows supported entirely above the degree

Let $P_0$ be the fixed step just used. Requiring $K\equiv S\bmod P_0$
and its phases for the successful primes and 2 to be sufficiently
close to those of $S$ preserves properties 2 and 3. Denote the vector of
frequencies by $\theta$, use distance modulo one in each coordinate,
and take an allowed tolerance $2\rho>0$.

Let $R=\lfloor\log_3(c\log X)\rfloor$. There exists $J$ with
$$
 R<J\le R+C_1,\qquad J\equiv S\bmod P_0,\qquad
 \|(J-S)\theta\|_\infty<\rho
$$
for a fixed $C_1$ independent of $X$. Indeed the closure of the integer
multiples of $P_0\theta$ is compact. Choose a finite $\rho$-net from
the multiples. Subtracting a net index from an arbitrary index gives
a return with bounded displacement, which gives bounded gaps.

For $0\le r\le R$ and even $2\le a\le3^r$ let $z=1+a3^{J-r}$.
These integers satisfy $1<z\le 1+3^J$ and $3\nmid z$. Put
$$
 P=P_0 L_{1+3^J}.
$$
For $K=J+Pt$ with $t\ge1$, every possible split candidate
$1+a3^{K-r}$ has the proper divisor $z$, because $\varphi(z)\mid P$.
The indicated range of $a$ covers all split primes at most $n$.
Since $\log P\le\log P_0+O(3^{C_1}c\log X)$, we can choose $c$
so that $P\le X^{\eta/3}$ once $X$ is sufficiently large.

There are $\gg_\rho T$ distinct positive $t\le T=\lfloor(X-J)/P\rfloor$
with $\|tP\theta\|_\infty<\rho$. To see this, put the first $T+1$
multiples into a fixed partition into boxes of side less than $\rho$
and take differences from the first index in the most populated box.
The constant also depends on the fixed dimension. After discarding
$K<X^{1-\eta/2}$ at least $X^{1-\eta}$ choices remain. For all these
choices, $B\le c\log X$ satisfies the small-cofactor bound in section 3
since $\log n=K\log 3$. No nonsplit prime at most $n$ occurs either.

## Remaining obligation

The sign construction deliberately produces examples detected by a
second-band prime on the full product. In particular it gives no
density claim inside the residual set. For an arbitrary residual
composite root, even in the ternary family, the missing step is an
odd valuation of the **full** product. A list of possible split primes
and the exclusion of nonsplit ones leave both repeated even valuations
and cancellation against other conductors open. No selected route
or final theorem is changed.
