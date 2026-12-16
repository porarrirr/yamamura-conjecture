# A two-factor obstruction for polynomial maps of passing inputs

Conditional paper supplement to the [unconditional affine
obstruction](affine-band-rigidity.md) for #870 and #871. Use the
same window $I_T$, definition of preserving each test, and the same
bounds $T^C$ on coefficients and $D$ on degree in each input. Assume
the splitting input (K) of the
[adaptive sieve, §§1–2](https://github.com/porarrirr/yamamura-conjecture/pull/927).
Take all common primes in $[P,2P]$ with $P=(\log T)^{200}$.

**Claim.** For $T$ sufficiently large, every nonconstant integer
polynomial preserving each of these tests is $a x_i$ for a single
input $x_i$. If even one tuple in the window has output there, it
is a projection. The same holds after discarding any $O(\sqrt P)$
primes from the family.

This treats arbitrary fixed degree in each input, including
polynomials with no input of degree one. It requires preservation
for all passing tuples at each prime separately. It gives no
contradiction at a single exceptional root.

## 1. Two independent coordinates

Set $M=2D!$ (twice the factorial of $D$). We need $\gg_D P/\log^2 P$
pairs $(p,r)$ as in §2 of the adaptive sieve, with the additional
condition $r\equiv1\bmod M$. In detail,

$$
p-1=hrs,\qquad P^{0.020}<r\le P^{0.021},\quad s>P^{0.54},
$$

where $r,s$ are distinct primes, both simple factors of $p-1$
dividing the order of $2$ modulo $p$.

To verify the extra restriction, mark only the indicated $r$'s
from the start of that argument. The normalizing sum
$\sum_r1/\varphi(r)$ now tends to
$\log(0.021/0.020)/\varphi(M)>0$ by the prime number theorem in
fixed arithmetic progressions. The short-interval estimates for
moduli $r$ and $r\ell^j$ for $\ell\ne r$ are bounds on sums of
absolute errors, so also apply to the restricted family. The
repeated-factor losses and the losses from the two order tests,
including (K), remain $o(P/\log^2 P)$. In the Brun–Titchmarsh
estimate the sum over $r$ factors out as the new normalizing sum.
Thus the normalized upper bound
$0.458+2\log(0.537/0.434)+o(1)<0.90$ on small factors is unchanged.
We use the resulting pairs before any binning.

Each $p$ has boundedly many markings. Deleting $O(\sqrt P)$ primes
leaves the stated order of magnitude. Moreover, for any nonzero
integer $b$ with $|b|\le T^C$ we may require $rs$ coprime to $b$.
Indeed $b$ has $O_C(P^{1/200})$ prime factors, and each excluded
factor $q>P^{0.020}$ accounts for $O(P/q)$ pairs since $p\equiv1\bmod q$.

Suppose $F(X,Y)$ has degree $d\ge2$ in $X$, where $Y$ denotes
all the other inputs. Choose such a pair avoiding the prime factors
of one nonzero coefficient $b$ of $X^d$ times a monomial in $Y$.
We can fix passing values for $Y$ such that the specialized polynomial
has degree $d$ modulo **both** $r$ and $s$.

Indeed freeze each $Y_i\bmod h$ at any odd class. For any prescribed
residue of $Y_i\bmod r$ the passing residues modulo $s$ have size
$(1/2+o(1))s$, by (3) of the affine argument applied at complementary
modulus $hr$. Choose the $Y_i\bmod r$ first, avoiding the zero set of
the leading coefficient modulo $r$ by the grid root bound. In the
resulting product of passing fibres modulo $s$ choose residues avoiding
its zero set modulo $s$ by the same bound. The CRT choices are
independent for each input and are all represented in $I_T$ since
$p-1<T/20$. Keep these $Y$ fixed throughout the local argument.

## 2. Rows and columns

Freeze $X$ at any odd class modulo $h$ and let $x=X\bmod r$ and
$z=X\bmod s$ vary independently. Write $A(x),B(z)$ for the
specialized polynomial modulo $r,s$ respectively. The output has
fixed class modulo $h$, odd by preservation and existence of a
passing input. Let $b_r,g_s$ be powers of $2$ obtained from the CRT
idempotents for $r,s$ modulo $p-1$, of exact orders $r,s$.
For a nonzero constant $U$ set

$$
f_{U,x}(z)=\chi_p\big(3(1+U b_r^{x^2}g_s^{z^2})\big),\qquad
L_{U,x}(z)=1_{\{f_{U,x}(z)\ge0\}}.
$$

The two frozen classes modulo $h$ give constants $U,V$ respectively.
Preservation gives the pointwise inequality

$$
L_{U,x}(z)\le L_{V,A(x)}(B(z)). \tag{1}
$$

We use two estimates, uniform in the constants and row indices.
Each row has mean $1/2+o(1)$. Two rows with $x^2\ne y^2$ in the
same matrix have

$$
\mathbb E_z (2L_{U,x}(z)-1)(2L_{U,y}(z)-1)=o(1). \tag{2}
$$

For (2) the zeros affect at most four positions. Apply the multiplier
proof of (3) of the affine argument, with $j=1$, to the product
of two signs. The two coefficients $U b_r^{x^2},U b_r^{y^2}$ differ.
For distinct fixed positive multipliers $a<c$ the off-diagonal
character sum, after the substitution $g_s^t=w^{(p-1)/s}$, has four
binomials. The two of larger degree $c^2(p-1)/s$ are separable with
disjoint root sets. Together they have more roots than the two
smaller binomials can cover, so a simple root remains. Weil's bound
after division by $(p-1)/s$ gives $O_{a,c}(\sqrt p)=o(s)$, which is
the required second-moment input. In particular distinct square rows
disagree on $(1/2+o(1))s$ positions.

## 3. A near permutation forced by preservation

Let $K(w)=\mathbb E_x (2L_{V,A(x)}(w)-1)$. Then

$$
\mathbb E_w K(w)^2\le 2d/r+o(1).
$$

Indeed for each $x$ at most $2d$ values $y$ have
$A(y)^2=A(x)^2$, and all other terms in the expanded square
satisfy (2). Since $B$ has fibres of size at most $d$,

$$
|\mathbb E_z K(B(z))|^2\le
\mathbb E_z K(B(z))^2\le d\,\mathbb E_w K(w)^2=o(1).
$$

Consequently both sides of (1) have mean $1/2+o(1)$ over $(x,z)$.
By inclusion they disagree on $o(rs)$ pairs. Call $x$ good if
the fraction of disagreements at that row is below $1/8$. All but
$o(r)$ rows are good.

If $x,y$ are good with $A(x)^2=A(y)^2$, the right sides of (1)
are identical, so their source rows disagree on less than a quarter
of the positions. By (2) this forces $x^2=y^2$. Thus for all but
$o(r)$ values $t\in\mathbb F_r$,

$$
m(t)=\#\{x:A(x)^2=t\}-\#\{x:x^2=t\}=0.
$$

In detail, the good preimages of any $t$ have size at most two.
There are $(r+1)/2$ possible square targets and $r-o(r)$ good
inputs, so only $o(r)$ square targets have fewer than two good
preimages. Adding the bad inputs changes only $o(r)$ counts and
the target zero accounts for at most one more exception.

## 4. Moment contradiction

By the marking condition $k_0=(r-1)/(2d)$ is an integer. Over
$\mathbb F_r$, with $a$ the leading coefficient of $A$, we have

$$
\sum_t m(t)t^k=\sum_x(A(x)^{2k}-x^{2k})=
\begin{cases}
0&0\le k<k_0,\\
-a^{2k_0}&k=k_0 .
\end{cases}
$$

At $k=0$ the moment counts all inputs. For the remaining exponents
sum monomials over the field. Only the top power $x^{r-1}$ at
$k=k_0$ contributes, since $d\ge2$. But a vector supported at
$N\le k_0$ distinct points whose first $N$ moments vanish is zero
by the Vandermonde determinant. Here $N=o(r)$, a contradiction.

No input of degree at least two remains. For the affine conclusion
use §1 of the affine argument. There are $\gg_D P/\log^2 P$ pairs,
each $s$ occurs in $O(P^{0.46})$ pairs, and hence the product of the
distinct $s$ exceeds $T^{2C}$. Their fibres satisfy (1) of that
argument, so a nonconstant map is a single homogeneous term as claimed.

## 5. Unconditional corollary for a fixed polynomial

Fix a nonconstant integer polynomial independently of $T$. If it
preserves every common test with $e=4$ for arbitrarily large $T$,
it is $a x_i$. The affine case is already unconditional. Otherwise
choose $d,b$ as in §1 and fix a prime $r\equiv1\bmod M$ avoiding
$b$ with $r>1024D^4$.

Use $Q=(T^2/2)^{1/4}$ and $\alpha=(4/5)^{1/4}$. In the interval
$(\alpha Q,Q]$ restrict the large-factor proof of the affine argument
to $p\equiv1\bmod r$. The total $\log(p-1)$ weight is asymptotic to
$(1-\alpha)Q/(r-1)$. The powers of $r$ contribute $o_r(Q)$ by
counting any fixed initial powers by the prime number theorem in
progressions and bounding the remaining geometric tail trivially.
For other factors $\ell^j$ use moduli $r\ell^j$ in Bombieri–Vinogradov
and $r\ell$ in Brun–Titchmarsh. Since $r$ is fixed, the normalized
bound $0.49+2\log(0.51/0.45)+o_r(1)<0.75$ is unchanged.
Thus over a quarter of the weight has $s>Q^{0.55}$.
Removing primes with $s$ absent from the order costs $o_r(Q)$.

Primes $p\equiv1\bmod r^2$ cost a fraction $1/r+o_r(1)$ of the
original weight. Those with $2^{(p-1)/r}=1\bmod p$ in the progression
cost another $1/r+o_r(1)$ by the ordinary Chebotarev density theorem
for the fixed splitting field $\mathbb Q(\zeta_r,2^{1/r})$ of degree
$r(r-1)$ (Eisenstein above $2$). A suitable pair therefore exists,
and $s$ automatically avoids $b$ for large $T$.

The grid step and (2) still hold. Keeping the $2d/r$ term in §3,
the disagreement fraction is at most $d/\sqrt{2r}+o_T(1)$.
Hence the number $J$ of bad rows is at most
$4\sqrt2\,d\sqrt r+o_T(1)<6D\sqrt r$ for this fixed $r$.
The deficit from two good preimages summed over the $(r+1)/2$
square targets is $J+1$. Thus $m$ is supported at most at
$2J+2<12D\sqrt r+2<(r-1)/(2d)$ points, again contradicting §4.
The fixed choice of $r$ uses that $b$ is independent of $T$.

## 6. Finite controls

Run with Python 3.12.16 from the repository root.

```sh
python3 Yamamura/Research/check_polynomial_band_rigidity.py
```

The [script](../../Yamamura/Research/check_polynomial_band_rigidity.py)
tests three local matrices with $p-1=2rs$, so the only odd class
modulo $h$ is fixed. It exhausts all quadratic row maps $A$ of degree
exactly two over $\mathbb F_r$. For each it verifies the top moment,
the lower bound on the support of $m$, and finds a column $z$ where
no $w$ can satisfy (1) simultaneously for every $x$ with $B(z)=w$.
This last test even allows arbitrary column maps at these three primes.

| $p$ | $r$ | $s$ | Quadratics excluded |
| ---: | ---: | ---: | ---: |
| 6323 | 29 | 109 | 23548 |
| 7919 | 37 | 107 | 49284 |
| 8447 | 41 | 103 | 67240 |

These checks concern the local implication only. They do not test
the analytic input or certify a pointwise witness.
