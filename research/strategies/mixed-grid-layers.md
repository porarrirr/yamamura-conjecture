# Separating the linear and quadratic layers of a prime root

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) ·
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) ·
`grid-mixed-layers`, paper candidate. We use the table and notation
of [the grid argument](many-factor-grid.md), including its external
splitting estimate (K). The moment and reflection arguments below are
not Lean declarations.

## Statement

Let $Q$ be a large integer. Use $X=Q^2$ in §§2–3 of the grid argument,
with parameters $B,k,L,P,\rho$, and its bank $\mathcal P$ of second-band
primes. Write $H=\lfloor L/1000\rfloor$. Let
$$
  Q\le m=cq\le 1.04Q,\qquad c\text{ odd},\quad c^2\le H,\quad
  q\text{ an odd prime},\qquad n=m^2 .
$$
In particular $q>H$ for large $Q$. Set
$C_v=\operatorname{Res}(\Phi_v,A_n)$ with the **same**
$A_n=\operatorname{lcm}(1,\dots,n)F_n$ throughout, and put
$V_v=\prod_{d\mid v,\,d>1} C_d$ for $v\mid n$.

Except for at most $Q^{1/2+o(1)}$ roots $m$ in total, these
$2\tau(c^2)$ actual conductor classes are independent modulo squares
and the span of the $C_d$ for $1<d\mid c^2$:
$$
          C_{a q},\ C_{a q^2}\qquad(a\mid c^2).
$$
The same holds after deleting all valuation rows up to $\eta'\sqrt n$
if one additionally uses (7) of the grid argument, for an absolute
$\eta'>0$. Any $j\le\lfloor k/3\rfloor$ distinct displayed columns
realize every word of $j$ signs with frequency
$2^{-j}+O(2^{-k/2})$ on $\mathcal P$. One may also multiply each by
any product from the small span.

For $c=1$ this separates **both** $C_q$ and $C_{q^2}$, including
their product. The individual upper conductor requires testing a
product with exponents $q$ and $q^2$ because $C_{q^2}=V_{q^2}/V_q$.
The affine estimate (§9) alone does not control that product.
For the full product alone, the stronger $T(X)$ bound of §1 applies.
The present exception count allows every residual root to be exceptional.

## A change of one coordinate at a time

We first show a general fact about this table. Fix a class of an integer
$z$ modulo $h\Lambda$ and attach to each occupied cell a real function
in $[-1,1]$ of its $k+1$ labels $z\bmod r_i,z\bmod s$. The function
may depend on the cell and on the fixed class. Allow $Q^{o(1)}$ such
assignments. For all but $Q^{1/2+o(1)}$ integers $1\le z\le 2Q$,
simultaneously for all assignments, the average over occupied cells
at the actual labels differs by $o(2^{-k})$ from the average of the
**individual uniform cell means** in the corresponding class.
No joint uniformity of labels across all the vertices is asserted.

Here is the estimate used for a single line. Let $\mathcal S$ contain
$N$ distinct primes in $(Z,2Z]$, and let $u_r$ on $\mathbb Z/r$
have mean zero and absolute value at most 2. In this application
$$
 \log\log Q=o(\log Z),\qquad \log Z=o(\log Q),\qquad
 N=Z^{1-o(1)}.
$$
Put $l=\lfloor\log Q/(2\log(2Z))\rfloor$ and $\epsilon=2^{-4k}$.
Then
$$
 \#\left\{1\le z\le 2Q:
 \left|\sum_{r\in\mathcal S}u_r(z\bmod r)\right|\ge\epsilon N\right\}
 \ll Q\left(\frac{4l^2}{\epsilon^2 N}\right)^l
 \le Q^{1/2+o(1)}.                                                    \tag{10}
$$

For an exact completion of the moment, let $K=\prod_{r\in\mathcal S}r$,
$D=4QK$, and on $\mathbb Z/D$ put
$$
 w(z)=K^{-2}\left|\sum_{a=0}^{K-1}\exp(2\pi i a z/D)\right|^2.
$$
The total weight is $4Q$ by orthogonality. Each weight is at least $4/\pi^2$
at each $1\le z\le2Q$ by the sine quotient. The weight is uniform
after projection modulo any $d\mid K$ with $d\le Q$: averaging on
one progression removes all cross terms, since $|a-b|<K<D/d$.
In the expansion of the $2l$-th moment every term involves a product
of distinct primes at most $(2Z)^{2l}\le Q$. Thus the weighted
expectation of that term is exactly its full residue mean. A prime
occurring once makes this zero by CRT. The remaining tuples use at
most $l$ primes. There are at most $N^l l^{2l}$ tuples by selecting
$l$ slots with repetitions and mapping the $2l$ positions to them.
Bounding each term by $2^{2l}$ proves (10). Here
$\log l+ k=O(\log\log Q)=o(\log Z)$ and
$l\log N=(1/2+o(1))\log Q$.

To use (10), replace one side at a time by an independent uniform
average **within each cell**. On a line parallel to the current side,
freeze all other vertices and the labels of the sides not yet averaged.
Try all choices of those labels as well as the frozen class. This
costs $Q^{o(1)}$ overall since the product of the upper endpoints
of the bins is at most $4P^{1.02}$ and $h\Lambda=P^{O(1)}$.
The same estimate counts all lines, and $P=Q^{o(1)}$.
The change along this line is a sum of functions $u_r$ as above,
one per occupied vertex, with the mean in the current variable subtracted.
For an actual $z$ use its corresponding frozen data. In applying (10)
we may count **all** $z$ with a large change for those frozen data,
without imposing the congruences that selected them.

Ignore lines with fewer than $\epsilon\rho$ times the total number of
vertices on the side. Together they have at most an $\epsilon$ fraction
of occupied cells by density. Every other line has $N=Z^{1-o(1)}$
since the side size is $\asymp Z/\log Z$ and
$\log Z\gg L/2^k=B\,2^{99k}$. Apply (10) and take the union.
The resulting change in the normalized bank average is at most
$3\epsilon$ per side. Summing over $k+1$ sides proves the assertion.

## Why the mixed cell means are small

Use nonempty $I\subseteq\{1,\ldots,H\}$ and arbitrary
$J'\subseteq\{1,\ldots,H\}$. In an occupied cell write
$F_p(v)=\chi_p(3(1+2^v))$. We claim that the uniform cell mean of
$$
       \prod_{a\in I}F_p(a z)
       \prod_{b\in J'}F_p(b z^2)                                      \tag{11}
$$
has absolute value $O(2^{-k/2})$, uniformly in the frozen class.
An arbitrary sign depending on the cell is harmless.

In the notation of §4 write $2^z=A(x)g^y$ with
$A(x)=a_0\prod b_i^{x_i}$, where $x_i$ are independent uniform labels
modulo $r_i$, and $y$ is uniform modulo $s$. Since $p-1=hj r_1\cdots r_k s$
and $j\mid\Lambda$, squaring the **exponent** takes each of the
CRT residues to its square, including the frozen residue modulo $hj$.
The second product in (11) is unchanged by any of the $2^k$ independent
sign changes $x_i\mapsto\pm x_i$. Hence we can replace the first product
$U(x,y)$ by its average over these sign changes. Cauchy–Schwarz bounds
the square of the required mean by
$$
  \mathbb E_{x,y}\left(2^{-k}\sum_{\omega\in\{\pm1\}^k}
                     U(\omega x,y)\right)^2 .
$$
The diagonal costs $2^{-k}$. Any zero among the $x_i$ costs at most
$\sum_i1/r_i$. Otherwise, for distinct sign choices, $A_1/A_2$ has
nontrivial odd order dividing $\prod r_i$, whose prime factors all
exceed $H$. The polynomial in $Y$ for their pair correlation is,
up to a nonzero scalar,
$$
       \prod_{i=1}^2\prod_{a\in I}\left(1+(A_iY)^a\right).
$$
The two groups of roots are disjoint. Indeed a coincidence of powers
$a,a'$ forces $(A_1/A_2)^{2aa'}=1$. Within one group take $A_iY$
of exact order $2\max I$. This is a simple root of the largest
factor and is missed by all smaller factors. As in §9, pulling back
by the separable power $(p-1)/s$ and using Weil bounds the absolute
off-diagonal mean over $y$ by
$O(H^2\sqrt p/s+1/s)=o(2^{-k})$. This proves the claim.
No bound for a character sum along $g^{y^2}$ was used.

## Applying both estimates

Take $z=q$. The quadratic argument $q^2$ lies in $[1,2X]$ even when
it is smaller than the degree block. The coordinate replacement and
(11) control all products containing a linear term. For products of
quadratic terms alone apply §9 to the variable $q^2$ with forms $bY$.
The map $q\mapsto q^2$ is injective on positive integers, so this
adds at most $T(X)=Q^{o(1)}$ exceptions. There are only $2^{O(H)}$
products, including all small twists by indices $1<d\mid c^2$.
These twists have fixed nonzero signs on the bank since $2^H+1<P$.
Taking the union over $c$ still costs $Q^{o(1)}$.

By §9 the local signs of $V_{a q}$ and $V_{a q^2}$ are exactly the
two types in (11). In fact a zero requires $s\mid a q$ or $s\mid a q^2$, impossible
here since $H<s<q$ and $q$ is prime. Every nonempty product in these
columns with any small twist therefore has mean sign $O(2^{-k/2})$.
A rational square would have constant sign $+1$. Triangular inversion
over the divisors of $n$, first on the small indices and then on the
two remaining layers, transfers the claim to individual $C_v$. It also
transfers the correlation bounds, since the change of basis on the
quotient is invertible. Expanding the indicator of a word as in §9
gives the asserted frequency. Finally each conductor is a square unit
on the first band, so the same small-representative argument as in §7
under (7) gives the projected independence.

## Finite check

Run `python3 Yamamura/Research/check_mixed_layers.py` with Python 3.12.16.
For each input the script checks primality of $q$, the third quarter,
all primes with $2p^2\le n<3p^2$, and all individual signs by divisor
inversion on nonsingular rows. It rechecks one representative of every
full sign word by geometric sums and quadratic reciprocity. The rank
uses the bits of all individual signs, **including** small conductors.

| $c$ | $q$ | $m$ | Prime interval | Nonzero rows | Singular | Large-layer words | Min–max | Full rank |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1,816,523 | 1,816,523 | 1,048,771–1,284,475 | 16,883 | 0 | 4 | 4,166–4,288 | 2 |
| 3 | 605,509 | 1,816,527 | 1,048,773–1,284,478 | 16,883 | 0 | 64 | 219–304 | 8 |
| 9 | 201,847 | 1,816,623 | 1,048,828–1,284,546 | 16,882 | 1 | 1,024 | 5–29 | 14 |

These are finite controls outside the residual set. The last example
has 10,532 of the 16,384 possible words on **all** 14 columns.
Only the two large layers are counted in the words column of the table.
The first open problem remains to exclude the full product relation
for an individual surviving root.
