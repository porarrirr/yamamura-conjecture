# A power saving for deficient conductor rank at semiprime roots

This is a separate paper consequence for #871 of the test-prime argument
in [the ramified-prime note](ramified-semiprime-obstruction.md).
It adapts the multiplicative shifts of [#917](https://github.com/porarrirr/yamamura-conjecture/pull/917)
to a single large order factor and uses the common-cofactor idea of
[#228](https://github.com/porarrirr/yamamura-conjecture/pull/228)
with a product of two additive large sieves. This replaces the
qualitative density conclusion for two prime factors by a power saving
on the ranges specified below. The test primes may be larger than in #917.

## Statements

Take $T=2^{K/2}$, $m=br$ in the strict third quarter
$3T^2/2<n=m^2<7T^2/4$, with $3\le b<r$ prime. Use the eight actual
conductors $R_d$ and their eight nonconstant prefix products $C_{ij}$
from the ramified-prime note. Put $\beta=0.006$.

* **Unconditionally**, outside $O(T^{0.999})$ roots, every nonempty
  subproduct of the $C_{ij}$ involving a term with $j>0$ has negative
  unit character at some second-band prime, with all eight conductors
  units there. For $b\ge T^\beta$ the same conclusion covers all 255
  nonempty subproducts. It also covers all 255 when
  $b\le c\sqrt{\log T}$ for sufficiently small absolute $c>0$.
* **Under Dirichlet GRH**, the same $O(T^{0.999})$ bound holds for
  failure of any of the 255 tests without restrictions on $b$.
  By invertible prefix change, the eight actual conductor squareclasses
  are then independent outside this exceptional set. Only the two fixed
  prefix columns at $c\sqrt{\log T}<b<T^\beta$ use the hypothesis.

In particular the unconditional assertion includes $C_{22}$ throughout.
It gives no pointwise witness for a prescribed root. Its interest is
simultaneous conductor independence, since the known bound on exceptions
for the full product alone in #228 is considerably smaller.

## Common cofactor and sieve

For a fixed $E$ put $P=T^{2/E}$. The prime-supply argument of the
ramified-prime note gives $\gg_E P/\log P$ primes

$$
 (7/12)^{1/E}P<s<(3/4)^{1/E}P,\qquad s\equiv5\bmod8,
 \qquad s-1=hu,\quad u>P^{0.54}
$$

where $u$ is prime and divides $\operatorname{ord}_s(-2)$.
Choose one $h$ for which the number $M$ of these primes satisfies

$$
 M\gg_E U/(\log P)^2,\qquad U=P/h>P^{0.54}.
$$

Indeed $\sum_{h<P^{0.46}}1/h=O(\log P)$. For this $h$ all $u$ are
distinct and at most $U$. At each $s$ the normalized characters of the
prefixes are $\chi_s((1-(-2)^{b^i r^j})/3)$ by the second-band formula.
All numerators are units for odd exponents since $-2$ has order divisible
by 4. The denominator here means a nonzero element of $\mathbb F_s$.

We will sieve in one or two variables. A subset $A$ of an integer box
of side lengths $L_i\ge1$ missing at least a fixed fraction $\eta>0$
of the residue vectors modulo each $u$ satisfies

$$
 |A|\ll_\eta M^{-1}\prod_i(L_i+U^2).
$$

Indeed Parseval and Cauchy–Schwarz on the residue counts give
$\sum_{a\bmod u,\,a\ne0}|\sum_{z\in A}e(a\cdot z/u)|^2\ge
\eta |A|^2/(1-\eta)$. Nonzero frequency vectors are distinct between
primes. Enlarge their union to the Cartesian power of all reduced
fractions with denominator at most $U$, including 0. These fractions
are $U^{-2}$-separated on the circle. Applying the ordinary additive
large sieve in each coordinate bounds the sum by
$O(|A|\prod_i(L_i+U^2))$. To iterate, hold the other frequencies
fixed, regard the partial Fourier sums as the coefficients, and sum
the resulting squared coefficients by the next coordinate inequality.
This uses only the classical one-dimensional large sieve.

## Small first factor

For $b<T^\beta$ take $E=5$, so $P=T^{0.4}$. Fix any odd class of
$r$ modulo $h$ and a subproduct involving $j>0$. Write $x=r\bmod u$.
The single-variable argument in the ramified-prime note applies uniformly,
since $b^2\sqrt s\ll T^{0.212}=o(u)$. If $j=1$ occurs, the opposite
pair has mean $o(1)$, so a proportion $1/2+o(1)$ of pairs disagree.
The proportion of negative signs is at least $1/4-o(1)$. For the
purely quadratic moving terms use the three multipliers $1,2,4$.
For two distinct multipliers $a>d$ the top degree $a^2 b^i$ dominates
all others even for $b=3$, since

$$
 d^2+(a^2+d^2)/(b-1)\le a^2/4+5a^2/8<a^2.
$$

The bias is thus at most $\sqrt{2/3+o(1)}$ as before. In either case at
least $1/20$ of all classes modulo $u$ give negative unit character for
large $T$. Here $b<u$ and both residue components of $-2$ are used
as in the note. Oddness is enough for the complementary-order component
to retain its factor 4 in the order.

Put $r=t+hz$ in the fixed class. Since $u\nmid h$, the missing
fraction for $z$ is unchanged. The one-dimensional sieve gives
$\ll T/(bhM)$ survivors because $U^2\le T/(bh)$ follows from
$P^2 b\le T$. Summing over $h$ classes, $b<T^\beta$, and the bounded
number of products costs $O(T\log T/M)=O(T^{0.79})$.

### The two fixed columns

For $b\le c\sqrt{\log T}$, the independence of
$G_b(-2),G_{b^2}(-2)$ and the Thorner–Zaman estimate in the note
supply two independent projected rows in the same interval for $s$,
without imposing $s\equiv5\bmod8$. Indeed the log modulus
$\log(8G_{b^2}(-2))=O(b^2)$ is sufficiently small compared with
$\log P$. The elementary binomial proof in the note works for $b\ge3$.
The rows have all entries units since the primes selected avoid
$G_{b^2}(-2)$ and $r>s$.

For $b<T^\beta$ the same conclusion follows under Dirichlet GRH
by testing each nontrivial quadratic character modulo
$q=8G_{b^2}(-2)$ separately. For its primitive associate $\chi$ the
corresponding quadratic field $K'$ has $|\Delta_{K'}|\le q$. Dirichlet
GRH suffices since $\zeta_{K'}=\zeta L(\cdot,\chi)$. Apply
[Grenié–Molteni, Corollary 1.2, (1.5)](https://arxiv.org/pdf/1312.4463)
to $K'$ and $\mathbb Q$ and subtract. This gives
$\psi(x,\chi)\ll\sqrt x\log x\log(qx)$ for $x\ge100$ with an absolute
constant. The interval contains log-prime weight $\asymp P$, while the
character sums there have size
$O(T^{0.2}\log T(T^{0.012}+\log T))=o(P)$ after removing prime powers.
Primes dividing $q$ cost at most $\log q=o(P)$.
Thus every nontrivial product on these two columns has a negative sign.
The selected rows again have all entries units. This uses individual
character sums and never a prime count for one specified class when
$q$ is exponentially large.

## Large first factor and a two-variable local estimate

Take $b\ge T^\beta$, $E=800$, hence $P=T^{0.0025}$. At a selected
prime freeze odd residues $b,r$ modulo $h$ and write
$x_1=b\bmod u$, $x_2=r\bmod u$. For nonzero $x_1,x_2$ the signs
apart from fixed factors are

$$
 \chi_s(1-c_v g^{L_v(x)}),\qquad
 L_v(x)=x_1^{v_1}x_2^{v_2},\qquad v=(i,j)\ne(0,0),
$$

where $g$ has order $u$ and every $c_v$ has order divisible by 4.
Indeed decompose $-2=\theta g$ as in the note, using the frozen residues
in the $\theta$ component. The values $c_v$ can vary with $v$. We show
that every nonempty product is negative on at least $1/5$ of the full
residue pairs for large $T$.

For clarity, the following shift argument works in $G=\mathbb F_u^\times$.
For pairwise nonproportional vectors $v_0,\ldots,v_k$ with entries in
$\{0,1,2\}$, suppose $v_0$ has an entry 1. For each $j>0$ choose an
integer vector $w_j$ perpendicular to $v_j$ with $d_j=w_j\cdot v_0>0$
by orienting the perpendicular. For real $|f_j|\le1$ the absolute
average of $\prod_j f_j(L_{v_j}(x))$ over $G^2$, raised to $2^k$,
is at most

$$
 \mathbb E_{a}\mathbb E_{t\in G}
 \prod_{\epsilon\in\{0,1\}^k} f_0(tM_\epsilon),\qquad
 M_\epsilon=\prod_{j=1}^k a_{j,\epsilon_j}^{d_j}.
$$

For $k=0$ take absolute value on the right. Each $a_{j,0},a_{j,1}$
is drawn independently from $1,\ldots,J$, $J=\lfloor\log\log P\rfloor$.
Translate $x$ coordinatewise by $a^{w_j}$, where negative powers are
inverses. Average and apply Cauchy–Schwarz over $x$ and earlier shifts,
discarding all copies of $f_j$ since they are invariant under this shift.
Squaring the new average introduces two independent copies of the new
shift. Iteration leaves the displayed expression since $L_{v_0}$ is
uniform. Except with probability $O(k/J)$ every shift pair is unequal,
so exactly one $M_\epsilon$ is largest. All are $J^{O(1)}$.

If any selected vector has an entry 1, negate that coordinate in $G$,
leaving residues modulo $h$ fixed. Multiply product signs before and
after this involution. Only vectors with 1 in the chosen coordinate
remain and they are pairwise nonproportional. Their functions are
$f_v(t)=\chi_s((1-c_v g^t)(1-c_v g^{-t}))$. In the last average of
the shift inequality all copies use the **same** $c=c_{v_0}$.
For the unique largest exponent $M$, choose a root $y$ of
$y^M=c^{-1}$ of exact order $M\operatorname{ord}(c)$ in the algebraic
closure. Such a root exists by lifting a unit modulo $\operatorname{ord}(c)$
to a unit modulo $M\operatorname{ord}(c)$. Its reciprocal partner
does not vanish there since $c^2\ne1$. No smaller exponent can have
this root, by order. Clearing Laurent poles by an even power leaves a
polynomial of degree $J^{O(1)}$ with a simple nonzero root. Thus the
subgroup Weil estimate from the note gives mean
$O(J^{O(1)}\sqrt s/u)=o(1)$, with deletion of the zero exponent
costing $O(1/u)$. Hence opposite signs disagree with probability
$1/2+o(1)$ and either sign has probability at least $1/4-o(1)$.

If all entries are even, halve the vectors to get distinct nonzero
binary vectors. Use the shift inequality with
$f_v(t)=\chi_s(1-c_v g^{t^2})$. In its last average additionally
average over $t\mapsto at$ for $1\le a\le J$. Cauchy–Schwarz and the
at-most-two preimages of a square bound the squared absolute average
by twice the second moment over $z\in G$ of

$$
 J^{-1}\sum_{a=1}^J \chi_s\Big(\prod_\epsilon
 (1-c g^{(aM_\epsilon)^2 z})\Big).
$$

The diagonal costs $1/J$. For distinct multipliers the combined list
has a unique largest exponent whenever the earlier list does. The same
primitive-root argument and subgroup Weil estimate give $o(1)$.
This proves cancellation for this case and finishes the local estimate,
since pairs containing zero occupy $O(1/u)$ of all residues.

## Counting the large-factor exceptions

Use dyadic boxes $B\le b<2B$, $R\le r<2R$ meeting the root interval,
so $BR\asymp T$ and both sides are $\gg T^\beta$. Split both variables
into classes modulo $h$. On each pair of odd classes apply the box
sieve above in the two quotient variables. Both side lengths dominate
$U^2$ because $P^2=T^{0.005}=o(T^\beta)$. Each product then has
$O(BR/(h^2 M))$ survivors per class pair. Summing over the classes,
boxes and 255 products gives $O(T(\log T)^2/M)=O(T^{0.999})$, since
$M\gg T^{0.00135}/(\log T)^2$. No independence of integer prime
variables has been assumed, as all upper bounds count integer pairs
in the relevant boxes.

## Finite controls

```sh
python3 Yamamura/Research/check_semiprime_rank_saving.py
```

With Python 3.12.16 and its standard library this enumerates three entire
two-variable grids with 753,048 points in total and checks all 255
nontrivial sign products in each grid by the Walsh transform. The smaller
count of either sign over all masks was at least 66,150 of 142,884,
46,530 of 108,900 and 225,144 of 501,264 respectively. There are 192
direct CRT comparisons, including frozen residues sharing factors with
the cofactor. A local run took 1.18 s and 8,700 KiB peak RSS. These
checks concern the finite identities and examples only. The sieve and
the uniform estimates remain paper arguments. A first further formal
goal is the Parseval lower bound for a subset missing a proportion of
the residue vectors modulo one prime.
