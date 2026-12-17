# Binary valuation rows at split primes and a fixed tower of powers of three

Paper proofs for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871)
under [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1).
The Lean scope is specified in §10. The results below are unconditional.

Write $A_n=L_n(1+\sum_{i=1}^n X^i/i)$, $L_n=\operatorname{lcm}(1,\ldots,n)$,
$R_d=\operatorname{Res}(\Phi_d,A_n)$ for $1<d\mid n$, and
$W=\prod_{1<d\mid n}R_d$. All norms at the same degree use this same
polynomial. At $z^n=1$,
$$
 A_n(z)/L_n=1+\int_0^1(1-x^n)\frac{z}{1-xz}\,dx
$$
has real part at least $1-\log 2$ by taking the minimum of the real part
of the fraction at $z=-1$. Hence for odd $n$ each $R_d$ is positive.
At an odd square $n=m^2$, the
[conductor identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
gives $\operatorname{disc}(F_n)=m^2 W/L_n^{n-1}$.

## 1. Two conclusions

**At a prescribed odd square.** Let $Q\mid n$ be an odd prime power,
$E=\mathbb Q(\zeta_Q)$, $h=\varphi(Q)$ and $\mathcal D$ a nonempty set
of divisors $D>3$ of $n$ divisible by $Q$. Put
$b_D=N_{\mathbb Q(\zeta_D)/E} A_n(\zeta_D)$. At each prime $p\equiv1\bmod Q$
form the binary vector of its $h$ prime-ideal valuations of $b_D$.
Let $S$ be any finite set of rational primes. For an absolute $c>0$ and all
sufficiently large $n$, suppose
$$
 h\left(\log(2Q)+\sum_{D\in\mathcal D}\varphi(D)+\sum_{p\in S}\log p\right)
       \le c\log n.                                                \tag{1}
$$
Then on split primes outside $S$ the conjugate columns have binary
rank at least $\varphi(h)|\mathcal D|$. One can assign distinct such
primes to the $D$ so the corresponding vector has trivial translation
stabilizer. Each assigned prime has at least one odd place. Under
squareness of $W$ it needs another odd label there, possibly a different
place of the same conductor. This refines the split part of
[#922](https://github.com/porarrirr/yamamura-conjecture/blob/e932865e74e85bdf2a23f41ea9ac687bbac67e21/research/strategies/pointwise-conductor-rank.md)
to binary rows in a smaller range. The argument combines the first band of
[#500](https://github.com/porarrirr/yamamura-conjecture/blob/e0e9007051faa8b4ee0badcb8e24a8eade23da68/research/strategies/neutral-band-kummer-conductor.md)
with a second band applied to conjugates separately.

**Above the degree on a single tower.** Fix integers $t,r\ge1$,
$Q=3^t$, $F=\mathbb Q(\zeta_Q)^+$ and $h_+=3^{t-1}$. There is an
integer $a\ge0$ and a set of even $K$ of bounded gaps such that, with
$n=3^K$, the following assertions hold together.

* The degree is strictly in the third dyadic quarter and $2\cdot7^e<n<3\cdot7^e$
  for some $e\ge1$. The discriminant is nonsquare and the group is $S_n$.
* For the $r$ consecutive indices $K-a-r+1\le j\le K-a$ put
  $B_j=N_{\mathbb Q(\zeta_{3^j})/F}A_n(\zeta_{3^j})$. The $rh_+$
  columns of **all conjugates** of these $B_j$ are independent over
  $\mathbb F_2$ on prime ideals of $F$ above rational primes $p>n$
  split completely in $\mathbb Q(\zeta_Q)$.
* The $r$ rational columns $R_{3^j}$ are independent on the same rational
  primes. Consequently there are $r$ distinct rational primes $p>n$
  with an invertible parity minor. Even after adjoining $W$ the $rh_++1$
  classes in $F^\times/F^{\times2}$ are independent, and the $r+1$
  rational classes in $\mathbb Q^\times/\mathbb Q^{\times2}$ are independent.
  The statements with $W$ use all places.

In [#595 §2](https://github.com/porarrirr/yamamura-conjecture/blob/aaae89053e0a5b24e3020d15de461ef53d7d5120/research/strategies/tower-rank-strictly-above.md)
the multiplier of $3^K$ may depend on the desired rank. Here the
multiplier is always one. The offset $a$ can grow with $r,t$. The
construction uses two returns to prime bands. This permits the initial
conductor indices to be small relative to the degree exponent even
though the compositeness argument requires a later exponent larger than
twice every offset. Section 7 also gives $a=0$, $r=299$, $t=2$ by
finite computation and a recurrence.

**The highest levels.** Section 8 removes the offset for any fixed
$r,t$, without the quantitative count of §6. It also gives a single
mixed tower $101^2 3^K$ with all $3r$ conductors in its highest $r$
ternary levels independent above the degree, even with an arbitrary
prescribed finite set of primes in the first band. All patterns of
second-band signs for the high conjugates, a fixed lower block and
the whole product occur together at each constructed degree.

**Several exponents.** Section 9 permits arbitrary fixed odd $c$ and
independent exponents in $c^2 3^K5^L$, or in a product over primes
$q$ with $q-1$ a power of two. Each sufficiently far out box of a
fixed side length contains exponents realizing all joint patterns
and above-degree independence for any fixed list of high cofactors.
At $3^{48}5^{126}$ all 6222 rational conductor classes are independent,
and the top 14 are independent even using only primes above the degree.

These results address different quantifiers. The first applies
even to a residual input satisfying (1). Every degree in the second
result is detected at seven. The degrees in §§8–9 also have a witness,
possibly beyond any prescribed bound. These families lie outside the
residual set.

## 2. Prime ideals in fixed relative intervals

We give details of the sole analytic input needed for the unconditional
claims. In a Galois extension $L/E$ of degree at most six, let
$d_L=[L:\mathbb Q]$, $D_L=|\operatorname{disc} L|$ and
$M_L=D_L d_L^{d_L}$. For the applications the base is cyclotomic or
a maximal real cyclotomic subfield. For fixed $0<b_1<b_2<1$,
given any conjugacy class, there are $\gg n^{3/4}$ unramified
prime ideals of $E$ of residue degree one with this class and norm in
$(b_1n,b_2n)$ if
$$
                   \log M_L\le c_1\log n                        \tag{2}
$$
for a sufficiently small constant $c_1>0$ and $n$ large. Constants
can depend on the endpoints. We may shrink the interval slightly.

Apply [Thorner–Zaman, Theorem 1.1 and (1.7)](https://arxiv.org/pdf/1803.02823#page=2)
at the two endpoints. With $c_1$ small both relative errors can be
made smaller than any fixed positive tolerance, since $d_L=O(c_1\log n)$
for $d_L\ge2$. For clarity, the possible exceptional term must be
retained **before** subtracting. Put
$J(x)=\operatorname{Li}(x)-\theta\operatorname{Li}(x^\beta)$ with
$\theta=0,1,-1$ as in that theorem. Uniformly $J(b_2n)-J(b_1n)\gg J(b_2n)$.
For $\theta=1$ integrate $(1-u^{\beta-1})/\log u$ on the interval.
There $1-u^{\beta-1}\asymp1-(b_2n)^{\beta-1}$ by concavity of
$1-e^{-v}$. Also $J(x)=\int_{x^\beta}^x du/\log u\ll
x(1-x^{\beta-1})/\log x$ as $\beta\ge1/2$. The other signs follow
directly from the ordinary logarithmic integral. Now (1.7) gives
$J(b_2n)\gg n^{1-2c_1}/\log n$ for $n$ large, also sufficient
when there is no exceptional zero. Excluding prime ideals of residue
degree at least two costs $O(d_L\sqrt n)$ by counting underlying
primes. This proves the stated supply.

In a quadratic extension $L=E(\sqrt z)$ one may use
$$
 \log D_L\le 2\log D_E+3[E:\mathbb Q]\log2+
               \sum_{\mathfrak p\nmid2,\ v_{\mathfrak p}(z)\ {\rm odd}}
                    \log N\mathfrak p.                             \tag{3}
$$
Locally remove an even power of a uniformizer and use the discriminant
of $X^2-z$ for the adjusted element. Away from two a unit gives no
ramification and at two the exponent is at most $2v_{\mathfrak p}(2)+1$.
This uses no principal generator of a global ideal.

## 3. Detecting products with prescribed coefficients

Keep the notation in (1), put $G=\operatorname{Gal}(E/\mathbb Q)$ and
$\beta_D=N_{\mathbb Q(\zeta_D)/E}(2+\zeta_D)$. For a binary array
$x=(x_{D,g})$ with each row of even weight, take
$$
 A(x)=\prod_{D,g}g(b_D)^{x_{D,g}},\qquad
 C(x)=\prod_{D,g}g(\beta_D)^{x_{D,g}},
$$
using exponents zero or one. We prove that for $x\ne0$ there is an
odd prime-ideal valuation of $A(x)$ outside $S$.

First, $C(x)$ is nonsquare. Choose the largest active $D$.
[Granville, Theorem 1](https://arxiv.org/pdf/1212.6306#page=2)
at index $2D$ supplies an odd prime $\ell$ of order $2D$ for 2 and
odd valuation in $2^{2D}-1$. See also
[#994](https://github.com/porarrirr/yamamura-conjecture/tree/77dd713056f32c97174e101da8684b023f7ccc42).
Then $-2$ has order $D$ modulo $\ell$. The value $\Phi_D(-2)$ has
odd valuation there and no smaller odd index contributes. At a
place over $\ell$ where the chosen conjugate of $\zeta_D$ reduces to
$-2$, precisely one primitive root has this reduction. Its factor
accounts for the whole odd valuation, since $\ell$ splits completely
and the product over the primitive roots is $\Phi_D(-2)$. The relative
norm partitions these roots into the $h$ conjugate products, so one can
isolate any chosen active $g$. Also
$\log|N_{E/\mathbb Q} C(x)|\le h\log(3)\sum_D\varphi(D)$.

For a prime $p$ in either band $(3n/5,4n/5)$ or $(3n/8,4n/9)$
we have $p^2>n$ and $p\nmid n$ for large odd squares. The surviving
terms of $A_n$ modulo $p$ are respectively
$$
 (L_n/p)X^p,\qquad (L_n/(2p))X^p(2+X^p).
$$
At a degree-one prime of $E$ over $p$, the $p$th power operation is
trivial in the residue field. In taking a relative norm the factors
coming from the monomial have odd order, so are squares there. The
scalars cancel in square class by even weight. Thus in the first band
$A(x)$ is a nonzero square locally, and in the second its symbol is
the symbol of $C(x)$ wherever this is nonzero.

If all odd valuations of $A(x)$ lay over $S$, (3) and (1) would give
(2) for $E(\sqrt{A(x)})$, using $D_E\le Q^h$. In case of a nontrivial
extension, an inert first-band prime from §2 contradicts its square
reduction. So $A(x)$ is square in $E$. But (3) and the bound on the
norm of $C(x)$ also give (2) for $E(\sqrt{C(x)})$. Take an inert prime
in the second band, avoiding the $O(\log n)$ prime divisors of $C(x)$.
This contradicts the second reduction, proving the claim.

## 4. Keeping the split primes

A mask is a binary function on $G$ orthogonal to every function having
a nontrivial translation stabilizer. It has even weight by testing the
constant one. Since $G$ is cyclic, for each prime $\ell\mid h$ there is
a unique subgroup $H_\ell$ of order $\ell$. The conditions are exactly
zero sums on each coset of each $H_\ell$, by testing the indicator
functions. On a coset of $\prod H_\ell$ we have a rectangular array
whose line sums are zero in every direction. Deleting one coordinate
value in each direction leaves freely assignable entries. The deleted
values are recovered by summation, independently of the order of the
directions because finite sums commute. The dimension of the mask
space $U$ is therefore
$$
 (h/\operatorname{rad}(h))\prod_{\ell\mid h}(\ell-1)=\varphi(h).
$$
In particular it is nonzero, also when $h$ is a power of two.

At any nonsplit or ramified prime the valuation vector is periodic,
since the decomposition group is nontrivial. For $x\in U^{\mathcal D}$
all these valuations of $A(x)$ vanish modulo two. At a split prime,
indexing the places by $G$ starting at an arbitrary one, the output is
$$
            \sum_D\sum_g x_{D,g} v_{tg^{-1}P}(b_D)\pmod2
             \qquad(t\in G).
$$
This is again in $U$, being a sum of translates of masks. Section 3
now gives an injection on $U^{\mathcal D}$ into the copies of $U$ for
the split primes outside $S$. It suffices to use the finitely many
primes dividing some selected norm. For a subset of conductors restrict
the inputs to that subset. Only primes with an aperiodic vector in
some selected column can contribute. Counting the two sides gives
Hall's inequalities, hence the claimed matching.

For the square obstruction, label the split places for the selected
conductors individually and each remaining conductor by its rational
valuation. The sum of the bits at $p$ equals $v_p(W)\bmod2$ by norm
transitivity and splitting. A nonzero bit in a matched row requires
another bit if the discriminant is square. An odd place alone need
not give an odd rational valuation.

For example, fix an odd prime $q$, let $n=q^K$ with $K$ even, and
write $u=\log_q\log n$. Take $Q=q^{\lfloor\theta u\rfloor}$ with fixed
$0<\theta<1/2$. We can take all multiples of $Q$ among $q^j$ up to
$j=\lfloor(1-\theta)u\rfloor-C_q$ for a sufficiently large fixed
$C_q$. Their totients sum to at most $q^{(1-\theta)u-C_q}$.
Thus at least $(1-2\theta)u-O_q(1)$ distinct rational primes
$p\equiv1\bmod Q$ have such odd-place labels, for every sufficiently
large even $K$, irrespective of any second-band witness for $W$.

## 5. Moving a block up the pure tower

Now use $F$ and $h_+$ from the second assertion of §1. We use
compatible roots and write $z=\zeta_Q$. For $j\ge t$ the relative
norm of $2+\zeta_{3^j}$ down to $F$ is
$$
 C_j=(2^{3^{j-t}}+z)(2^{3^{j-t}}+z^{-1}).                           \tag{4}
$$
Indeed the roots over $z$ solve $X^{3^{j-t}}=z$, of odd degree,
and passage to the real subfield pairs them with inverses. At any
second-band prime power $2p^e<n<3p^e$ with $p\equiv1\bmod Q$,
the same two-term reduction as in §3 holds with $p$ in the monomial
and in the denominator replaced by $p^e$. Terms divisible by $p^e$
are exactly the survivors. The relative norm of the monomial is 1,
the scalar has even exponent and Frobenius fixes $z$.
Consequently the local symbols of the conjugates of $B_j$ are those
of the corresponding conjugates of (4), whenever nonzero. At a
first-band prime power $p^e<n<2p^e$ the relative norm is always a
square unit modulo each place over $p$ for $p\ne3$, by the same
argument with just the monomial.

### Choosing the initial degree and tests

Take $j=2t,\ldots,2t+r-1$ initially, and choose a sufficiently large
even $K_0>2t+r$ with $n_0=3^{K_0}$ strictly in the third dyadic
quarter and strictly in the second band at seven. Such $K_0$ have
bounded gaps. At $K_0=8$ we have $6\cdot2^{10}<3^8<7\cdot2^{10}$
and $2\cdot7^4<3^8<3\cdot7^4$. Return close to zero in the two
coordinates $\Delta\log_p3\bmod1$ for $p=2,7$, with $\Delta$ even.
For any rotation on a finite torus, returns to a neighborhood of
zero have bounded gaps. In the closure of its integer orbit, translates
of that neighborhood along the orbit form an open cover, so a finite
subcover suffices. This argument also works for any fixed positive
integer step, with no assumption of rational independence. We can
stay a fixed positive distance from the endpoints in both coordinates.

The $rh_+$ conjugates of the $C_j$ are independent modulo squares
even over $E=\mathbb Q(\zeta_Q)$. The primitive-prime argument in §3
applies to the disjoint inverse pairs in (4), with $3^j>3$.
For each nonempty product $C$ of them, apply §2 to
$$
                 E(\sqrt C,\zeta_{3Q})/E .
$$
The two extensions have degrees two and three and are linearly
disjoint. Require the nontrivial automorphism on the first and a
nonidentity automorphism on the second. Degree-one primes away from
three have $p\equiv1\bmod Q$ and $p\not\equiv1\bmod3Q$. At a prime
where all factors are units the corresponding product has negative
symbol. Choose these tests in $(3n_0/8,4n_0/9)$.

For fixed $t$ this works whenever $K_0\ge C_t 3^r$ with $C_t$
sufficiently large. Indeed $\log|N_{E/\mathbb Q} C|\ll_t 3^r$
by (4), and (3) over the fixed field $\mathbb Q(\zeta_{3Q})$
gives $\log M_L\ll_t 3^r$. The same norm bound for the product of
all factors excludes only $O_t(3^r)$ primes. Thus we may take
$K_0\asymp_t 3^r$. We only need $rh_+$ rows from the resulting
full-rank binary matrix.

To pass from square classes to ideal valuations also choose first-band
tests at $n_0$. The subgroup of $F^\times/F^{\times2}$ consisting
of classes with all finite valuations even is finite. Sending a
class to the ideal class of a square root of its principal ideal gives
an image in the two-torsion of the class group with kernel the units
modulo squares. Both are finite by class group finiteness and
Dirichlet's unit theorem. For each nontrivial class choose a fixed
representative and an inert degree-one prime in its quadratic
extension of $F$, avoiding the representative's prime divisors.
Here we mean a degree-one prime of $F$ inert in the extension.
Apply §2 in $(3n_0/5,4n_0/5)$ to these finitely many fixed extensions.
No real signature or class number assumption is required.

### First return

Increase $K_0$ to $K=K_0+\Delta$. Take $\Delta$ even. At each
chosen second-band prime write $p-1=3^t w$, $3\nmid w$, and require
$w\mid 3^\Delta-1$. These finitely many conditions hold on a
progression of multiples of the least common multiple of the orders
of 3 modulo $w$ (ignore $w=1$). Since $j-t\ge t$,
$$
                 2^{3^{j+\Delta-t}}\equiv2^{3^{j-t}}\pmod p.
$$
This is the use of `TernaryShift.move`. Keep all the band inequalities
by simultaneous small returns of $\Delta\log_p3\bmod1$ at two,
seven and the chosen tests. The depth of a test prime may change.
Its residue field, and the chosen place within that field, do not.

The indices now have the form $K-J$ with the fixed offsets
$J=K_0-j$. All the $rh_+$ conjugates at these indices have independent
ideal valuation columns over $\mathbb F_2$ in $F$. Otherwise a
nonempty product would have even valuations everywhere. It would
be trivial modulo squares by the first-band tests, since its local
values there are square units. This contradicts a negative second-band
test. In this argument representatives of the same square class that
are both local units have the same quadratic symbol.

For any even $K$ in this construction $2^{3^K}=1\bmod7$ and the
second-band symbol of the full product is that of $3(1+1)=6$,
a nonsquare. For every $l\ge2$ the symbol of $R_{3^l}$ at seven
is positive, since
$\Phi_{3^l}(-2)=x^2-x+1\equiv1\bmod7$ with $x=2^{3^{l-1}}$.
This norm reduction uses permutation of primitive roots by $7^e$,
without requiring splitting. As $[F:\mathbb Q]$ is odd, taking the
rational norm rules out any square relation involving $W$ once and
any subset of the conjugates. The Galois assertion also follows
directly from `TernaryShift.seven`.

## 6. Removing all primes through the degree

We detail the change from rational to relative norms in the finite
candidate argument of
[#988 §1](https://github.com/porarrirr/yamamura-conjecture/blob/198bc37da42d237b3a547489c6c96d834df3cf32/research/strategies/ternary-conductor-rank.md).
Let $d=3^{K-J}$ be one of the shifted conductors. Two and three are
unit primes, since reduction gives a monomial. At any other rational
prime $p$ an odd valuation of $B_{K-J}$ requires $p\equiv1\bmod3$.
Indeed for $p\equiv2\bmod3$ the residue degree upstairs is even,
that in $F$ is odd, and the relative residue degree divides the
norm valuation. This argument also applies to conjugates.

Write $b=v_3(p-1)\ge1$ and $w=\operatorname{ord}_d(p)=3^{\max(0,K-J-b)}$
by lifting at three. At a place where $A_n$ vanishes on a primitive
root $\alpha$, its $w$ Frobenius conjugates are all the roots of
$X^w-\alpha^w$, since $\alpha^w\in\mathbb F_p$.
If $p\le n$, take the largest $p^e\le n$ and $k=\lfloor n/p^e\rfloor$.
Then $k<p$ and $H_k=\sum_{i=1}^k X^i/i$ vanishes at all these roots by
the leading-term reduction $A_n\equiv(L_n/p^e)H_k^{p^e}$.

For completeness, write $k=cw+s$, $0\le s<w$. In the basis
$X,\ldots,X^w$ modulo $X^w-\alpha^w$, the coefficients are the row
sums $\sum_{l=0}^{u-1}(\alpha^w)^l/(i+lw)$ for $1\le i\le w$,
with $u=c+1$ for $i\le s$ and $u=c$ otherwise. Since $H_k/X$
has $w$ roots, $k>w$. For each nonempty group of equal lengths
the numerator after clearing denominators in the variable $i$ is
a polynomial of degree at most $u-1$, nonzero at $i=0$ because
$(u-1)w<p$. Hence $s\le c$, $w-s\le c-1$ and $w^2+w\le2k$.

Consequently, with $p=1+A3^b$, $A$ positive and even, and $l=K-b$,
$$
              0<l\le 2J,\qquad 1\le A<3^l .                        \tag{5}
$$
Indeed $kA<3^l$, $3^l\le3^J w$ and $w^2<3^l$, so $w<3^J$.
For $p>n$ the same argument uses the $w-1$ rows $1\le i<w$
of length $n/w$ in the full polynomial, avoiding the constant term.
It yields $w-1\le n/w-1$ if $w>1$, and $w^2\le n$ in all cases.
Thus $b\ge K/2-J$. For large $K$ every such prime splits completely
in $E$ and even satisfies $p\equiv1\bmod 3^{K/2-\max J}$.

### Second return

Take a first return $K_1>2K_0$ with room to spare in all the open
intervals. For every integer pair $1\le l\le2K_0$, $1\le A<3^l$
put $d_{l,A}=1+A3^{K_1-l}$. These integers are all prime to three
and exceed one. Add every $\operatorname{ord}_{d_{l,A}}(3)$ to
the progression modulus. For any further positive return step $s$
divisible by that modulus,
$$
          1+A3^{K_1+s-l}\equiv0\pmod {d_{l,A}}.
$$
The integer on the left is strictly larger than its divisor, so no
prime in (5) occurs at $K=K_1+s$. The extra return is essential
because $K_0$ itself need not exceed the offsets in (5).

Small simultaneous returns of the new progression still have bounded
gaps. All the odd ideal valuations used for independence now occur
over the specified split primes $p>n$. Restrict the input coefficients
to be constant on each orbit. At a split place the sum over a full
orbit gives the valuation of the rational norm, exactly the calculation
in `BinarySplitRows.norm_detection`. This proves §1.

### A quantitative subsequence

For fixed $t$ we can take $K_1\le\exp(O_t(rK_0))$. The initial
progression step is at most twice the product of $O_t(r)$ test primes
bounded by $3^{K_0}$. Multiply it by $2K_0+1$ and use the pigeonhole
principle on the first $1+(C K_0)^{O_t(r)}$ multiples for a return
within $1/(C K_0)$ in every coordinate. This tolerance is sufficient
with a large fixed $C$, since the tests are in fixed interior
subintervals and $\log p\le K_0\log3$. Use half the available margin
at this first return. There are $\exp(O(K_0))$ new moduli, each with
logarithm $O(K_1)$, so the final progression step $M$ satisfies
$\log M\le\exp(O_t(rK_0))$.

For every sufficiently large $H$ choose
$r=\lfloor\log_3\log\log H-2\log_3\log\log\log H\rfloor$.
Then $r3^r=o(\log\log H)$ and $M=H^{o(1)}$.
Put the first $\lfloor H/(2M)\rfloor$ multiples of $M$ into
$(C'K_0)^{O_t(r)}=H^{o(1)}$ phase boxes. Differences from the smallest
index in the fullest box give $H^{1-o(1)}$ distinct positive returns
with $K\le H$, using the other half of the margin. Removing
$K\le 4K_0+2t$ has negligible cost. Thus this many exponents have
rational rank at least $(1-o(1))\log_3\log\log H$ **above the degree**
on the single tower, together with the stated conjugate rank.
This lower count does not assert positive density for ranks tending
to infinity.

## 7. Finite tests for consecutive top conductors

The following are exact finite calculations at $t=2$.
[The script](../../Yamamura/Research/check_binary_split_rows.py)
uses the Python standard library and integer arithmetic throughout.

| $K_0$ | prime limit | usable primes | rank for $4\le j\le K_0$ and $W$ | rational rank on this set | rank including low orientations instead of $W$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 174 | 800000 | 262 | 514 | 172 | 520 |
| 302 | 1000000 | 346 | 898 | 300 | 904 |

We use all primes through the limit with $v_3(p-1)=2$ and
$2p^e<3^{K_0}<3p^e$ for some $e\ge1$. None vanishes on the full
product. At a primitive ninth root $z$ modulo $p$ we take all three
places in $F$, by rotating the exponents $1,2,4$ modulo sign. The
bits for $j\ge2$ are the negative Legendre symbols (encoded by 1)
of the three conjugates in (4). For $W$ the bit comes from
$3(2^n+1)$ by multiplying the two-term reductions for all the
nontrivial roots, whose product of $2+z$ factors is $(2^n+1)/3$.
The scalar and monomial contribute squares. In the last column of the
table we use $R_3$ (symbol of 3) and the three conjugates for
every $2\le j\le K_0$. Thus even the full list of $K_0$ rational
columns is independent at each of the two initial degrees. The
last column is not used in the shift.

The script checks the product of each triple against
$\Phi_{3^j}(-2)$, the cumulative product against the full symbol,
and rank for the shifting set by both row and column elimination.
For a separate check at $(n,p)=(81,37),(243,109),(729,19),(729,271),
(729,307)$, it reduces the actual cleared coefficients in
$\mathbb F_p[X]/(X^{3^{j-2}}-z)$ and computes the determinant of
multiplication there. The product with the inverse-root determinant
agrees with (4) including the scalar at all 66 tested pairs of
conductor and place. The case $p=19$ uses $p^2$.

For this field the first-band tests in §5 are unnecessary. In the real
cubic $F$ the trace $z+z^{-1}$ has polynomial $X^3-3X+1$ of
discriminant 81. The Minkowski bound is at most
$6\sqrt{81}/27=2$, and two is inert since the polynomial is
irreducible modulo two with odd discriminant. Thus the class number
is one. The three conjugate units given by the trace each have
one negative embedding in different positions, as seen from the
three roots. They span the signatures. The unit group modulo squares
has dimension three by Dirichlet's theorem, so every totally positive
unit is square. A totally positive element with even ideal valuations
is consequently square. Our elements are totally positive by pairing
complex conjugates.

At $K_0=302$ we have $2\cdot7^{170}<3^{302}<3\cdot7^{170}$,
and both initial degrees are strictly in the third quarter.
Apply the two returns of §§5–6 directly to these finite data,
keeping the dyadic coordinate and, for 302, also seven. The tests of
the shifting set are preserved at $j+\Delta$ for every $j\ge4$.
The full bit is preserved by the same exponent identity.
For $K_0=302$ this gives a bounded-gap set of even $K$ with the
**highest 299** rational columns independent on split primes $p>3^K$,
and all 897 real conjugate columns independent there. At $K_0=174$
the corresponding numbers are 171 and 513. The first return only
sets the new origin for the divisibility tests. The claim above
the degree concerns the final returns, not the original finite matrices.

## 8. Starting at the highest conductor, including mixed conductors

The offset in §5 is unnecessary for **fixed** block lengths. We give
a different argument, without a quantitative bound on the first return.
It can simultaneously prescribe the signs of the whole product and a
fixed lower block. It does not require any unproved independence of
three or more phases.

**Claim.** Fix $c=1$ or $101$, and fix $r,t\ge1$, $s\ge0$ and a bound
$B\ge7$. Put $n=c^2 3^K$ and use the same $F,E,Q,h_+$ as in §5.
Use the following list in $F$, with the last two types rational:

1. all $h_+$ conjugates of the relative norm of $A_n(\zeta_D)$ to
   $F$ for each $D=a3^{K-J}$, $a\mid c^2$, $0\le J<r$,
2. $R_d$ for all $d>1$ dividing $c^2 3^s$,
3. $W$.

There is a bounded-gap set of positive even $K$ in the strict third
dyadic quarter with all the following properties.

* Every binary sign pattern of the list occurs at a degree-one place
  above a prime $p>B$ with $v_3(p-1)=t$ in the second band. All entries
  are units there. In particular the discriminant is nonsquare and the
  group is symmetric.
* The whole list is independent on prime-ideal valuation parities
  above $p>\kappa_t\log n$ for a constant $\kappa_t>0$. The first part
  alone is independent above **$p>n$**, with the primes split in $E$.
  In both assertions we can instead use rational valuations with one
  $R_D$ per orbit. Thus the top $r$ pure columns for $c=1$, or **all**
  $3r$ columns in the top $r$ ternary levels for $c=101$, are independent
  above the degree. The statement including $W$ also holds with $W$
  replaced by the product of all intervening conductors.
* For $c=1$ we can keep seven in the second band. For $c=101$ every
  prime $p\le B$ is in the **first** band. In particular no second-band
  witness need occur at any of those primes. The multiplier $101^2$
  is independent of $r,t,s,B$.

Here a band for $p$ always uses some positive power of $p$. This
combines the pure-conductor support idea from #595 with the pairwise
phase argument of
[#702](https://github.com/porarrirr/yamamura-conjecture/blob/213ce6f1c9b418bfcd0dec3cc670595412f10bf4/research/strategies/exponent-density-six-exponentials.md).
The sign patterns are on a recurrent family. This gives no uniform
exception estimate of the kind studied in
[#1012](https://github.com/porarrirr/yamamura-conjecture/pull/1012).

### An exponent for computing signs

Choose an even integer $K_*>2r+2t+s+20$ with the desired open conditions
at two and seven for $c=1$, as in §5. For $c=101$ use the identity
$$
                 3/2<101^2 3^{-8}<7/4 .
$$
At the formal exponent $-8$ this puts the phase of $\log_p n$ strictly
between $0$ and $\log_p2$ for every $p\le B$, and strictly inside
the required quarter at two. Return close to this point by adding
a sufficiently large even number to $-8$, taking $K_*$ large enough
that every indicated band uses a positive power. The phase at three
is constant. Write $n_*=c^2 3^{K_*}$.

Compute an auxiliary list by replacing $A_n(X)$ with $2+X$ and $K$
with $K_*$ everywhere, including in the whole product. This list is
independent modulo squares in $E$. To see this, expand the last entry
as the product over $1<d\mid n_*$ of $\Phi_d(-2)$. For a high index
its factor is the product of the $h_+$ relative conjugates. There is
at least one intermediate index, for instance $3^{s+1}$, so this
expansion carries every nonzero binary choice to a nonzero choice of
individual factors. For the largest active index greater than three,
the primitive prime in §3 detects any active conjugate at a suitable
place. For a rational factor that prime need only be unramified in
$E$, which follows since it is not three. For the relative factors the
inverse pairs partition the primitive roots, and the prime splits
completely in the conductor field. If only index three remains,
$\Phi_3(-2)=3$ is nonsquare in $E$: otherwise $\sqrt{-3}\in E$
would give $i\in E$, impossible by ramification at two.

For each pattern take primes of $E$ with this Frobenius sign vector in
the extension adjoining the square roots of the auxiliary list. All
patterns exist by the multiquadratic degree formula. Independently
impose nonidentity Frobenius in $E(\zeta_{3Q})/E$, of degree three.
These are now **fixed** fields. Ordinary Chebotarev (also the
fixed-field case of Thorner–Zaman) supplies $\gg X/\log X$ distinct
rational $p$ in $(X,2X)$ with such a degree-one place, since discarded
higher residue degrees contribute $O(\sqrt X)$ and a rational prime
gives at most $[E:\mathbb Q]$ places. Exclude primes dividing $6c$
or any auxiliary entry and take $X>B$. Thus $v_3(p-1)=t$.

Select finitely many such primes with places for each pattern as
specified below. For each selected $p$ require $K-K_*$ divisible
by the order of three modulo $(p-1)/3^t$, ignoring modulus one.
Whenever $K>K_*$ and $2p^e<n<3p^e$, the sign vector is the chosen one.
Indeed in the two-term reduction the scalar has even norm exponent,
the monomial contributes one, and the $p^e$-power map fixes the
residue field of $E$ at the selected place. For a high conductor
$a3^j$, choose the primitive root as
a product of compatible roots of order $3^j$ and $a$. With $z=\zeta_Q$
the norm of $2+\zeta_{a3^j}$ down to $F$ is
$$
 \prod_{\operatorname{ord}\xi=a}
       (2^{3^{j-t}}+z\xi)(2^{3^{j-t}}+z^{-1}\xi).
$$
In fact taking the norm over the lifts of $z$ raises $\xi$ to
$3^{j-t}$, permuting those roots. The displayed expression is a
polynomial in $2^{3^{j-t}}$ over $F$. At $j=K-J$ this argument is
unchanged modulo $p$ from $j=K_*-J$ by `TernaryShift.move`.
At each low conductor Frobenius simply permutes the primitive roots.
For $W$ use $(2^n+1)/3$, with the same exponent transfer for $n$.
All congruences concern the auxiliary factors, so one must still
arrange the band at the chosen primes.

### Removing the small primes in the high columns

For a high index $D=a3^{K-J}$ the proof of §6 still applies. At two
and three there is just one surviving monomial. If $p\equiv2\bmod3$
the residue degree in the conductor field is even by restriction to
the ternary part, including at $p=101$ if it ramifies. The residue
degree in $F$ is odd. This eliminates all such primes from the parity
of the relative norm. For $p\equiv1\bmod3$ put $b=v_3(p-1)$,
$w=3^{\max(0,K-J-b)}$ as before. Since
$3\nmid\varphi(a)$ for $a=1,101,101^2$, the powers of Frobenius fixing
the $a$-part still cycle through the entire orbit of size $w$ on the
ternary part. Hence the zeros contain all the roots of
$X^w-\alpha^w$. The row argument works over the algebraic closure
whether or not $\alpha^w$ belongs to the prime field.

If $p=1+A3^b\le n$, then $kA<c^2 3^l$ with $l=K-b$ and $A\ge2$.
It follows that
$$
     w^2\le 2k<c^2 3^l\le c^2 3^J w,\qquad
     -\log_3(c^2)<l<2J+\log_3(c^2).
$$
Thus for $|l|\le 2r+10$ and $1\le A<c^2 3^l$ add the order of three
modulo $1+A3^{K_*-l}$ to the required divisibilities of $K-K_*$.
As in §6 every candidate is then composite. For $p>n$, $w^2\le n$
forces $b\ge K/2-J-\log_3 c$, so the surviving primes split in
$E$ for large $K$. These extra conditions do not depend on the
places chosen for signs.

### Simultaneous bands

Write $K=K_*+Mu$ where $M$ is any even common multiple of the
required orders. The following bounds are for $u=1,2,\ldots$ with
$M$ fixed. The original open conditions on the small primes hold
with lower density at least $\eta>0$ **independent of $M$**. Indeed
a return within a fixed small box around zero in the coordinates
$Mu\log_p3\bmod1$ suffices. Partition the torus into $L$ smaller
boxes so that every difference within a box is such a return.
Among the first $N$ points at least $N/L$ occupy one box. Subtract
the first index there from each later index in that box to obtain
at least $N/L-1$ distinct positive returns through $N$.

For $p> \max(B,101)$ put $\alpha_p=\log_p3$. Each prime has at
most one other prime $q$ for which $1,\alpha_p,\alpha_q$ are
rationally dependent. Otherwise take $p$ and two distinct partners.
For each partner write $\alpha_q=a\alpha_p+b$ with rational
$a\ne0,b$. Then $\alpha_p\log q=(\log3-b\log q)/a$. The six
exponentials obtained from $1,\alpha_p$ and the three logarithms
of primes would all be algebraic, contradicting the
[six exponentials theorem](https://mathworld.wolfram.com/SixExponentialsTheorem.html).
The two sets are separately independent by unique factorization.

Let $P$ be the number of patterns. For each pattern choose a finite
pool of distinct test primes without dependent pairs, disjoint from
the other pools, with
$$
                  \mu=\sum_p\frac{\log(3/2)}{\log p}>2P/\eta .
$$
The Chebotarev lower bound above allows this, since deleting one
endpoint per dependent pair costs at most half the primes. We choose
the pools **before** fixing $M$. For every such $M$ the phases
$\log_p n_*+Mu\alpha_p\bmod1$ are individually and pairwise
equidistributed. Indeed the average of any nonconstant Fourier
character tends to zero by the geometric sum formula. This applies
to intervals by approximation. Membership in
$(\log_p2,\log_p3)$ is exactly the second band for large $u$.

In each pool the number of hits therefore has limiting mean $\mu$
and limiting variance at most $\mu$, by expanding its square. The
upper density of no hit is at most $1/\mu$. Summing over the $P$
pools costs less than $\eta/2$. Thus there are arbitrarily large
$u$ with all the desired conditions. Choose one such $u$ and keep
one hit per pattern. Small returns at these finitely many coordinates
and the initial small-prime coordinates have bounded gaps, giving
the claim on signs. We did not condition a pairwise distribution
on the small primes.

### From signs to valuations

Unit signs at the chosen places give independence in $F^\times/F^{\times2}$.
Every product in the list is a square unit modulo every degree-one
prime of $F$ above a prime in the first interval of §3, for large $K$.
Indeed the scalar has even exponent and the primitive roots pair
with inverses. If its odd valuations were all above $p\le\kappa_t\log n$,
then (3) and $\sum_{p\le x}\log p=O(x)$ would imply (2) for its
quadratic extension of $F$, for small enough $\kappa_t$. A first-band
inert place contradicts this as in §3. For the high columns, the
exclusion just proved improves the cutoff to $n$. Taking orbit
products preserves independence. For the rational version, an odd
valuation in $F$ of a rational integer forces an odd rational
valuation below it. Replacing $W$ by the intervening product merely
adds all the other columns to its column in binary arithmetic.
Finally a negative sign for $W$ is a second-band witness because
$(2^n+1)/3$ and $3(2^n+1)$ differ by a square. This proves the claim.

**Finite check of the auxiliary signs.** At $c=101$, $K_*=16$, $t=2$
take just $J=0$, the three values of $a$, and the two rational entries
$R_3,W$. The script finds all $2^{11}=2048$ patterns by $p=852427$
among 7522 usable primes with $v_3(p-1)=2$, allowing the three
orientations per prime. It computes the mixed values by dividing the
products for all $101^\nu$-th roots by those for all $101^{\nu-1}$-th
roots. It checks the product over the three orientations against the
rational cyclotomic value separately. This checks the auxiliary
formulas only. The bound on $K_*$ for the progression, the simultaneous
bands and above-degree independence are not inferred from this example.

## 9. Several independently varying exponents

Here the fixed multiplier can be **any odd square**. For instance the
two exponents in $c^2 3^K5^L$ can be varied independently, even at
very different scales. This is not a count along a single ray.

Let $\mathcal Q$ be a fixed nonempty set of odd primes $q$ for which
$q-1$ is a power of two. Fix an odd $c\ge1$ and let
$$
 n=c^2\prod_{q\in\mathcal Q} q^{K_q}.
$$
For each $q$ prescribe any infinite arithmetic progression of positive
even $K_q$. Fix $t_q\ge1$, set $T=\prod q^{t_q}$,
$E=\mathbb Q(\zeta_T)$ and let $F$ be the fixed field of the Sylow
2-subgroup $H$ of $\operatorname{Gal}(E/\mathbb Q)$. This field is
totally real of odd degree $h=\prod q^{t_q-1}$.

Choose any two finite sets of positive integers $\mathcal L$ and
$\mathcal D$ all of which divide $n$ once every exponent is large,
with $1\notin\mathcal D$. Take the high conductors $D=n/\ell$ for
$\ell\in\mathcal L$ and the low conductors $d\in\mathcal D$. For
any fixed $B$, there is a constant $C$ such that **each box**
$\prod_q [x_q,x_q+C]$ with all $x_q$ sufficiently large contains a
vector on the prescribed progressions for which:

* $n$ is strictly in the third dyadic quarter. All second-band sign
  patterns on the $h|\mathcal L|$ high conjugates over $F$, the
  $|\mathcal D|$ low rational columns and $W$ occur at degree-one
  places over $p>B$ with $v_q(p-1)=t_q$ for every $q\in\mathcal Q$.
  In particular the Galois group is symmetric.
* The combined list is independent on valuation parities above
  $p>\kappa_F\log n$ as in §8. The high list alone is independent
  above **$p>n$**. Each prime used there satisfies
  $p\equiv1\bmod\prod_{q\in\mathcal Q}q$. Both versions descend to
  the rational columns. No complete splitting in $E$ above the degree
  is asserted in general.

One may thus include **all** eligible fixed cofactors up to a chosen
bound. For comparison, the pure rank statement of
[#1022](https://github.com/porarrirr/yamamura-conjecture/blob/912b9a29fbdce7c33ce7c06a2beb05e0b93c3bf7/research/strategies/clipped-row-compression.md)
also specifies an arithmetic progression for one exponent and gives
a quantitative count with a growing range of excluded small-prime
support. We keep the lists fixed and include mixed conductors and
separate real conjugates.

### The orbit when orders have a common factor

Write $D=aU$ with $U$ supported on $\mathcal Q$ and $a$ prime to
$\prod q$. Thus $a$ is fixed for each $\ell$. Ignore the finitely
many primes dividing $2cT$ since they will be below the logarithmic
cutoff. If an ideal above $p$ gives an odd valuation of a high
relative norm, the residue degree in the conductor field must be odd
because the degree of $F$ is odd. Thus $p\equiv1\bmod q$ for every
$q\in\mathcal Q$, by the power-of-two assumption on $q-1$.

Set $u=\operatorname{ord}_a(p)$ (one for $a=1$), and put
$$
    w=\operatorname{ord}_U(p)=U/\gcd(U,p-1),\qquad
    w'=w/\gcd(w,u).
$$
The formula for $w$ follows by lifting at each $q$. Taking every
$u$-th Frobenius power freezes the $a$-component of a primitive
root $\alpha$ and leaves exactly $w'$ distinct conjugates. They
are the roots of $X^{w'}-\alpha^{w'}$. In fact $v_q(p^u-1)=
v_q(p-1)+v_q(u)$ gives $U\mid w'(p^u-1)$, while $a\mid p^u-1$.
This accounts for the possible common factors of $u,w$.

If $p\le n$, §6 applied to these $w'$ roots yields
$$
   (w/\varphi(a))^2\le (w')^2\le 2n/p< 2a\ell w ,
$$
where $U/w\mid p-1$ was used. Thus $w<2a\ell\varphi(a)^2$ and
$$
           p=1+A U/w,\qquad 1\le A<a\ell w .
$$
These give a fixed finite list per cofactor. Keep only $w$ supported
on $\mathcal Q$. At a sufficiently large starting vector $K_*$,
$U_*/w$ is an integer divisible by every $q\in\mathcal Q$ for every
candidate. Require all exponent increments to be multiples of the
orders of all $q$ modulo each $1+A U_*/w$. Any later vector with
all coordinates increased makes every candidate divisible by its
strictly smaller initial value. This eliminates all the indicated
primes through $n$. For $p>n$ the same rows give $(w')^2\le n$,
so even $\gcd(U,p-1)\ge\sqrt n/(a\ell\varphi(a))$.

### Simultaneous sign tests and boxes

Choose the starting vector far out on the given progressions in
the strict dyadic quarter, possible by irrational rotation in any
one coordinate. Keep the high and low indices disjoint and leave an
intermediate index by taking every coordinate large. The auxiliary
list at $n_*$ is independent over $E$ by the argument of §8.
Indeed a primitive prime of order $2d$ with $d>3$ odd cannot be any
$q\in\mathcal Q$, as $2d\nmid q-1$. The index-three factor 3
is nonsquare in $E$ since $\mathbb Q(\sqrt3)$ ramifies at two.
The extra condition $v_q(p-1)=t_q$ for every $q$ is independent
of the multiquadratic tests: the extension obtained by raising
each $t_q$ by one has group $\prod_q C_q$ over $E$, of odd order.
Require nonidentity in every such factor.

For each selected test prime the relative auxiliary value equals
$$
     \prod_{\sigma\in H}\ \prod_{\operatorname{ord}\xi=a}
               (2^{U/T}+\sigma(\zeta_T)\xi).
$$
All lifts of a primitive $T$-th root under the $(U/T)$-th power
are primitive of order $U$, and raising to $U/T$ permutes the
primitive $a$-th roots. At the initial vector $T\mid U_*/T$ for
every high index. For each $q$ impose on its increment divisibility
by the order of $q$ modulo $(p-1)/q^{t_q}$. The change in the
exponent $U/T$ is then zero modulo $p-1$, coordinate by coordinate,
as in §5. The same applies to $n$ for $W$. Use a common step $M$
also divisible by all progression steps and the orders for
compositeness.

For the finite pools and the variance argument in §8, first vary
only one coordinate $q_0$ by $Mu$, using $\log_p q_0$ in place of
$\log_p3$. Exclude all primes dividing $2cT$ from the pools. The same
six-exponentials proof and lower bound on small returns work for any
such $M$. This gives a vector satisfying the strict sign and dyadic
conditions. No exclusion of composite candidates is needed yet.

Keep one test per pattern and a neighborhood small enough to
preserve all these conditions. For **each** coordinate separately,
positive multiples of $M$ returning its vector of logarithmic phases
near zero have bounded gaps. Take the error per coordinate less
than the available margin divided by $2|\mathcal Q|$. Adding any
tuple of these returns to the vector just found keeps every open
condition, and all coordinates now exceed their starting values.
The product of these bounded-gap sets meets the asserted boxes.
Finally use the first-band argument of §8 for the fixed Galois field
$F$ (the same proof of §2 applies), followed by the exclusion above
the logarithmic cutoff. This proves the claim.

There is also a version on a prescribed ray, which does not follow
just by intersecting boxes with the ray. Given $K_q=k_q+v_q u$ with
fixed positive slopes $v_q$ and all coordinates staying in their
progressions, choose the starting vector on the ray. In the phase
argument replace $q_0$ by $b=\prod q^{v_q}$ and move the parameter
by $M$. The same proof works since the test primes do not divide $b$,
so $1,\log_p b$ are independent, and the six-exponentials argument
only uses algebraicity of $b$ and this independence. Returns of this
one rotation give bounded gaps in $u$. This includes $n=c^2 15^{2u}$.

For $\mathcal Q=\{3,5\}$ the script separately checks the norm
formula over the odd cubic subfield of $\mathbb Q(\zeta_{45})$,
the two exponent shifts, and the orbit calculation when $\gcd(u,w)>1$.
It uses $U=3^i5^j$ with $i=4,5$ and $j=2,3$, $a=1,7$, and primes
through 10000 with $v_3(p-1)=2$, $v_5(p-1)=1$. The orbit check
also uses primes $p\equiv1\bmod15$ through 10000 without the exact
valuation restrictions. There were 208 norm and shift checks and
1216 orbit checks, of which 394 had a nontrivial common factor.
The test concerns these identities only.

### A single mixed degree with no offset

For the explicit odd square $n=3^{48}5^{126}$, take $T=45$, so $F$
is the same real cubic as in §7. Take all 14 cofactors $\ell\mid n$
through 243, and all 13 low divisors $1<d\mid n$ through 243.
The integer checks in the script give the following stronger finite
statements, independent of the distribution arguments.

* The degree is strictly in the third dyadic quarter. Among the primes
  up to one million with $p\equiv1\bmod45$, in the second band, and
  with nonzero auxiliary product, 100 are usable. At the three real
  places modulo each such prime the list of §9 has rank
  $3\cdot14+13+1=56$, and the version with rational high norms has
  rank 28. Hence the discriminant is nonsquare. The high conjugates
  and the high rational columns alone have ranks 42 and 14 respectively
  on valuations **above the degree**, as proved next.
* For $D=n/\ell$ the only possible odd valuations above primes $p\le n$
  other than two, three and five have $p=1+A D/w$ as above, with $a=1$,
  $w=D/\gcd(D,p-1)$, $A$ even and $\gcd(A,w)=1$. Now $kA<\ell w$
  and $w^2+w\le2k$ imply $A(w+1)<2\ell$. For $w=1$ we also have
  $k>1$, so $2A<\ell$. Enumerating divisors $w\mid D$ below $2\ell$
  subject to these necessary conditions gives 735 triples
  $(\ell,w,A)$. For every candidate $x=1+A D/w$ the check finds
  $2^{x-1}\not\equiv1\bmod x$, proving compositeness. At two there
  is a single monomial. Modulo three the reduced root retains a fifth
  root component of degree at least four, whereas $k\le2$. Modulo
  five it retains a ninth root component of degree at least six,
  whereas $k\le4$. Thus both are units by the leading reduction.
  The elements are totally positive, so §7 turns independence of
  signs into independence on ideal valuations. There are no odd
  valuations left through the degree. The orbit products descend to
  rational valuations.
* On all rational places, **all 6222 rational columns** are independent.
  For the same $A_n$ take the products of the $R_d$ for $1<d\mid 3^i5^j$,
  with $0\le i\le48$, $0\le j\le126$, $(i,j)\ne(0,0)$. These are
  related to the original columns by a triangular binary matrix with
  diagonal one, in order of increasing divisor. At a second-band
  prime not dividing $30(2^n+1)$ the bit for this product is the
  symbol of $3(2^{3^i5^j}+1)$, by the same reduction as for $W$.
  The script scans primes in increasing order through 3184123, using
  6224 such rows to reach full rank. This proves square-class
  independence and hence valuation independence by positivity.
* Replacing the 14 high rational columns by their triples even gives
  **6250 independent classes over $F$**. A square relation, normed
  to the rationals, forces all the other rational coefficients to
  vanish since $[F:\mathbb Q]=3$. The remaining high coefficients
  vanish by the rank 42 just proved. This last statement and the
  rank 6222 use all primes. There is no claim that all the lower
  columns can be separated using just $p>n$.

## 10. Verification boundary and remaining goal

* [BinarySplitRows.lean](../../Yamamura/Research/BinarySplitRows.lean)
  proves annihilation of periodic rows, closure of the output, the
  matching by counting functions and the implication from all
  conjugates to rational norms. `companions` uses the fixed conductor
  product and assumes the displayed parity decomposition and injectivity
  on masks. An odd label need not be an odd rational valuation.
* [TernaryShift.lean](../../Yamamura/Research/TernaryShift.lean)
  checks the exponent transfer and gives nonsquareness and the symmetric
  group for every odd multiple of three whose square is in the second
  band at seven.
* The number-field identifications, analytic supply, dimension
  calculation, return argument, asymptotic bounds and application to
  the matrices are paper proofs. The finite matrices are Python checks.
  No extra analytic axiom or verification change is used.

Reproduce with Lean and Mathlib 4.36.0 and CPython 3.12.16.

```sh
lake exe cache get
python3 -m unittest discover -s tests
python3 Yamamura/Research/check_binary_split_rows.py
lake build Yamamura.Research.BinarySplitRows Yamamura.Research.TernaryShift
python3 scripts/verify.py --report .lake/split.json
```

The unresolved step is to force an odd **rational** valuation of $W$
at each prescribed residual root. On a pure tower even a high rank
in a block permits its entire sum to be canceled by the complementary
block. The full-product tests at seven or at the primes in
§§8–9 do not apply to a residual root. For a general root the matched labels in §4 could
also be paired within the same conductor.
