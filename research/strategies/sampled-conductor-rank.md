# Prescribing some conductor signs while detecting every other product

For [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871)
and [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870).
This is a **paper proof candidate with an explicit zero-free input**.
It constructs families in each sufficiently large interval. It does
not start from a prescribed residual root.

## 1. Size and quantifiers

Use $Z(\delta)$ for the assertion that over every cyclotomic field
containing $\mu_{12}$, all finite-order Hecke $L$-functions, principal
included, have no zeros in $\Re s>1-\delta$. Take $0<\delta\le1/4$.
Theorem 1.2 of
[Primitive roots for every admissible integer base, October 2026](https://mathcommunity.github.io/oai-math-revised/papers/Primitive-roots-for-every-admissible-integer-base-October-4-2026/primitive-roots-all-integer-bases.pdf#page=3)
states precisely this input for $\delta=10^{-6}$. As in
[#1036](https://github.com/porarrirr/yamamura-conjecture/pull/1036)
we keep the input explicit. Its proof is not verified here.
The argument below does not require the half-plane of Dedekind GRH.

Let $X$ measure roots, $L=\log X$, and fix $0<\epsilon<1$.
Choose positive exponents $a_1,\ldots,a_r$, allowed to vary with $X$.
Set
$$
 m=\prod_{i=1}^r q_i^{a_i},\quad n=m^2,\quad
 E=\sum_i a_i,\qquad D=\prod_i(2a_i+1)-1.
$$
The $q_i$ will be distinct odd primes. Index the $D$ nontrivial
divisors $d$ of $n$ by exponent tuples in advance. Write
$$
 A_n=\operatorname{lcm}(1,\ldots,n)F_n,\qquad
 R_d=\operatorname{Res}(\Phi_d,A_n),\qquad
 V_l=\prod_{1<d\mid l}R_d\quad(l\mid n).
$$
A binary vector in $\mathbb F_2^D$ specifies a subproduct of the
$R_d$. The sign bit at a prime is 1 for a nonsquare unit, 0 for
a square unit.

**Claim under $Z(\delta)$.** There is $c=c(\epsilon,\delta)>0$
such that for all sufficiently large $X$ the following holds. Choose
$0\le h\le D$, $K\ge1$, with
$$
      EK(\log L+h)\le cL,\qquad
      \text{either }h=D\text{ or }K\ge100D.                         \tag{1}
$$
Prescribe any $h$ independent vectors and **any** $K\times h$
binary matrix. There exist $K$ distinct primes $p_s$ in one common
second band for the entire interval $[X,1.01X]$ of roots and at
least $X^{(1-\epsilon)r/E}$ roots in this interval of the indicated
pattern such that

* all $R_d$ are units at all $p_s$,
* at each root the $h$ specified products give exactly the prescribed
  matrix, and
* **every** product outside their span has between $K/3$ and $2K/3$
  negative tests, inclusive.

The whole $K\times D$ matrix is the same for every root constructed.
The testing primes can depend on the prescribed matrix. The primes
$q_i$ can be chosen independently in certain reduced classes modulo
a common integer, with disjoint short intervals to enforce distinctness.

**Consequences.**

1. With $h=0$ and $K=100D$ this gives all $D$ independent rational
   squareclasses for $ED\le c' L/\log L$. No prescribed sign is
   needed. For prime powers $m=q^a$ this includes
   $a\asymp\sqrt{\log X/\log\log X}$. For squarefree roots this
   includes $r(3^r-1)\le c'L/\log L$.
2. Take $h=1$, the product of **all** conductors, with just one
   prescribed negative sign among the $K$ rows. The first $K-1$
   rows can have every nonempty proper subproduct detected many
   times with the full product undetected. The last row restores
   rank $D$. Taking the entire prescribed column zero instead
   does not imply the actual product is square.
3. For $h=D$, $K=D$, even a completely prescribed square matrix
   is possible when $ED(D+\log L)\le cL$. Generally the sign rank
   is $D-h$ plus the rank of the prescribed submatrix. Any independent
   columns in sign space remain independent on odd valuations
   above $c_1 n^\delta$ for a constant $c_1>0$ by §5.

A negative full-product test gives the nonsquare discriminant at
$n=m^2$ and the symmetric group at all $(mp_s^i)^2$, $i\ge0$,
by the [conductor identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
and [second-band theorem](../../Yamamura/Research/OddSquareCriterion.lean).
Taking $X^2=1.6\cdot2^j$ keeps the entire interval in the strict
third dyadic quarter.

The quantifiers differ from
[#1027, §8](https://github.com/porarrirr/yamamura-conjecture/blob/8bd766848c6440f203839430b7aba6317035a5f1/research/strategies/conductor-sign-matrices.md),
where the same primes work before the arbitrary matrix is given.
Here one controls the bias of **each** parity, samples a short list
of rows and only then forms the common modulus. In particular one
does not need a simultaneous field with $2^D$ radical choices,
or divisibility by every possible cofactor as in
[#1030, §7](https://github.com/porarrirr/yamamura-conjecture/blob/5bf176abb39b64d7015f3e0e3b21757ac58164ff/research/strategies/growing-one-residue.md).
This is the source of the range (1).

## 2. An alphabet of phases with no order-three exception

Put $w_i=\prod_{j<i}(2a_j+1)$. For $l=\prod_i q_i^{f_i}$ the numbers
$u=\sum_i w_i f_i$ run once through $0,\ldots,D$. Let $b=3^k$
be the **least** power of 3 with $\varphi(b)>3D$. Then $b\ll D$.
The labels
$$
                   j_u=2^u-1\bmod b,\quad 1\le u\le D
$$
are distinct, nonzero and all have additive order at least nine.
Indeed 2 has order $\varphi(b)$ modulo $b$ and $\varphi(b)/3$
modulo $b/3$ by lifting in $4^j-1$. None of these $u$ is a multiple
of the latter order.

Write $\zeta=\zeta_b$ and $K_0=\mathbb Q(\zeta)$. For any nonempty
set $S\subseteq\{1,\ldots,D\}$ the element
$$
                U_S=\prod_{u\in S}3(1+2\zeta^{j_u})
$$
has an odd valuation at a prime away from 6. To see this, choose
any one of the labels of order $s=3^i\ge9$. The product of $1+2z$
over primitive $s$-th roots is
$$
     \Phi_s(-2)=y^2-y+1,\qquad y=2^{s/3}.
$$
It is 1 modulo 8 and has 3-adic valuation exactly one by
$(y+1)^2-3y$ and $y\equiv-1\bmod3$. Hence some $\rho\ge5$ has odd
valuation, since three times an odd square is 3 modulo 8.
The order of $-2$ modulo $\rho$ is exactly $s$ by cyclotomic
factorization and $\rho\nmid s$. Reduction is injective on $\mu_b$.
Among all $s$-th roots just one reduces to $-1/2$ at a chosen
prime above $\rho$, and its factor has the entire odd valuation
since $\rho$ is unramified. Conjugate the prime to put this at the
chosen label. No other label can contribute there.

For $t=1,3$ put
$$
 K_t'=\mathbb Q(\zeta_{bt}),\quad
 F_t=K_t'((2/\zeta)^{1/b}),\quad G_{t,S}=F_t(\sqrt{U_S}).
$$
Over $K_t'$ the first step is cyclic of degree $b$ by Eisenstein
at 2. It ramifies only above 2 and 3 by the polynomial discriminant.
Hence the odd valuation just found persists, so the last degree is
always two. Both $F_t$ and $G_{t,S}$ are abelian over $K_t'$,
the latter as a compositum of two abelian extensions. Adjoin
$\mu_{12}$ to the base and the fields. The resulting zeta functions
factor as products of finite-order Hecke $L$-functions to which
$Z(\delta)$ applies. Over the original fields the adjunction of
$\mu_{12}$ is abelian too, so their zeta functions divide the
enlarged ones with entire quotient by abelian Artin factorization.
Thus the same zero-free half-plane holds downstairs, even though
the fields need not be normal over $\mathbb Q$. This also yields
the strip for Dirichlet $L$-functions, by applying the argument
to cyclotomic fields containing each conductor.

## 3. A distribution on primes with small parity biases

Fix $C>100/\delta$ and let
$$
 H=C(\log L+h),\quad e=\left\lfloor\frac{\log(X^2/2.5)}H\right\rfloor,
 \quad P=(X^2/2.5)^{1/e}.
$$
By decreasing $c$ in (1) we have $H\le\log P\le2H$ and $e\ge1$.
Fix a nonzero nonnegative smooth bump $f\le1$ supported on
$(-.01,.01)$. Positive $W(p)=f(L(p/P-1))$ implies
$2p^e<X^2\le(1.01X)^2<3p^e$ since $e\le2L$. Discard primes dividing
$6(2^b+1)$ so that all phase values are units. For a number field
$J$ let $a_J(p)$ count its degree-one primes above $p$.
Put $M=(P/L)\int f$.

Uniformly for our four fields one has
$$
 \sum_p (\log p)W(p)a_J(p)
                   = M + O_\delta(P^{1-\delta} L^{10}).           \tag{2}
$$
Here are details to account for the varying fields and weight.
All have degree $N\ll b^2$ and $\log|\Delta_J|\ll b^3$.
Use the cyclotomic discriminant, the power basis of $T^b-2/\zeta$
and the quadratic relative discriminant dividing $(4U_S)$.
Every embedding has $|U_S|\le9^D$. Apply the explicit formula
as in [the cited paper, Lemma 9.2, (9.8)–(9.9)](https://mathcommunity.github.io/oai-math-revised/papers/Primitive-roots-for-every-admissible-integer-base-October-4-2026/primitive-roots-all-integer-bases.pdf#page=62).
For the scaled test function $f(L(t-1))$ the Mellin transform is
$\ll_f L^3(1+|\Im s|)^{-3}$ on $-1/2\le\Re s\le 2$, by three
integrations by parts. The unit-height zero count is
$O(\log|\Delta_J|+N\log(3+|\Im s|))$. Thus summing the zero residues
costs $O_f(P^{1-\delta}L^3(\log|\Delta_J|+N))$.
The same bound absorbs the residue at zero and the new vertical
integral by the functional equation. Rational prime powers of
exponent at least two, including prime ideals of higher residue
degree, cost $O(N\sqrt P\log^2 P)$. The omitted primes cost
$O(N(b+1))$. Since $D\ll L$ by (1) in both cases and
$\log P\ll L$, this proves (2). The same argument for one primitive
Dirichlet character uses $\log(2f_\chi)$ in place of the field
discriminant term, with $f_\chi$ its conductor. Equivalently the
logarithmic derivative at $2+it$ of the completed Dirichlet function
gives the unit-height count $O(\log(f_\chi(3+|t|)))$.
The Euler factors of an induced character cost at most
$O(\log Q\log P)$ for modulus $Q$ in the prime-power sum.

Use only primes $p=1+2bv$ with $3\nmid v$ for which
$$
        x=(2^{2v})^{(2v)^{-1}\bmod b}
$$
has order $b$. Give these primes weights $W(p)\log p$ and normalize
to a probability. The following counting identity is useful.
On the unramified primes retained above, the indicator of these
conditions is
$$
             \frac1b\left(a_{F_1}(p)-\frac13 a_{F_3}(p)\right).
                                                                    \tag{3}
$$
In fact degree one in $K_0$ requires $p\equiv1\bmod b$, hence
$p=1+2bv$. Splitting further over a specified prime of $K_0$
requires $(2/\zeta)^{2v}=1$ in the residue field, giving $b$
degree-one primes or zero. When $3\nmid v$, this matches exactly
one embedding $\zeta\mapsto x$ if $x$ is primitive, otherwise none.
When $3\mid v$ every matching prime has three lifts to $K_3'$ and
the same radical test, so the difference vanishes.

For $S\ne\varnothing$ the product of the symbols of
$3(1+2x^{j_u})$ for $u\in S$, multiplied by the indicator (3),
is the same expression with $a_{F_t}$ replaced by
$a_{G_{t,S}}-a_{F_t}$. This follows from the last quadratic
splitting test. It also cancels for $3\mid v$ separately over each
matching prime. The total unsigned mass by (2) is
$(2M/3+O(P^{1-\delta}L^{10}))/b$. Every nonempty parity therefore
has absolute expectation
$$
        \le O_\delta(P^{-\delta} L^{11}) \le 2^{-2h} L^{-15}.     \tag{4}
$$
This is uniform over subsets. We sum no errors over all $2^D$
subsets. Each individual atom of the distribution is
$O(bL\log P/P)$.

## 4. Conditioning, sampling and only then choosing the root

The $D$ initial bits of a row are those of $3(1+2x^{j_u})$, ordered
by the nontrivial lengths. Apply the inverse of the divisor incidence
matrix over $\mathbb F_2$. It is invertible by triangularity with
diagonal one. Call the result $Y_p\in\mathbb F_2^D$. Every nonzero
linear form on $Y_p$ still obeys (4), since it corresponds to a
nonempty subset of the initial bits.

Write $W_0$ for the span of the $h$ prescribed vectors. For a
specified row of target bits, the event $A$ of realizing that row
has probability $2^{-h}+O(\beta)$, where $\beta=2^{-2h}L^{-15}$.
Indeed expand its indicator as the product of the $h$ factors
$(1\pm(-1)^{v\cdot Y_p})/2$. All terms except the constant one
have expectation bounded in absolute value by $\beta$. For
$w\notin W_0$ multiplication by $(-1)^{w\cdot Y_p}$ leaves no
constant term. Thus
$$
  |\mathbb E((-1)^{w\cdot Y_p}\mid A)|\le2^{h+1}\beta .
$$
Each $A$ has positive probability and conditional atom sizes are
at most $O(2^h b L\log P/P)$.

Sample independently once from the appropriate conditional law for
each of the $K$ rows. The probability of any repeated prime is
$O(K^2 2^h b L\log P/P)=o(1)$. For a product outside $W_0$, each
bit has probability in $[.49,.51]$ of being one. By Hoeffding's
inequality the probability of missing $[K/3,2K/3]$ is at most
$2\exp(-.045K)$. When $h<D$, the union bound over all products
costs at most $2^{D+1}\exp(-.045K)<1/2$ by (1). For $h=D$ there
are no outside products to test. Fix a successful list of primes.
All choices up to this point preceded the choice of any $q_i$.

Write $v_s=(p_s-1)/(2b)$ and form
$$
 U=\operatorname{lcm}_{1\le s\le K}(2v_s),\qquad Q=bU,\qquad
 T=X^{1/E}.
$$
Since $(b,U)=1$, the conditions
$$
                 q_i\equiv1\bmod U,\qquad q_i\equiv2^{w_i}\bmod b
                                                                    \tag{5}
$$
give reduced classes modulo $Q$. In particular no mutual
coprimality of the $v_s$ is needed. We have
$\log Q\le\log b+K\log(2P)\le 4CK(\log L+h)$ for large $X$.
By taking $c$ small this gives $Q\le T^{\min(\epsilon,\delta)/8}$.
Also $\log L=o(\log T)$ uniformly. Indeed if $h<D$ then
$K\ge100D$ and $D\ge2E$, so $E^2\log L\ll L$. If $h=D$ then
$E^2\ll L$ as well.

Divide $(T,(1+.005/E)T)$ into $r$ disjoint open intervals of
equal length. Use a fixed nonnegative smooth bump of supremum
at most one and positive integral rescaled into each such interval.
By the same explicit formula as for (2), now for Dirichlet
characters averaged with the coefficients of a reduced class,
the log-weighted sum of primes in (5) on interval $i$ is
$$
     \gg \frac{T}{Er\varphi(Q)}
      \quad\text{with error } O(T^{1-\delta}(1+Er)^3\log^2(2TQ)).
$$
More precisely the principal main term is $.005 T\int f_0/(Er\varphi(Q))$
for the chosen bump $f_0$ on $(0,1)$, with that error. Three
integrations by parts cost $O((1+Er)^3)$, character orthogonality
costs no factor of $\varphi(Q)$ in the error, and the prime powers
are absorbed since $\delta\le1/4$. All the polynomial factors in
$L$ are $T^{o(1)}$. Each interval therefore supplies at least
$T^{1-\epsilon}$ choices. They give distinct products by unique
factorization and the disjoint intervals. Also
$1<m/X<(1+.005/E)^E<1.01$.

It remains to verify that the sampled bits are the actual signs.
At $p=p_s$ the image of each length $l$ satisfies
$l\equiv1\bmod 2v_s$ and $l\equiv 2^u\bmod b$ by (5).
Thus $x^{2v_s}=2^{2v_s}$ and
$$
                      2^l=2x^{l-1}=2x^{j_u}\pmod p.
$$
In the common second band the only surviving indices of $A_n$
modulo $p$ are $p^e,2p^e$. With
$c_p=\operatorname{lcm}(1,\ldots,n)/p^e$ a unit, this gives
$A_n=c_p(Z+Z^2/2)^{p^e}$ in the residue field. Take the resultant
with $1+Z+\cdots+Z^{l-1}$. It is monic and $l-1$ even, so its
resultants with $Z$ and $Z+2$ are respectively 1 and $(2^l+1)/3$.
Consequently $V_l$ is a unit of sign $(3(1+2^l)/p)$, even when
$p\mid l$. Here $2^{1-l}$ and $c_p^{l-1}$ are squares and $p^e$
is odd. This proves that $Y_p$ consists of the $R_d$ bits. It
also shows that all those integers are units at the test primes.
The kernel of the resulting matrix is contained in $W_0$, where
its nullity is exactly $h$ minus the prescribed rank. A rational
square product of units must be in this kernel, proving §1.

## 5. Retaining rank after deletion of small valuations

The following transfer uses the first band, as in
[#965, §7](https://github.com/porarrirr/yamamura-conjecture/blob/e7f1e1d627efb0a89d13e3149bcea52631d15f3e/research/strategies/large-integer-shifts.md),
with the exponent from $Z(\delta)$. For $.6 n<p<.9 n$,
$A_n=c_p Z^p\bmod p$ with $c_p$ a unit. Each $R_d$ is then a
nonzero square modulo $p$ by the even degree and constant term 1
of the monic $\Phi_d$. Each is positive over the integers by
conjugate pairing. For any product with some negative test let
$D_0>1$ be its positive squarefree part. The quadratic character
of conductor at most $4D_0$ is nonprincipal and equals 1 throughout
this first-band prime interval. With a fixed smooth nonnegative
bump of positive integral supported there after dilation by $n$,
the log-weighted sum is $\gg n$ by the prime number theorem. The
Dirichlet version of (2) with fixed bump gives the upper bound
$O(n^{1-\delta}\log(4D_0 n))$, keeping just one logarithm from
the unit-height zero count. The prime-power error
$O(\sqrt n\log^2 n)$ is absorbed. Thus $\log D_0\gg n^\delta$
uniformly in the product. Any deletion of primes of total logarithm
less than a sufficiently small constant times $n^\delta$ preserves
the witnessed independence. This includes every prime up to
$c_1 n^\delta$ by Chebyshev's bound.

## 6. A finite example without the analytic input

The [script](../../Yamamura/Research/check_sampled_conductor_rank.py)
uses CPython 3.12.16, standard library only, assertions enabled.

```sh
python3 Yamamura/Research/check_sampled_conductor_rank.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/sampled.json
```

Set $A=3\cdot2^{13663}$, $b=81$, $D=16$, $K=300$. Here we allow
different band exponents and choose the signs in advance for the
full product alone. Enumerate the 298,573 positive divisors $v$
of $\operatorname{lcm}(1,\ldots,220)$ coprime to 3 and at most
12,000,000. Use $p=1+2bv$ in the common band for $[A,1.01A]$
with primitive $x$ and $p\nmid 2^b+1$. The primality test for
the selected rows is trial division. A floating point estimate
only initializes the integer search for the band exponent.
Select the first 299 positive full-product tests and the first
negative one, placing the negative one last. The 300 primes range
from 31,267 to 1,317,940,471. Their $U$ has 300 bits.

Take $n=q^{16}$ with $q$ the first integer starting at
$\lceil A^{1/16}\rceil$ congruent to 1 modulo $2^{450}U$ and
2 modulo 81 that passes the displayed order certificate in the code.
The conditions $2^{450}\mid q-1$, $q<2^{900}$ and
$227^{(q-1)/2}=-1\bmod q$ prove primality. Every prime divisor
has 227 of order divisible by $2^{450}$, so exceeds $\sqrt q$.
The degree has 13,665 bits and lies in the stated interval.
The script checks all 4,800 symbols directly using the exponents
$q^i$, as well as by phase reduction. It takes adjacent differences
of the bits for the $V_{q^i}$ to obtain the $R_{q^i}$ bits.
A Walsh transform of the row histogram evaluates the negative
counts at all $2^{16}$ subsets. The 65,534 nonempty proper subsets
give between **114 and 187** negatives, while the full product gives
**one**. The ranks on the first 299 and on all 300 rows are
therefore 15 and 16. These are counts on a deliberately chosen set
of tests, not a count of all detecting primes at this root.

The remaining pointwise question is different. At a prescribed root
one cannot choose (5) after selecting the primes. Nor does high
rank on proper products force a negative full-product test. The
example isolates the latter obstruction without furnishing any
residual root or any square discriminant.

## 7. A common table before the lengths are chosen

There is a different, uniform consequence of (2). Assume the same
$Z(\delta)$, with $X$ sufficiently large. For **every** integer
$2\le B\le L$ we can choose $B-1$ distinct primes in one common
second band and an even integer $U$ satisfying
$$
             \gcd(U/2,B)=1,\qquad \log U\ll_\delta B\log L.        \tag{6}
$$
They work simultaneously for **all** odd $n\in[X^2,1.01^2X^2]$
and **all** lengths $l\mid n$ with $U\mid l-1$. In a rational
square relation among those $V_l$, even across degrees, every
nonzero label $(l-1)/2\bmod B$ must occur evenly. In this assertion
the polynomial is formed separately at each actual degree.
If $B\le c_{\epsilon,\delta}L/\log L$ we have $U\le X^\epsilon$.
For example all odd roots $m\equiv1\bmod U$ in the interval
with $2B\nmid m^2-1$ are detected, by using $l=n=m^2$.

Here one has to allow different divisors of $B$. We give details
since restrictions on $U$ could otherwise force some of the labels
to disappear. Use the same $P,e,W,M$ as in §3 with $H=C\log L$,
$C>100/\delta$. Given a nonempty subset $S$ of $1,\ldots,B-1$,
choose a label with largest additive order $s$. Let $d\mid B$ contain
the full prime powers of $B$ at the primes of $s$ and no others.
By [#1037, §2](https://github.com/porarrirr/yamamura-conjecture/blob/dbd6b9a3fb44c588302e7c89ff8f6ecf76470ba9/research/strategies/mixed-residue-support.md),
the selected label retains order $s$ and has a singleton fibre
modulo $d$. For odd $d$ put $b=d$ and for even $d$ put $b=2d$.
Write $h_0=2b$, $J=\mathbb Q(\zeta_{h_0})$, and use compatible roots.
Let
$$
 c_0=\begin{cases}2/\zeta_b&d\text{ odd},\\
             \sqrt 2/\zeta_{2b}&d\text{ even},\end{cases}
 \qquad u_S=\prod_{j\in S}3(1+2\zeta_b^{2j}).
$$
For squarefree $t\mid B$ put $J_t=\mathbb Q(\zeta_{h_0t})$,
$F_t=J_t(c_0^{1/b})$ and $G_t=F_t(\sqrt{u_S})$. We have
$[F_t:J_t]=b$. In the odd case the valuation at 2 is 1 or 2.
In the even case $8\mid h_0$ and the valuation of $c_0$ at 2
is a power of 2, excluding $\ell$-th powers for odd primes $\ell\mid b$.
A square root of $c_0$ in a cyclotomic field would put $\sqrt[4]2$
in the union of cyclotomic fields, impossible by nonnormality.
Thus $c_0$ is not an $\ell$-th power for any prime $\ell\mid b$.
The cyclic radical group must have full order, since a proper
subgroup of multipliers would fix a radical power giving one of
these roots. Both fields are abelian over $J_t$. The reasoning
of §§2–3 gives (2) with the same error bound. Indeed $N\ll B^3$,
$\log|\Delta|\ll B^4$ by the same power bases, and one may omit
all primes dividing $6B(2^b-(-1)^b)$.

Use primes $p=1+h_0 v$ and put $D_v=2v$ for odd $d$ and $D_v=v$
for even $d$. For $(v,B)=1$ the exponent $D_v$ is invertible
modulo $b$. Set $x=(2^{D_v})^{D_v^{-1}\bmod b}$.
Then $x^b=1$ and $x^{D_v}=2^{D_v}$ since $(2/p)=1$ for even $d$.
There are $r_b=\varphi(h_0)/\varphi(b)$ embeddings of $J$ over a
specified primitive image of $\zeta_b$. The splitting condition
$c_0^{2v}=1$ gives $2^{D_v}=\zeta_b^{D_v}$ in both cases.
Consequently the weights for $t\mid v$ and for $t\mid v$ with a
negative product are respectively
$$
 \frac{a_{F_t}(p)}{b r_b[J_t:J]},\qquad
 \frac{a_{F_t}(p)-a_{G_t}(p)/[G_t:F_t]}{b r_b[J_t:J]}.              \tag{7}
$$
Each weight is that for $t=1$ times the indicator $t\mid v$ because
all matching embeddings lift with multiplicity $[J_t:J]$ exactly
in that case. This holds even when $(v,B)>1$. Both weights are
nonnegative and the second is bounded by the first. On $(v,B)=1$
they are indicators for primitive $x$ and for primitive $x$ with
the required sign. This uses $\zeta_b^2$ of order $d$ in $u_S$.

The unsigned log-weighted main term is
$M g(t)/(b r_b)$ with $g(t)=\varphi(h_0)/\varphi(h_0t)$.
The signed selection has half that main term when $[G_t:F_t]=2$
and is zero when the degree is 1. We use exact inclusion-exclusion
for $(v,B)=1$. If $s>3$, the odd valuation from
[#1037, §2](https://github.com/porarrirr/yamamura-conjecture/blob/dbd6b9a3fb44c588302e7c89ff8f6ecf76470ba9/research/strategies/mixed-residue-support.md)
is over some $\rho\ge5$ outside $2b$. It uses
[Granville, Theorem 1](https://arxiv.org/pdf/1212.6306#page=2)
at base 2, also [#994](https://github.com/porarrirr/yamamura-conjecture/pull/994).
For $\rho\nmid t$ the field $F_t$ stays unramified there, so
$[G_t:F_t]=2$. Sift first away from $\rho$. If $\rho\mid B$,
subtract the unsigned upper bound for $\rho\mid v$ after the
other exclusions. This leaves at least $1/2-g(\rho)\ge1/4$
times the unsigned main term away from $\rho$.

For $s=2$ we have $d$ a power of 2 and $u_S=-3$. For $s=3$ we
have $d$ a power of 3 and the product is either $\pm3\sqrt{-3}$
or 27 times a square in $J$ (order-two labels contribute 9).
The singleton at order three has odd valuation at 3 in $J_t$
because the ramification index is twice an odd integer and
$F_t/J_t$ has odd degree. For $s=2$ the only possible extra
prime to omit first is 3, and for the order-three pair it is 2.
Away from this prime the last degree is two, by unramifiedness
at 3 for $-3$, and by $i\notin J_t$ and odd radical degree for 27.
If the extra prime divides $B$, all its multiples in $v$ have
positive product already. Indeed $3\mid v$ gives $p\equiv1\bmod3$
for $-3$, and $2\mid v$ gives $p\equiv1\bmod12$ for 27. Equivalently
the respective square root is then in $J_t$ for $t$ divisible by
the extra prime. Thus nothing negative is lost in this final exclusion.

For every prime $\ell\mid B$, $1-g(\ell)\ge1/\ell$. The surviving
main term is therefore $\gg M/B^2$. Summing (2) over at most $B$
divisors costs $O_\delta(P^{1-\delta}L^{11})$, negligible for our
choice of $C$. We have more than $B$ distinct witness primes for
each nonempty subset since an individual surviving weight costs
at most $O(\log P)$. Every unit sign row now uses labels
$j=1,\ldots,B-1$ and entries $3(1+2x^{2j})$.

While fewer than $B-1$ independent rows have been chosen, take
a nonzero binary vector annihilating all of them. Choose an unused
prime whose row pairs to 1 with that vector. This increases the
rank, with no union bound or simultaneous prescription. At full
rank take $U=2\operatorname{lcm}_p v_p$. This gives (6).
For each admissible length, $D_v\mid l-1$ and $b\mid 2B$ give
$2^l=2x^{l-1}=2x^{2j_l}$ modulo the prime. Section 4 proves the
assertion about $V_l$. This proof uses only the projection and odd
valuation from #1037, independently of its fixed-field sieve.
The argument chooses $U$ in (6) after choosing the rows.

### The same 300 primes in two different degrees

In §6 the same rows actually have rank 80 on **all** nonzero
labels modulo 81. Taking $j=l-1\bmod81$ merely permutes columns
from §7. Before the last row the rank is 79. With the $U$ of §6,
more than $10^{1964}$ odd roots $m\equiv1\bmod U$ with
$m^2\in[A,1.01A]$ have $m^2\not\equiv1\bmod81$. The script
counts the corresponding progressions modulo $81U$ exactly.

Keep every one of these primes. This time take $n'=q'^{18}$
where $q'\equiv8\bmod81$, $q'\equiv1\bmod 2^{400}U$,
$q'<2^{800}$, $227^{(q'-1)/2}=-1\bmod q'$ and
$n'\in[A,1.01A]$. The script finds the first such certified prime
as in §6. Now 8 has order 18 modulo 81. Exactly the last length
has zero label, and the other 17 labels are distinct and nonzero.
Thus all 300 tests are positive on the full product, even though
the matrix has rank 17 and every one of the 262,142 nonempty proper
products has a negative test. Direct powering and binary enumeration
give between 112 and 188 negative tests for each such proper product.
The script checks a separate prime $p=1663$ with $e=1277$ which is
in the second band of $n'$ and **does** detect the full product.
The failure is confined to this table. The remaining obstruction
is to find such an outside test for an arbitrary root, or to certify
a surviving odd valuation without using the second band.
