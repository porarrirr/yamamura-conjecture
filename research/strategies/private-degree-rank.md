# Independent splitting fields in every short interval of roots

For [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871),
node `odd-composite-witness`. This is an unconditional paper argument.
It concerns independence **across different degrees**. The
[short progression construction](https://github.com/porarrirr/yamamura-conjecture/pull/928)
gives a nearby root with an odd valuation using
[the simple zero test](https://github.com/porarrirr/yamamura-conjecture/pull/921).
Here the test primes can be made private to their respective degrees.
In particular one can work on the square-root length scale with a fixed modulus.
The packet independence results [#638](https://github.com/porarrirr/yamamura-conjecture/pull/638)
and [#917](https://github.com/porarrirr/yamamura-conjecture/pull/917)
instead look inside individual degrees.

## Statement

Write $F_n=1+\sum_{j=1}^n X^j/j$, $D_n=\operatorname{disc} F_n$,
$L_n=\operatorname{lcm}(1,\ldots,n)$,
$G_n=1+\cdots+X^{n-1}$ and $R_n=\operatorname{Res}(G_n,L_nF_n)$.
Let $T$ be sufficiently large and $P=\sqrt T$. Take an integer
$1\le W\le P^{0.0005}$ and any class $a\bmod W$ containing odd integers.
Take **either** interval $(T,T+H]$ or $[T-H,T)$, where
$$
          1000 W^2\sqrt T\le H\le T^{0.7}.
$$
There are $N\ge T^{0.304}$ distinct primes $p_i\asymp P$ and disjoint
sets $\mathcal M_i$ of odd composite integers in the interval, all in the
chosen class, each set of size $\gg H/(W\sqrt T)$, satisfying
$$
 v_{p_i}(R_{m^2})=\mathbf1_{i=j}
        \quad\text{for every }m\in\mathcal M_j.                  \tag{1}
$$
The exponent here is exactly one on the diagonal for the **integral
resultant**. For the rational discriminant it is the *parity* that agrees.

Choose any $m_j\in\mathcal M_j$ independently. Then all $2^N-1$
nonempty subproducts of the discriminants are nonsquares. The Galois
group of the compositum of the splitting fields is the **full direct
product** $\prod_j S_{m_j^2}$. In particular, the assertion holds within
each sufficiently large strict third-quarter block by placing the
interval in that block. Section 5 retains prescribed local data near
even a putative residual root.

The point $T$ itself is excluded from the intervals. These facts do
not determine the discriminant at $T$ when $T$ is an odd integer.

## 1. Large order factors with a prescribed coprimality condition

**Lemma.** Fix $0<a<b$. For all sufficiently large $P$, uniformly in
integers $1\le W\le P^{0.0005}$, there are
$\gg_{a,b}P/(\log P\log\log P)$ primes $p\in(aP,bP]$ such that
$$
 p\equiv3\pmod8,\qquad \gcd((p-1)/2,W)=1,\qquad
 s=P^+(p-1)>P^{0.609},\qquad s\mid\operatorname{ord}_p(-2).
$$
Here $P^+$ denotes the largest prime factor. The selected primes yield
$\gg_{a,b}P^{0.609}/(\log P\log\log P)$ distinct $s$. Each $s$ has
multiplicity one in $p-1$. The order of $-2$ is odd, since
$(-1/p)=(2/p)=-1$ and $v_2(p-1)=1$.

**Proof.** Set $H=(b-a)P$, $D=\prod_{\ell\mid W,\ \ell>2}\ell$
over primes, and
$$
 A=\prod_{\ell\mid D}\frac{\ell-2}{\ell-1},\qquad B=HA/4.
$$
We have $A\gg1/\log\log P$. For $\ell\le\log P$ use Mertens' product
and $(\ell-2)/(\ell-1)=(1-1/\ell)(1-1/(\ell-1)^2)$. Larger divisors
contribute $O(1/\log\log P)$ to $|\log A|$ since there are at most
$\log W/\log\log P$ of them.

First impose just the congruence and coprimality conditions. The latter
amounts to $\sum_{d\mid D,\ d\mid p-1}\mu(d)=1$, as $(p-1)/2$ is odd.
Use [Bombieri–Vinogradov, Theorem 1](https://kskedlaya.org/18.785/bombieri.pdf)
at both endpoints for the class $3\bmod8$, $1\bmod d$. The total
weight $\log p$ of these primes is
$$
 H\sum_{d\mid D}\frac{\mu(d)}{\varphi(8d)}+o(B)=B+o(B).
$$
This also holds with weight $\log(p-1)$. Here and below we can use
prime-only weights in Bombieri–Vinogradov. For moduli up to
$8P^{0.4985}$ the total cost of deleting prime powers, even with an
extra $\log P$ weight, is $O_{b}(P^{0.9985}\log^3 P)=o(B)$.
This modulus range lies below the classical level for any fixed log
saving and large $P$.

Expand $\log(p-1)=\sum_{\ell^k\mid p-1}\log\ell$. The 2-part costs
$O(B/\log P)$, and primes dividing $D$ do not occur. For odd
$\ell\nmid D$ with $\ell^k\le P^{0.498}$ impose $p\equiv1\bmod\ell^k$
as well. The moduli $8d\ell^k$ are distinct as $d=\gcd(8d\ell^k,D)$,
and are at most $8P^{0.4985}$. Thus the total Bombieri–Vinogradov
error is still $o(B)$ after weighting by $\log\ell$. Dividing the
weighted prime counts by the lower bound $\log(aP)$ for $\log p$
gives a contribution at most
$$
 \frac{B}{\log(aP)}
 \sum_{\ell^k\le P^{0.498}}\frac{\log\ell}{\varphi(\ell^k)}
 +o(B)=(0.498+o(1))B.
$$
Here the sum through $z$ is $\log z+O(1)$ by Mertens' first theorem
and absolute convergence of the correction terms. Higher powers
$\ell^k>P^{0.498}$ with $k\ge2$ cost $O_b(P^{0.751}\log P)$ by counting
multiples. For $\ell\le P^{0.249}$ sum a geometric tail starting at
the first eligible power, and above that cutoff sum $O_b(P/\ell^2)$.

For $P^{0.498}<\ell\le P^{0.609}$ there are exactly
$\prod_{q\mid D}(q-2)=A\varphi(D)$ eligible reduced classes modulo
$8D\ell$ with $p\equiv1\bmod\ell$. Indeed each $q\mid D$ excludes
0 and 1. The interval [Brun–Titchmarsh inequality, Montgomery–Vaughan,
Theorem 2 (1.10)](https://doi.org/10.1112/S0025579300004708) gives a
total contribution at most
$$
 2B\sum_{P^{0.498}<\ell\le P^{0.609}}
 \frac{\log\ell}{(\ell-1)\log(H/(8D\ell))}
 \le \left(2\log\frac{0.5015}{0.3905}+o(1)\right)B.
$$
Indeed for $t=\log\ell/\log P$ the denominator logarithm is at least
$(0.9995-t)\log P+O_{a,b}(1)$, uniformly positive. Partial summation
using $\sum_{\ell\le z}\log\ell/(\ell-1)=\log z+O(1)$ gives the
integral of $1/(0.9995-t)$ over $[0.498,0.609]$.

Since $0.498+2\log(0.5015/0.3905)<0.999$, at least $0.001B$ of the
weight remains for large $P$. Each contributing prime has just one
prime divisor $s>P^{0.609}$ of $p-1$, occurring once, and contributes
at most $\log(bP)$. If $s$ misses the order, that order is at most
$bP^{0.391}$ and $p$ divides
$\prod_{1\le j\le bP^{0.391}}((-2)^j-1)$. This nonzero integer has log
absolute value $O_b(P^{0.782})$, so deleting such primes is negligible.
Finally each $s$ accounts for at most $1+H/s=O_{a,b}(P^{0.391})$ primes.
This proves both counts without GRH.

## 2. Many simple zeros per prime

Apply §1 with $a=0.41^{1/4}$, $b=0.43^{1/4}$ as interval constants.
Retain one $p_i$ per distinct $s_i$, temporarily using all indices.
For one such $p$ write $q=(p-1)/2$ and $e_p=\operatorname{ord}_p(-2)$.
Then $s\mid e_p\mid q$. For every integer $m$ in our root interval
we have $2p^4<m^2<3p^4$. We seek odd $m$ in the prescribed class
with $q\mid m$ and $p\nmid m$. The odd multiples of $q$ in the
class form a progression of step
$$
                      S=q\operatorname{lcm}(2,W)
$$
by coprimality and oddness of $q$. In particular $S\le WP$ and
$S\gg WP$. The interval supplies $N_p=H/S+O(1)$ terms, at least
$1000W-1$. At most one is divisible by $p$, since $p\nmid S$ and
$N_p\ll T^{0.2}=o(p)$. Each is composite since $1<q<m$.

Here is the digit argument of [#928, §§4.3–4.4](https://github.com/porarrirr/yamamura-conjecture/blob/f25acfd1cd5bb1db69576c5883232f5cb20c9c21/research/strategies/local-resultant-period.md)
with its costs retained. For $n=m^2$ put
$$
 j=\lfloor m^2/p^3\rfloor-2p,\qquad w=(-2)^{p^3},\qquad
 C_j=\sum_{u=1}^{2p+j}(p/u)w^u\pmod {p^2}.
$$
Here $0\le j<p$. Keeping just multiples of $p^3$ in $p^4F_n(-2)$
gives $C_j$. The terms $u=p,2p$ show $C_j\equiv0\bmod p$.
Call $j$ bad if $C_j=0\bmod p^2$.

The change in $m^2/p^3$ across a progression step is
$(2mS+S^2)/p^3$. It lies between 1 and $5W-1$ for large $T$:
use $p-1\le S\le(p-1)W$ and
$m/p^2\in(1.5,1.6)$ uniformly. Its variation throughout the
interval is $O(HW/T)=o(1)$. Hence successive $j$ increase strictly
with at most three possible gaps $h$, all at most $5W<p$.
If both $j$ and $j+h$ are bad, subtraction and division by
$p w^{2p+j}$ give
$$
                 \sum_{u=1}^h\frac{(-2)^u}{j+u}=0\pmod p.
$$
Clearing denominators yields a polynomial of degree at most $h-1$,
nonzero by evaluation at $-1$, where its value is $-2(h-1)!$.
There are at most $15W$ consecutive bad pairs in the whole list.
Since each good term accounts for at most two adjacent pairs, there
are at least $(N_p-1-15W)/2$ good terms. Removing the possible
multiple of $p$ leaves a set $B_i$ of size $\gg H/(WP)$.

For every $m\in B_i$, $e_p\mid m$ gives $(-2)^n=1\bmod p$.
As $p\nmid n$, the $n$th roots lift distinctly over an unramified
extension of $\mathbb Q_p$. Modulo $p$,
$$
      p^4F_n(X)=(X+X^2/2)^{p^4}.
$$
Among the nontrivial $n$th roots only the lift of $-2$ can contribute
positive valuation. At that lift $p^4F_n$ agrees with its value at
$-2$ modulo $p^2$ because its derivative vanishes modulo $p$.
Thus the valuation is exactly one. The remaining factor $L_n/p^4$ is
a unit, proving $v_p(R_n)=1$. This is the simple zero step of
[#921](https://github.com/porarrirr/yamamura-conjecture/pull/921).
For any other root in the interval with $s\nmid m$, $e_p\nmid m^2$.
The two reductions of $G_n$ and $p^4F_n$ have no common zero then,
so $v_p(R_n)=0$, whether or not $p\mid m$.

## 3. Removing interference across degrees

For $m\in B_i$, at most **one** other $s_j$ can divide $m$.
Indeed $s_i\mid q_i$ and $s_i s_j>P^{1.218}>q_i$, so any such
$s_j$ divides $m/q_i=O(P)$. Two distinct ones already have
product too large.

Choose indices independently with probability $1/4$. At a chosen $i$,
mark for removal the $m\in B_i$ divisible by some other chosen $s_j$.
Conditional on choosing $i$, the expected removed fraction is at most
$1/4$. With conditional probability at least $1/2$ at least half of
$B_i$ survives. Keep only those chosen indices that have at least half
left. Some choice keeps at least one eighth of the initial indices.
Take $\mathcal M_i$ to be the remaining elements at each kept index.
They satisfy (1) by §2, so are automatically disjoint. The count in §1
is $\gg T^{0.3045}/(\log T\log\log T)$, giving the stated exponent.

## 4. From the matrix to splitting fields

Since $n=m^2\equiv1\bmod8$, the resultant identity gives
$D_n=n L_n^{1-n} R_n$. Its prefactor is a rational square.
Equation (1) proves the squareclass assertion by taking the valuation
of any selected index of a nonempty product. By
[the checked odd-square equivalence](odd-square-galois-bridge.md)
all the individual groups are symmetric. Their natural root actions
are full since they act faithfully and have order $n!$.

Order the selected degrees increasingly. Suppose the compositum
of the preceding fields has the asserted direct product group.
Its intersection with the next splitting field is Galois over
$\mathbb Q$. The only nontrivial possibilities, by the normal
subgroups of $S_n$ for $n\ge5$, are the entire new field or its
quadratic sign subfield. In either case the intersection contains
$\mathbb Q(\sqrt{D_n})$ by the Vandermonde determinant.
But all quadratic characters of the preceding product are products
of its sign characters, contradicting independence. Trivial
intersection for two Galois extensions gives the induction step.

One can also retain all but at most $b$ of the chosen degrees
**over any fixed Galois extension with at most $b$ independent quadratic
characters**. Restrict the discriminant squareclasses modulo the
subspace corresponding to its quadratic fields and take a basis
among the images. The same intersection argument starts with that
extension in the base product. For example, another square degree
with root at least three, even one still under investigation, costs
at most one index by the alternating-group inclusion in the checked
bridge. This does not determine its sign character.

## 5. Preserving small tests near any prescribed root

As a consequence, fix $0<\epsilon<1/5$ and any sufficiently large odd
integer $T$. Put $X=\log T$, $Y=\lfloor c\sqrt X\rfloor$,
$Z=\lfloor cX\rfloor$ and $1\le J\le Y$ integral, with $c=c(\epsilon)>0$
sufficiently small. The construction can force **all** the chosen roots
to be within $T^{1/2+\epsilon}$ of $T$ and to agree with $T$ on:

* the binary block and quarter of the square degree;
* the Band-2 exponents and the residues $3(2^{m^2}+1)\bmod r$ at
  every prime $5\le r\le Z$;
* the leading $J$ base-$r$ digits, top exponent $e$ and normalized
  resultant $\operatorname{Res}(G_{m^2},r^e F_{m^2})\bmod r^J$ for
  every prime $r\le Y$.

This corollary uses the [paper periodicity and endpoint separation
in #928, §§1–4.1](https://github.com/porarrirr/yamamura-conjecture/blob/f25acfd1cd5bb1db69576c5883232f5cb20c9c21/research/strategies/local-resultant-period.md).
Indeed there is a side with constant digits and bands for a distance
at least $T\exp(-O(J(\log X)^4))=T^{1-o(1)}$. At a boundary take the
side containing the endpoint data. It suffices on this side to impose
$m\equiv T\bmod W$ with $\log W\ll Z+JY+Y^2$. Shrink $c$ so that
$W\le T^{\min(0.00025,\epsilon/4)}$ and take
$H=T^{1/2+\epsilon}/2$. This satisfies both length conditions.
These are finite-precision data. A zero modulo $r^J$ need not determine
the valuation. The large test primes giving (1) are outside both banks.

## 6. Verification boundary and exact checks

[PrivateDegreeRank.lean](../../Yamamura/Research/PrivateDegreeRank.lean)
verifies the passage from (1) to squareclass independence for the
actual discriminants. Its theorem `independent` takes integer primes
with diagonal divisibility, no squared diagonal divisibility and
off-diagonal nondivisibility of the full integer conductor products.
The identity in
[TruncatedLogConductorProduct.lean](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
identifies these products with $R_n$ after casting to the rationals.
More generally, `nonsquare_twist` needs only one private prime for
a chosen subfamily and allows an arbitrary integer multiplier coprime
to that prime. In particular one can discard indices whose primes
divide any specified nonzero twist and test all remaining nonempty
subproducts against that twist.

The construction of the matrix, the estimates and the direct product
argument are paper mathematics. No assertion about the existence of
a private prime for each prescribed root enters the Lean declarations.

Run `python3 Yamamura/Research/check_private_degree_rank.py` with
Python 3.12.16, standard library only. The script compares $C_j$
against the sum defining $p^4F_{m^2}(-2)$ at $p=11,19,43,59$, omitting
only terms vanishing individually modulo $p^2$ for the latter two.
The four quotients $C_j/p\bmod p$ are $3,18,6,56$.

For $T=175200976420$ and width $20337554=\lfloor T^{0.65}\rfloor$
it enumerates 18 primes using $s>P^{0.6}$, of which 17 also meet
$s>P^{0.609}$. Each has a distinct $s$. It finds 18 strict-Q3
composite roots $m\equiv1\bmod30$ of total span $4770780$.
It verifies all 18 diagonal digit conditions and all 306 ordered
off-diagonal exclusions directly, including the power residue, with
all pairs in the common band. The finite check only needs $s\mid e_p$
and the verified exclusions. It does not test the asymptotic lower
bound on the number of roots or the threshold on $W$.

No zero test at any one of these neighbouring degrees proves the
corresponding zero test at the original $T$. The pointwise residual
obligation remains open.
