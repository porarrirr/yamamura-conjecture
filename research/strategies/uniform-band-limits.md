# How far can a local test be forced to miss in every dyadic block?

For [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
This is a refutation of a restricted selector. The analytic estimates,
construction and asymptotic conclusion are paper proof candidates.
[UniformBandLimits.lean](../../Yamamura/Research/UniformBandLimits.lean)
checks the residue implication in §2 for the actual integer resultants.

## 1. Simultaneous cutoffs

Write $X=2^{k/2}$, $t=\log X$, $L=\log t$, and let $I$ be the
open interval of roots $(\sqrt{3/2}\,X,\sqrt{7/4}\,X)$.
For $n=m^2$, put
$e_p=\lfloor\log n/\log p\rfloor$, $b_p=\lfloor n/p^{e_p}\rfloor$.
Let $F_n=1+\sum_{i=1}^n Z^i/i$, $D_n=\operatorname{disc}(F_n)$,
$A_n=\operatorname{lcm}(1,\ldots,n)F_n$ and
$R_d=\operatorname{Res}(\Phi_d,A_n)$ for $1<d\mid n$.

**Claim.** Fix positive integers $a_1,\ldots,a_r$, put $E=\sum a_i$,
and fix $\epsilon>0$ and $0\le\delta<5/37$.
For sufficiently large $k$, take any subinterval $J\subset I$
of length $H\ge c_0 X^{1-\delta/E}$, for fixed $c_0>0$.
There is a small constant $c>0$ depending only on these fixed data.
Write

$$
 Y=c\sqrt{tL},\qquad Z=c\,tL^2/\log L.
$$

Choose **any** real $1\le B\le Y$. At least
$\gg (H/X)^r X^{(1-\epsilon)/E}$ distinct roots
$m=\prod_i q_i^{a_i}$ in $J$, with distinct primes $q_i\asymp X^{1/E}$,
have all the following properties simultaneously.

* Every $R_d$ is $1\bmod8$.
* Every $R_d$ is $1\bmod p$ at every odd prime in the union below.

| Condition on the leading digit | Range of $p$ |
| --- | --- |
| Any digit | $p\le Y$ |
| $b_p\le B$ | $p\le Y^2/B$ |
| Any digit obeying the displayed bound | $p\,b_p(1+\log b_p)^2\le Y^2$ |
| $b_p=2$ or $3$ | $p\le Z$ |

Thus **each factor** is a nonzero local square, as is $D_n$.
At every other odd $p\le n$ with $b_p=1$, all these quantities
are also local squares by the monomial reduction, without requiring
that each individual residue equal 1. In particular this includes
the degree prime when $r=1$. The choices for different $B$ need not
give the same roots. For prime roots the count is $\gg H X^{-\epsilon}$.

The second and third bands require only factors of $p-1$ and $p+1$
outside a fixed set of small primes. The second logarithm in $Z$
comes from sharing these factors, in addition to counting how often
a prime is in the band. The restriction to one of these bands matters.

### Comparison and scope

* [#407](https://github.com/porarrirr/yamamura-conjecture/blob/2704cefe626c899f1583a61239d2a0d9fa558ad2/research/failures/adaptive-band-quadratic-log-escape.md)
  chooses a subinterval before imposing the root congruences, using
  the actual factor degrees. Its cutoffs are of orders $\sqrt t$
  for all bands and $t$ for bounded bands.
* [#574](https://github.com/porarrirr/yamamura-conjecture/blob/efeede5fc52608e987cb716a15ca425a622ac858/research/failures/weighted-band-prime-bank-ceilings.md)
  reaches the all-band scale $\sqrt{tL}$ on an arbitrarily large
  fraction of blocks by averaging over degrees.
  [#612](https://github.com/porarrirr/yamamura-conjecture/blob/0bf869b2d7ad6362aa33e75784e5bb54211aeab7/research/strategies/growing-local-square-deserts.md)
  gives counts in every block at the $\sqrt t$ scale for prime roots
  and treats very short windows for general integer roots.
  We estimate the leading digits **over primes at a fixed degree**
  and then compress the two adjacent periods. There is no averaging
  over the block index or assumed independence of logarithms.
* [#576](https://github.com/porarrirr/yamamura-conjecture/blob/afcdb0cacab8930fe255a6317b78b6bb98ea868e/research/failures/polynomial-valuation-escape.md)
  concerns even valuations at much larger primes. The extra condition
  here is squareness of units. The fixed bank in
  [#893](https://github.com/porarrirr/yamamura-conjecture/blob/dda4ba7ce51166d24d63c79cfab483ddd66316f9/research/strategies/dual-band-quarter-selector.md)
  leaves a congruence class open. The finite block in
  [#950](https://github.com/porarrirr/yamamura-conjecture/blob/0a0e7a77302b41d135affcdc3342b2cfeb6e2a70/research/strategies/whole-square-block.md)
  has no such exception. The present asymptotic result implies
  no effective restriction at that specific index.

## 2. From periods to individual conductor residues

Choose a common open subinterval of $J$ on which the pairs $(e_p,b_p)$
are constant for every odd $p\le Z$. Its length can be taken
$\gg H/Z^2$, as there are at most two possible exponents per prime
(the ratio of endpoint degrees is below 2), and hence at most $2p$
cuts at degrees $j p^e$. Fix a real degree $n_0$ in the interior
by squaring any root in this subinterval. All digit estimates below
are uniform in this choice.

At a selected odd prime write $b=b_p$, $e=e_p\ge1$ and
$u=\operatorname{lcm}(1,\ldots,n)/p^e$. The reduction of $A_n$ is

$$
 \bar A_n=u H_b^{p^e},\qquad H_b(Z)=\sum_{j=1}^b Z^j/j
                       \quad\text{over }\mathbb F_p.
$$

Indeed only the positive indices $jp^e$ contribute and the constant
term vanishes. Include in a common modulus $M$ the factors $p-1$
and $p^{d_f}-1$ for the degrees $d_f$ of distinct monic irreducible
factors $f\ne Z$ of $H_b$. Include $p$ if $H_b(1)=0$.
The combined log cost at this prime is at most $(b+1)\log p$ by
$\sum d_f\le b-1$. For $p>11$ with $b=2,3$ one can instead include
just $p^2-1$. Indeed $H_2(1)=3/2$, $H_3(1)=11/6$ and $d_f\le2$.
Include 2 in $M$ and always take lcm. At the finitely many smaller
primes the full rule suffices.

Require each prime $q_i$ to be $1\bmod M$. Then every divisor $s$
of $n$ is also $1\bmod M$. In a splitting field, each root $x$
of $\bar A_n$ satisfies $x^s=x$ by the finite field order, including
$x=0$. If $x=1$ occurs then $s\equiv1\bmod p$ by construction.
Therefore $G_s(x)=1$ for $G_s=1+\cdots+Z^{s-1}$, by summing the
geometric series or evaluating at 1. The leading coefficient $u/b$
raised to $s-1$ is 1. The even degree of $G_s$ removes the sign in
resultant reciprocity, giving

$$
 \prod_{1<d\mid s}R_d=\operatorname{Res}(G_s,A_n)\equiv1\bmod p .
$$

The same integer polynomial $A_n$ occurs for every $s$.
Monicity of $G_s$ makes a drop in the degree of $A_n$ harmless.
Repeated roots just repeat a factor 1. Induct on $s$ to conclude
$R_s\equiv1$ for each $s>1$, including $s=n$.

The Lean declarations `divisor_product_one` and `all_conductors_one`
prove this implication for an arbitrary field image of the integral
polynomial, assuming splitting and the displayed power conditions on
the roots and leading coefficient at the required lengths. They
include the identity-root proviso and the degree drop. The finiteness
and size estimates producing the periods remain on paper.

At $p=2$ put $W=2^{k-2}$ and remove the odd scalar
$\operatorname{lcm}(1,\ldots,n)/2^k$. Modulo 8 the polynomial becomes
$P(Z^W)$ with
$P=4Z+2Z^2+4Z^3+Z^4+4Z^5+6Z^6$ by the same coefficient calculation.
The scalar has even exponent $\varphi(d)$ and $W$ permutes the
primitive $d$-th roots. Remove the monomial $Z^4$, of norm one,
and write $P/Z^4=1+2C+4D$ with $C=Z^{-2}+3Z^2$ and
$D=Z^{-3}+Z^{-1}+Z$. All $q_i>3$. Over the primitive $d$-th roots
the trace of each power with exponent coprime to $d$ is $\mu(d)$.
Hence $\operatorname{Tr} C=4\mu(d)$, $\operatorname{Tr}D=3\mu(d)$,
$\operatorname{Tr} C^2=10\mu(d)+6\varphi(d)$. The second elementary
symmetric sum of the $C$ values is
$8\mu(d)^2-5\mu(d)-3\varphi(d)\equiv\mu(d)\bmod2$. Expanding the
norm modulo 8 gives $1+2\operatorname{Tr} C+4\operatorname{Tr}D+
4e_2(C)\equiv1$. This calculation is in algebraic integers and the
symmetric sums are integers.

Finally $D_n=n\operatorname{lcm}(1,\ldots,n)^{1-n}\prod_{1<d\mid n}R_d$
by the [exact product identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean).
The prefactor is a rational square. The unit criteria at 2 and at
odd $p$ now apply even if the rational discriminant has a denominator.
In the first band the reduction is $u Z^{p^e}$ and each $R_d$
reduces to $u^{\varphi(d)}$, a square unit.

## 3. Counting active primes at a fixed degree

Work in a dyadic interval $P<p\le2P$, $t^{1/4}/2\le P\le t^2$.
Write $l=\log P$, $T=\log n_0\asymp t$.
If $j\le b_p<2j$ with $1\le j\le2P$, the fractional part
of $T/\log p$ belongs to

$$
 [\log j/\log(2P),\ \log(2j)/\log P].
$$

This has length $O(1/l)$ uniformly in $j$. A smooth nonnegative
majorant on the circle is a translate of the periodization of
$\psi(l x)$ for fixed smooth compactly supported $\psi$ equal to
one on $[-4,4]$. Call it $w$ and put $V(y)=w(T/\log y)$,
$\beta=\int_0^1 w\asymp1/l$. For every $d\le P^{1/3}$ and any
residue $a$ we have for some absolute $\nu>0$

$$
 \sum_{\substack{P<y\le2P\\y\equiv a\bmod d}} V(y)
   =\beta P/d+O(P^{1-\nu}/d).                                   \tag{1}
$$

Here only **integer** progressions are needed. The Fourier
coefficients are bounded by $O_A(l^{-1}(1+|h|/l)^{-A})$ for every
$A$, with summable absolute values uniformly bounded. Truncate at
$|h|=P$ with negligible error. For $h\ne0$ set $H_0=P/d$.
On the progression the sixteenth derivative of $hT/\log y$ in its
integer parameter has size $\asymp (|h|T/l^2)H_0^{-16}$ and
constant sign. This follows by differentiating the reciprocal
logarithm, whose $k$-th derivative has leading term
$(-1)^k(k-1)!y^{-k}(\log y)^{-2}$ for fixed $k\ge1$.
The factor $|h|T/l^2$ is between $P^{.4}$ and $P^{5.2}$ for
large $P$ and $H_0\ge P^{2/3}$. Hence the derivative itself is
smaller than $P^{-5}$ but its product with $H_0^{16}$ exceeds
$P^{.3}$. All three terms in
[Heath-Brown, theorem 1](https://arxiv.org/pdf/1601.04493#page=3)
save a power with epsilon sufficiently small, after negating the
phase if necessary. This proves (1). Related moving-band weights
appear in [#829](https://github.com/porarrirr/yamamura-conjecture/blob/83f23073a0a779e4005d24ae62540c429ff21cf0/research/strategies/sublog-root-windows.md).

We need two consequences, uniformly in the interval and the digit.

1. There are $O(P/l^2)$ primes in the above digit range.
2. For $u\le l^4$ and either sign, there are
   $O(P/(\varphi(u)l^3))$ such primes with $(p\pm1)/u$ prime.

For the first, sieve integers of weight $V$ excluding $0\bmod r$
at odd primes $r\le P^\xi$ with a small fixed $\xi>0$.
For the second, in the progression $y\equiv\mp1\bmod u$ use the
parameter $z=(y\pm1)/u$ and sieve $z$ and $uz\mp1$. Exclude
$z\equiv0\bmod r$ when $r\mid u$, and two classes otherwise.
Both primes sought exceed $P^\xi$. Equation (1) applies modulo $ud$
for classes modulo $d$ in $z$, even when $(u,d)>1$, by substitution.
The two upper products by Mertens are respectively

$$
 \ll \frac{\beta P}l,\qquad
 \ll \frac{\beta P}{u l^2}
        \prod_{\substack{r\mid u\\r>2}}\frac{1-1/r}{1-2/r}
 \ll \frac{\beta P}{\varphi(u)l^2},
$$

since $(1-1/r)^2/(1-2/r)=1+O(1/r^2)$.

Here are details of the upper truncation. In the groups
$(z_0^{2^{-i-1}},z_0^{2^{-i}}]$ for $z_0=P^\xi$, truncate
inclusion-exclusion at even order $2(i+1)$. Multiply these nonnegative
upper bounds. The sum of local densities in a group is bounded and
the survival product bounded below, by Mertens and $r>2$.
The excess over the independent product in each group is at most
$C^{2(i+1)}/(2(i+1))!$ under independent densities. The relative
losses thus have bounded product. All divisors have size at most
$P^{\xi\sum_{i\ge0}2(i+1)2^{-i}}$. Take the exponent below $1/4$.
Equation (1) applies even after multiplying by $u$. The errors
sum to $\ll P^{1-\nu}l^2/u$ by
$\sum_{d\le P}\mu^2(d)2^{\omega(d)}/d\ll l^2$, with $u=1$
in the first estimate.

## 4. The three costs

The modulus depends only on the frozen digits. For the first three
rows of the table, primes up to $t^{1/4}$ cost $O(t^{1/2})$ in
$\log M$ by $b_p<p$ and Chebyshev. On larger dyadic intervals
$\log P\asymp L$. For a digit bin $j\le b_p<2j$ the first estimate
of §3 gives total log cost $\ll jP/L$. We can now sum geometrically.

* For $p\le Y$ sum over dyadic $j\le 2P$ and then dyadic $P$.
  The result is $O(Y^2/L)$.
* For $b_p\le B$ and $p\le Y^2/B$ the result is
  $O(B(Y^2/B)/L)=O(Y^2/L)$, independently of $B$.
* For $j=2^i$ in the third row we need only
  $P\le Y^2/[j(1+\log j)^2]$. The sum for this $i$ is
  $O(Y^2/(L(1+i)^2))$, again giving $O(Y^2/L)$ in total.

Finally let $M_{23}$ be the lcm of $p^2-1$ for the primes above 11
in the last row. We claim

$$
 \log M_{23}\ll \frac{Z\log\log Z}{(\log Z)^2}.                  \tag{2}
$$

It suffices to use the two separate lcms for $p-1$ and $p+1$ and
multiply them. Set $R=Z/(\log Z)^3$. Prime factors at most $R$
contribute $O(R)$ even with multiplicity, since the exponent is
bounded by $\log(Z+1)/\log r$ and $\pi(R)\ll R/\log R$.
Larger factors occur to exponent one. Such a prime $q\mid p\pm1$
requires $p\pm1=uq$, $u\le2(\log Z)^3$. Also $p\ge R-1$,
so $\log P\asymp\log Z$ on every relevant dyadic interval.
Apply the second estimate of §3 with $j=2$ (covering exactly 2
and 3), sum over $u$ and dyadic $P$, and pay $\log(Z+1)$
per occurrence. This gives (2), using
$\sum_{u\le V}1/\varphi(u)\ll\log(2V)$, obtained by expanding
$u/\varphi(u)=\sum_{d\mid u}\mu^2(d)/\varphi(d)$.
Paying separately for every $p^2-1$ without using the lcm would
give only $O(Z/\log Z)$.

Consequently $\log M\ll t^{1/2}+(c^2+c)t$ uniformly in the cell
and $B$. For any fixed $\eta>0$ we can arrange $M\le X^\eta$
by choosing $c$ sufficiently small, then $X$ sufficiently large.

## 5. Supplying prime factors in the same interval

Let $m_0$ be the midpoint of the chosen open subinterval. Choose
distinct positive constants $c_i$ with $\prod c_i^{a_i}=1$ by
dividing any distinct positive numbers by their weighted geometric
mean. Take disjoint intervals about $c_i m_0^{1/E}$ of relative
radius $\lambda H/(X Z^2)$ for a sufficiently small fixed $\lambda>0$.
All products with the prescribed exponents then stay inside the cell,
since their relative change is $O_E(\lambda H/(X Z^2))$.
Write the intervals as $(x_i-h_i,x_i]$, shortening them if necessary.
Then $x_i\asymp X^{1/E}$ and
$h_i\asymp x_i H/(X Z^2)\ge x_i^{1-\delta'}$ for any fixed
$\delta<\delta'<5/37$ and large $X$.

We apply [Thorner–Zaman, theorem 1.1 and (1.2), (1.7)–(1.8)](https://arxiv.org/pdf/2108.10878#page=2)
to the reduced class $1\bmod M$ in each interval.
For clarity, shrink the modulus exponent until $M\le x_i^\alpha$
with $\delta'+3\alpha/2<5/37$ strictly, leaving room for the
theorem's epsilon. The worst exponent there is $32/37$.
In the relative error the denominator of the exponential is
$\le\alpha\log x_i+o(\log x_i)$, since
$\log(x_i/h_i)=O(\log x_i)$. Shrink $\alpha$ further, holding the
theorem's epsilon fixed, so the relative error is below $1/2$.
Even with an exceptional zero the factor in the main term is
$\gg M^{-1/2}$ by (1.2) and (1.7). Thus the number of primes is
$\gg h_i/(M^{3/2}\log x_i)$. The parameter $\eta$ in §4 can be
chosen as small as needed for these inequalities.

Multiply over the disjoint prime intervals. The tuple determines
a distinct $m$ by unique factorization and disjointness, and we get

$$
 \gg \frac{X^{r/E}(H/X)^r}{Z^{2r} M^{3r/2}(\log X)^r}
 \gg (H/X)^r X^{(1-\epsilon)/E}
$$

by shrinking $\eta$ in terms of $\epsilon,E,r$. This finishes §1.
The proof follows the order of choices in #407. No modulus is chosen
after the primes $q_i$ have been found.

**How this constrains a proof.** A bound forcing a second-band
detector at every such root must exceed $Z$ on these examples.
The local obstruction does not imply that the roots are residual.
For example, if one uses the separate exceptional-set estimate
proposed in [#945 §1](https://github.com/porarrirr/yamamura-conjecture/blob/e8db6763b0f1adc659a99559a061c175aec15cbc/research/strategies/signed-band-concentration.md),
its $\exp(O(L^2))$ possible residual roots are fewer than the above
count in a whole block for $0<\epsilon<1$. Under that additional
paper result, all but a negligible proportion of the constructed roots
in a whole block have a larger second-band detector. Nothing in
the present construction uses that estimate, or resolves the
remaining pointwise problem.

## 6. Finite controls

Run `python3 Yamamura/Research/check_uniform_limits.py`
(Python 3.12.16 and SymPy 1.14.0). These are two finite constructions
with explicit cutoffs, independent of the unspecified asymptotic
constant. Use all odd primes through 37, leading digits up to 5
through 73, and digits 2 and 3 through 600. For the last range
above 73 include $p^2-1$ and omit $p$.

| Root | Dyadic index $k$ | Bits in $M$ | Bits in lcm above 73 | Selected primes | Divisor tests | Larger detector $(p,e)$ |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Prime | 1920 | 143 | 93 | 24 | 48 | $(857,197)$ |
| Product of two primes | 3840 | 125 | 74 | 22 | 176 | $(619,414)$ |

Use the center $319\cdot 2^{960r-8}$ for $r=1,2$.
The script factors each required $H_b$ over its prime field to form
the periods. For $q=1+k'\operatorname{lcm}(2^{483},M)$ it certifies
primality using a base $a$ with $a^{(q-1)/2}\equiv-1\bmod q$.
Indeed any prime divisor of $q$ must be $1\bmod 2^{483}$ by the
order of $a$, and $2^{966}>q$. Base 43 works for the first root
and 41 for both factors of the second. All leading digits through
600 are rechecked at the resulting degree.

For every selected prime and every nontrivial $s\mid n$ the script
verifies $Z^s=Z$ modulo the radical of $H_b$ using the full exponent,
as well as the scalar and identity conditions. It checks the
larger witnesses by direct powering. Neither example is a residual
root. The script does not expand a resultant of degree $2^{1920}$
or greater.
