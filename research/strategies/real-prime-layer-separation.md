# Prime squares: lower-layer odd valuations modulo every upper conjugate

Paper candidate for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870).
The explicit estimate uses the external Dedekind ERH statement for all
number fields. There is no assumption on an ideal class group. The rank
statement does not require the full discriminant to be a square.

## 1. Statement

Let $q\ge1284239$ be prime, $n=q^2$, $M$ the largest power of 2 below
$n$, and $3M/2<n<7M/4$. Write $L=\operatorname{lcm}(1,\ldots,n)$ and
$A=L(1+\sum_{i=1}^n X^i/i)$. Put $K_i=\mathbb Q(\zeta_{q^i})$ for
$i=1,2$. Take any subgroup $H$ of $(\mathbb Z/q)^\times$ containing
$-1,2$ and **not** containing 3. Write
$$
 E=K_1^H,\quad G=\operatorname{Gal}(E/\mathbb Q),\quad
 d=|G|,\quad t=\operatorname{ord}_G(3)>1.
$$
Thus $E$ is totally real and 2 splits completely. Work with
$$
 a=N_{K_1/E}A(\zeta_q),\qquad b=N_{K_2/E}A(\zeta_{q^2}),\qquad
 W=N_{E/\mathbb Q}(ab).
$$
The discriminant is $nW/L^{n-1}$. Throughout, an exponent from
$\mathbb F_2[G]$ means a product of the indicated conjugates with
binary coefficients. We use integral group-ring differences when
taking quotients.

Choose any subset $S$ of the **odd** primes dividing $d$. Put
$$
 P_S=\{p\nmid 2q:\operatorname{ord}_q(p)\ {\rm odd},
              \ \gcd(\operatorname{ord}_G(p),\prod_{\ell\in S}\ell)=1\},
 \qquad B=q/6-d(2\log q+4).
$$
The letter $p$ here always denotes a rational prime. If $S$ contains
all the odd prime factors of $d$, every $p\in P_S$ splits completely
in $E$. It need not split in $K_1$.

For each element of $E^\times$ take the parity vector of its valuations
at **all** places above $P_S$. Delete any set of whole rational primes of total
weight $d\sum\log p<B$. Compute the binary span of the
remaining vectors for the conjugates of $a$, modulo the span of **all**
conjugates of $b$. If $B>0$ the dimension is at least
$$
 r_S=d\prod_{\ell\in S}(1-1/\ell)\times
 \begin{cases}
  1 &\text{some }\ell\in S\text{ divides }t,\\
  1-1/t &\text{otherwise}.
 \end{cases}                                                       \tag{1}
$$
With $S=\varnothing$ the rank bound is $d-d/t$.

**Deleting individual places.** For a set $U$ of individual places
the sufficient condition on the original columns is
$$
  \sum_{\mathfrak p\in\bigcup_{\sigma\in \operatorname{supp}(T)}
       \sigma U}\log N\mathfrak p < B,\quad
  T=\prod_{\ell\in S}(1-\sigma_\ell),\quad
  \operatorname{ord}(\sigma_\ell)=\ell .                             \tag{2}
$$
In particular the condition is $\sum_U\log N\mathfrak p<B/2^{|S|}$
without any stability assumption. The bound $B$ holds directly for
the columns of $a^T,b^T$ at arbitrary places, or for any whole-prime
deletion on the original columns.

**Pair cost.** For each $p\nmid2q$ let $k_p$ be the number of nontrivial
$n$-th roots where the unramified lift has odd depth in $A$.
Each geometric root counts once. For any fixed $\sigma\in G$, discard
the primes where $a\,\sigma b$ has even depth at every place of $E$
above $p$. Write $P'_S$ for those left in $P_S$. If $W$ is a square,
$$
          \sum_{p\in P'_S}\lfloor k_p/2\rfloor\log p
                         \ge B/2^{1+|S|}.                            \tag{3}
$$
The rotation can be chosen to remove many aligned pairs at once.
For every binary mask $D$, even without a square hypothesis, the
primes in $P_S$ with some odd depth of $a b^D$ have log sum at
least $B/d$. This last assertion concerns the masked product.

[PR #889](https://github.com/porarrirr/yamamura-conjecture/pull/889)
computes the mixed dyadic word with a class correction.
[#894](https://github.com/porarrirr/yamamura-conjecture/pull/894)
studies content in real 2-power subfields. The CM bound of
[#1031](https://github.com/porarrirr/yamamura-conjecture/pull/1031)
can degenerate for large 2-part of $q-1$. The small-conductor
test of [#1036](https://github.com/porarrirr/yamamura-conjecture/pull/1036)
does not by itself reach $q$ at a prime root. Here the second digit
separates the two actual layers even with arbitrary, unrelated
coefficients on the upper conjugates. The prime filter and the
weight of the deleted set are part of the rank bound.

## 2. Two digits for the real norm

Put $z=\zeta_{q^i}^{M/4}$ and
$V=M A(\zeta_{q^i})/(L z^4)$. There are only six surviving denominator
indices modulo 8, namely $jM/4$ with $1\le j\le6$. Thus
$$
 V\equiv 1+2(z^{-2}+z^2/3)+4(z^{-3}+z^{-1}/3+z/5)\pmod8,
 \quad
 V\bar V\equiv1+4(z^4+z^{-4}+z^3+z^{-3})\pmod8 .
$$
For the product the two linear terms at order 2 cancel modulo 8.
The cross product of their coefficients yields $z^4+z^{-4}$ modulo
2. The removed odd scalar is squared in each inverse pair. This
calculation is consistent with the inverse-pair expansion in
[#935](https://github.com/porarrirr/yamamura-conjecture/pull/935).

For $x\equiv1\bmod4$ let $\lambda(x)=(x-1)/4\bmod2$. This digit
is additive under multiplication. In $E$ a nonzero digit precludes
a square, since all dyadic completions are $\mathbb Q_2$.
Taking a transversal of inverse pairs in each relative norm gives
$$
 a,b\equiv1\bmod4,\qquad
 \lambda(a)=(1+\tau)P,\qquad\lambda(b)=0,\qquad
 P=\sum_{u\in H}\zeta_q^u\bmod2,\quad\tau=\sigma_3\in G.             \tag{4}
$$
Indeed $M/4$ and 4 are in $H$. At the upper layer the trace
over all lifts of a unit modulo $q$ vanishes for both exponents,
since $q>3$. The conjugates of $P$ are a basis in $\mathcal O_E/2$:
the nonidentity $q$-th roots form an integral basis upstairs and the
coset sums have disjoint supports. Reduction from $E$ is injective
because an element of $E$ integral after division by 2 upstairs
remains integral downstairs.

## 3. Separation and the prime filter

For arbitrary $C,D\in\mathbb F_2[G]$ set $Z=(a^C b^D)^T$ with
$T$ as in (2). If $T(1+\tau)C\ne0$ in the binary ring, (4) gives
a nonzero digit. In particular $Z$ is nonsquare regardless of $D$.
All its real conjugates are positive, as the original norms come
in complex conjugate pairs. At $q$ all terms are units, because
$A\equiv (L/q^2)X^{q^2}\bmod q$.

At a prime of even order modulo $q$, complex conjugation lies in
the decomposition subgroup in both cyclotomic fields. It fixes $E$,
so both relative residue degrees are even. The valuations of $a,b$
therefore vanish modulo two. At a prime whose image in $G$ has
order divisible by $\ell\in S$, its decomposition group in $E$
contains $\sigma_\ell$ by cyclicity. Applying the difference then
annihilates the valuations exactly. Thus all odd places of $Z$ lie
over $P_S$.

On the regular binary module $T$ has rank
$d\prod_{\ell\in S}(1-1/\ell)$ by decomposing the cyclic group into
its Sylow factors. Each difference on a selected factor of order
$\ell^v$ has rank $\ell^v-\ell^{v-1}$ by counting cycles. If
$\ell\in S$ divides $t$, the kernel of $1+\tau$ is fixed by
$\sigma_\ell$. It intersects the image of $T$ trivially since
summing the order-$\ell$ subgroup acts as the identity on fixed
vectors and as zero on the image. Otherwise $\tau$ is trivial on
all selected factors and the rank on the rest is multiplied by
$1-1/t$. This proves the rank calculation (1).

Select group elements whose images under $T(1+\tau)$ form a basis.
Any relation among the matching conjugates of $a$ modulo upper
conjugates off $U$ would give $Z$ as above with odd valuations
only inside the union in (2). The estimate in §4 rules this out.
For columns already transformed by $T$ there is no expansion of
$U$. The same calculation applied to $C=1$ works because the
operator has positive rank and all translates of its value at 1
span its image.

## 4. Cost at the odd places

For every such $Z$ we claim
$$
       \sum_{\mathfrak p\nmid2q,\ v_{\mathfrak p}(Z)\ {\rm odd}}
                        \log N\mathfrak p\ \ge B.                    \tag{5}
$$
The relevant field $J=E(\sqrt Z)$ is totally real of degree $2d$.
We use the zero statement for $E,J$ from
[openai/math family 384](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md).
The [external check](https://math.mit.edu/~drew/erh/index.html)
records the exact all-number-field statement on Lean 4.34.1.
This paper application requires the classical analytic continuations
and explicit formula. No connection to these external results is
asserted in the pinned Lean 4.36.0 project. Dirichlet GRH alone has
not been shown here to suffice for these fields.

When $p$ is odd and $n/2<p^k<n$, only the single denominator $p^k$
survives reduction of the cleared polynomial. The value at either
root has the local squareclass of $L/p^k$, since every odd-order root
is square. Taking either relative norm gives a local unit square
because the corresponding extension degree is even. This holds at
every place over $p$, also for $Z$, so all these places split in $J$.

Here is the real-field version of the smoothing from
[#910](https://github.com/porarrirr/yamamura-conjecture/pull/910).
Put $X=n/\sqrt2$, $h=\log(2)/4$, and
$$
 w(u)=(u/X)^{-1/2}(2h-|\log(u/X)|)_+/(4h^2),\qquad
 F(s)=\left(\frac{\sinh(h(s-1/2))}{h(s-1/2)}\right)^2 .
$$
Then $w\le4$, the Mellin transform is $X^sF(s)$ and
$1\le F(1)=F(0)\le2$. In the difference of weighted prime-ideal
power sums $2\psi_E-\psi_J$, the odd terms cancel by splitting.
At the single possible power of 2 the absolute coefficient before
weighting is at most $2d\log 2$, by the split, inert and ramified
degree formulas for a quadratic extension. The total is bounded
by $8d\log2$.

Use the explicit formula for the signed quotient
$\zeta_E^2/\zeta_J=\zeta_E/L_E(\chi)$ with $\chi$ the corresponding
quadratic Hecke character. The pole at one contributes $XF(1)$.
At negative integers the trivial zeros cancel by total reality.
The order at zero is $2(d-1)-(2d-1)=-1$. Nontrivial zeros and poles
are bounded in absolute multiplicity by zeros of $\zeta_J$, since
the nonprincipal Hecke factor is entire. For the contour shift one
may take heights off the zero ordinates with logarithmic derivatives
$O_J(\log^2 T)$ on any fixed strip by the local zero count and
partial fractions. Horizontal integrals vanish by quadratic decay.
On $\Re s=-k-1/2$ the functional equation gives a logarithmic bound
in $2+k+|\Im s|$ while the kernel gives geometric decay $(2/n)^k$.

For $\rho=1/2+i\gamma$ one has
$0\le F(\rho)\le100/(100+\gamma^2)$. Indeed
$\mathrm{sinc}^2 v\le3/(3+v^2)$ by the sine product and
$1-x\le e^{-x}$ for $|v|<\pi$, and by $1/v^2$ beyond, with
$10h>\sqrt3$. Pair zeros around the centre in the logarithmic
derivative of the completed entire zeta function as in
[Grenié–Molteni, §2](https://arxiv.org/abs/1312.4463).
The $2d$ real places give
$$
 \sum_{\rho_J}F(\rho_J)\le10\,\xi'_J/\xi_J(10.5)
   \le5\log|\Delta_J|+2.1+5.2d.
$$
Indeed the Euler derivative is nonpositive,
$\Gamma'/\Gamma(5.25)\le\log(5.25)$ by Jensen, and
$10\log(5.25/\pi)<5.2$. Hence
$$
 X\le\sqrt X(5\log|\Delta_J|+2.1+5.2d)+2+8d\log2,\qquad
 5q/6<\sqrt X\le5\log|\Delta_J|+8d.
$$
The base discriminant is $q^{d-1}$ by the conductor-discriminant
formula. The dyadic relative discriminant divides $(4)$ since $Z$
is a unit there. At odd primes relative ramification has exponent
one precisely at odd valuations, with $q$ absent. Consequently
$$
 \log|\Delta_J|\le 2(d-1)\log q+d\log4+
   \sum_{\mathfrak p\nmid2q,\ v_{\mathfrak p}(Z)\ {\rm odd}}
           \log N\mathfrak p .
$$
This proves (5) as $\log4+8/5<4$.

For arbitrary $D$ all places counted in (5) for $C=1$ lie over the
rational support of $ab^D$, which pays at most $d\log p$ per prime.
For $b^D=\sigma b$ the odd support of $a\,\sigma b$ over $p$ has
total residue degree at most $k_p$, by the valuation formula for
norms. Applying $T$ can at most multiply this by $2^{|S|}$ and
cannot reintroduce a discarded prime. If $W$ is square then $k_p$
is even by the factorization into all geometric roots. This gives
(3). The quantitative step still allows every one of the surviving
contacts to be paired.

## 5. Two prescribed prime roots

Both examples have $q^2$ strictly in the third quarter. The
computations below check the input conditions only. All conclusions
about weight or rank at odd places use (5).

| $q=h_0 2^v+1$ | $h_0$ | $v$ | $d$ | $S$ | restriction on $p$ | rank bound |
| ---: | ---: | ---: | ---: | --- | --- | ---: |
| 117964801 | 225 | 19 | 3 | $\{3\}$ | $p^{75}\equiv1\bmod q$ | 2 |
| 167772161 | 5 | 25 | 5 | $\{5\}$ | $p\equiv1\bmod q$ | 4 |

In each row $H$ is the unique subgroup of index $d$. The order of
2 in the full 2-primary quotient is respectively $2^{16},2^{24}$.
The orders for 3 are $2^{16},2^{25}$. Thus in the first row **every**
2-power quotient killing 2 kills 3 as well. Both CM estimates
$q/(6\cdot2^v)-2\log q-4$ are negative. In the odd quotients of
the table 2 is trivial and 3 has order $d$. The filter requires
odd order dividing $h_0/d$, giving the displayed restrictions.

For the first row $B>19660674$. For the second $B>27961816$ using
$\log q<19$. In particular the rank-four separation on completely
split primes of $K_1$ survives dropping any such rational primes
of log sum at most 5592363. These are genuine conclusions about the
lower and upper norms without assuming a square. Neither root is in
the residual set: separate second-band detectors are 419 and 29.

### Checks and remaining task

The script checks primality by a modular certificate. For witnesses
7 and 3 respectively, $w^{(q-1)/2}=-1\bmod q$, so every prime factor
of $q$ is $1\bmod 2^v$ and exceeds $\sqrt q$ since $h_0<2^v$.
It checks (4) independently from the actual coefficients modulo 8
for both conductors at
$(q,d)=(41,2),(113,4),(157,3),(331,11),(457,6),(641,5),(641,10)$.
The pair product is formed before summing over the subgroup,
then compared modulo the full cyclotomic polynomial. Binary
elimination checks the rank formula in every cyclic group of
order 2 through 128, for every nonidentity image of 3 and every
subset of the odd prime divisors, 22,411 tests in total.

Run from the repository root with CPython 3.12.16, standard library.

~~~sh
python3 Yamamura/Research/check_real_prime_layers.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py --check
python3 scripts/verify.py --report .lake/real-imports.json
~~~

It remains to exclude the actual pairing cost in (3) for each
applicable residual prime. There is no separation here when 3
belongs to the subgroup generated by $-1,2$, and a large least
usable $d$ can make $B$ nonpositive. No proof of the conjecture
or of emptiness of the residual set is claimed.
