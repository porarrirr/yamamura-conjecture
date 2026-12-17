# Third-band half-periods with a power-sized dyadic modulus

Paper proof candidate for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The graph node is `power-two-progressions`. This note removes the
Dirichlet GRH input in the power range of
[#947, §2](https://github.com/porarrirr/yamamura-conjecture/blob/037aaf43e34883c78a3c96ab96c66ab2c9dd1bb4/research/strategies/neutral-third-band.md#2-pointwise-supply-from-the-factors-of-m2-1).
The local implication is the one in that PR. No claim of a
formalized analytic estimate is made here.

## 1. Result at one root

Fix $0<\epsilon\le1$. For sufficiently large $X$ take
$$
 X\le m\le1.01X,\qquad n=m^2,\qquad
 (\log X)^\epsilon\le P\le\log X,\qquad L=\log P .
$$
Write $H=2^{v_2(n-1)}$ for an odd root $m$ and put
$$
 E(m)=\sum_{\substack{P^\theta<q\le P^{1-\theta}\\
         q\ {\rm prime},\ q\nmid n-1}}\frac1q .
$$

**Claim.** There are $\theta\in(0,1/10)$, $\rho>0$ and $\kappa>0$
depending only on $\epsilon$ with the following property.
If $3\nmid m$, $H\le P^\rho$ and $E(m)<\kappa$, at least
$$
                     \gg_\epsilon \frac{P}{H L^4}
$$
distinct primes $P<p\le2P$ satisfy
$$
 3p^e<n<4p^e\quad(e\ge1),\qquad
 \left(\frac{-39}{p}\right)=\left(\frac{12}{p}\right)
    =\left(\frac{55}{p}\right)=-1,\qquad
 \frac{n-1}{(p^2-1)/2}\in 2\mathbb Z+1 .                     \tag{1}
$$
For each such $p$, the discriminant is nonsquare and the group
is symmetric in **all** degrees $(mp^a)^2$, $a\ge0$. In this
test $3(2^n+1)\equiv9\bmod p$. It is the third band that gives
a witness. Thus the sufficient condition for nonsquareness still
works on a root on which no second-band prime detects anything,
if such a root satisfies the hypotheses.

This improves the earlier unconditional $H\le L^{A_0}$ for each
fixed $A_0$ to $H\le P^\rho$. The exponent is small and we give
no effective starting point. The condition on missing primes
remains. For $3\mid m$, separately,
[#949, §1 with modulus 3](https://github.com/porarrirr/yamamura-conjecture/blob/0544cd34946881ca5541a6b4e6533b398b9661ed/research/strategies/one-residue-kummer.md#1-statements)
gives a second-band witness under the small missing-mass condition
without bounding $H$, since $m^2\not\equiv1\bmod3$. One can
decrease $\theta$ and $\kappa$ to use the same condition.
Sections 2–3 below for $3\nmid m$ do not use the Kummer argument.

We prove a progression estimate with its saving measured relative
to $1/H$. Ordinary Bombieri–Vinogradov with an absolute error
$P/L^A$ loses that normalization for polynomial $H$. The key is
to sum **once per primitive conductor**, separating its part away
from a fixed set of primes. The large part gives a weight saving
and the small part permits the smooth-modulus zero-free region.

## 2. A normalized estimate on multiples of a fixed-support modulus

Let $S$ be a fixed finite set of primes containing 2 and let
$F$ be a fixed smooth function compactly supported in $(1,2)$.
Write $\widehat F(s)=\int_0^\infty F(t)t^{s-1}\,dt$.
For every fixed $A\ge1$ there is $\delta>0$ such that
for every $M\le P^\delta$ supported on $S$,
$$
 \sum_{d\le P^\delta}\ \max_{(a,Md)=1}
 \left|\sum_{p\equiv a\bmod Md} F(p/P)\log p
       -\frac{P\widehat F(1)}{\varphi(Md)}\right|
       \ll_{A,F,S} \frac{P}{M L^A}.                            \tag{2}
$$
Here $M$ need not be squarefree. Coprimality of $M,d$ is unnecessary.
Throughout the proof $\delta$ is fixed after $A$.

### 2.1. Inputs and reduction to a weighted zero sum

We use the following versions of standard results.

* [Klurman, Mangerel and Teräväinen, Lemmas 8.1 and 12.3](https://archive.mpim-bonn.mpg.de/id/eprint/4591/1/mpim-preprint_2021-33.pdf)
  give the log-free density bound and the smooth-modulus zero-free
  region (using Chang). We only need
  $\sum_{g\le Q}\sum_{\chi\bmod g}^{*}N(\sigma,T,\chi)
  \ll (Q^2T)^{3(1-\sigma)}$ for $1/2\le\sigma\le1$,
  where the star restricts to primitive characters, and $N$ counts
  zeros with multiplicity, real part at least $\sigma$ and height
  at most $T$. The zero-free statement and its exceptional character
  are treated in §2.2.
* [Petrow's notes, Theorems 7.5 and 8.9, Corollary 10.5, and (11.5)](https://www.homepages.ucl.ac.uk/~ucahpet/IANTnotes2018.pdf)
  give zero counting, the smooth explicit formula and the Siegel
  lower bound for the distance of a possible real exceptional zero
  from 1. We use the ordinary smooth prime number theorem for the
  principal character.

Set $Q=T=P^{2\delta}$ with $18\delta<1/4$. For large $P$ the
support of the prime sum is above every modulus $Md$. Thus all
inducing characters have the same values on these primes.
Replacing prime sums by von Mangoldt sums for primitive characters
costs $O_F(\sqrt P L^2)$ per character before the orthogonality
average. For a primitive nonprincipal character of conductor $g\le Q$,
the explicit formula, after truncation, is
$$
 \sum_a \Lambda(a)\chi(a)F(a/P)
    =-\sum_{\substack{\varrho=\sigma+i\gamma\\
                       |\gamma|\le T,\ \sigma\ge1/2}}
         P^\varrho\widehat F(\varrho)
       +O_{F,\delta}(\sqrt P L^2).
$$
Here the sum is over nontrivial zeros. The omitted lower real
parts cost $O_F(\sqrt P L^2)$ by rapid decay and zero counting.
The tail at height $T$ costs $O_{F,J}(P T^{1-J}\log(QT))$ for
arbitrarily large fixed $J$, so choose $J$ after $\delta$.
The archimedean terms satisfy the displayed error by (11.5).
Summed over $d$, the error $O(P^{1/2+\delta} L^2)$ is acceptable.
The principal error is acceptable by the prime number theorem and
$\sum_{d\le P^\delta}1/\varphi(Md)\ll_S L/M$.

For each primitive conductor $g$ write $f$ for its largest
divisor supported outside $S$. If $g\mid Md$ then $f\mid d$.
Each primitive character induces at most one character per modulus.
Its total weight after the maximum over residues is at most
$$
 \sum_{\substack{d\le P^\delta\\g\mid Md}}
          \frac{1}{\varphi(Md)}
       \ll_S \frac{L}{M\varphi(f)} .                            \tag{3}
$$
Indeed $\varphi(ab)\ge\varphi(a)\varphi(b)$,
$\varphi(M)\gg_S M$, and
$\sum_{j\le Z}1/\varphi(j)\ll\log(2Z)$ by expanding
$j/\varphi(j)=\sum_{b\mid j}\mu^2(b)/\varphi(b)$.

With $v=1-\sigma$, the number of zeros in the whole family with
$v\le t\le1/2$ is $O(P^{18\delta t})$. Consequently for $0\le b\le1/2$
$$
     \sum_{b\le v\le1/2} P^{-v}
        \ll P^{-(1-18\delta)b}.                                \tag{4}
$$
For example, group $v$ in successive intervals of length $1/L$
from $b$ and sum a geometric series. The transform is bounded.
Taking $D=4(A+5)$, the terms with $f>L^D$ save
$\ll L^{-D/2}$ through $1/\varphi(f)\ll f^{-1/2}$ in (3).
Use (4) at $b=0$. No zero-free region is required for these terms.

### 2.2. The small outside part

When $f\le L^D$, **enlarge** the conductor $g$ to a modulus
$q$ by multiplying by the least power of two giving
$T\le q<2T$. This also works when $g$ is small, and permits
the same height $T$ for the whole family. Its largest prime factor
is at most $\max(\max S,L^D)$. For the absolute constant $C$ of
Lemma 12.3 take $\lambda=2C/\log\log(10q)$. For sufficiently
large $P$ this is below $0.001$ and
$P^+(q)\le q^\lambda$. That lemma gives a zero-free region up to
height $q$ for the product of all Dirichlet $L$-functions modulo
$q$ of width
$$
 \frac{c}{\lambda\log q}\ \ge\ c_1\frac{\log L}{\delta L}
$$
for some absolute $c_1>0$, apart from a possible simple real zero
of a real character. Inducing from $g$ to $q$ cannot remove any
zero in this region. In fact the extra Euler factors have zeros
only on the line of real part zero.

An exceptional primitive character relevant here is quadratic.
Its conductor divides $8 f\prod_{r\in S,\ r>2}r$, because a
primitive quadratic conductor has squarefree odd part and
2-part at most 8. Thus its conductor is $O_S(L^D)$ even when
$M$ grows like a power of $P$. Siegel's bound with exponent
$1/(2D)$ gives $1-\sigma\gg_{S,D}L^{-1/2}$ for this zero,
which suffices. This is the source of ineffectivity.

Shrink $\delta$ until $c_1/\delta>4(A+5)$. Then (4) with
$b=4(A+5)\log L/L$ applies to all small-$f$ terms. Their
combined contribution after (3) is $O(P/(M L^A))$, as for the
large-$f$ part. This proves (2), including all real characters.

## 3. Passing to the moving band and removing missing factors

Take $0\le F\le1$ as in (2) with positive integral. Put
$K=\log(X^2/(7/2))$, take the periodization $w$ of $\psi(Lt)$
for a fixed nonnegative nonzero smooth bump bounded by 1 and
supported in $(-1/100,1/100)$, and write
$$
       W(y)=F(y/P)w(K/\log y),\qquad \beta=\int_0^1w(t)dt\asymp1/L.
$$
Positive weight gives $|K-e\log p|<0.02$ for some $e\ge1$,
so (1)'s strict band holds throughout the root interval.

Fix $A=50$ in (2). For some $\nu>0$, all $M\le P^\nu$
supported on $S=\{2,3,5,11,13\}$ satisfy
$$
 \sum_{d\le P^\nu}\max_{(a,Md)=1}
 \left|\sum_{p\equiv a\bmod Md} W(p)\log p-
         \frac{\beta P\widehat F(1)}{\varphi(Md)}\right|
       \ll_\epsilon \frac{P}{M L^{50}}.                         \tag{5}
$$
Indeed the zero Fourier mode is precisely (2) multiplied by
$\beta$. For the nonzero modes use
[#949, §3](https://github.com/porarrirr/yamamura-conjecture/blob/0544cd34946881ca5541a6b4e6533b398b9661ed/research/strategies/one-residue-kummer.md#3-chebotarev-in-moving-bands)
over the rational field. The change of $5/2$ to $7/2$ only changes
$K$ by a constant. The smooth factor costs bounded variation
under partial summation. More explicitly the phase
$jK/\log y+\alpha y$ has nonlinear parameter
$|j|K/L^2\in[P^{0.9},P^{1/\epsilon+2}]$ for $1\le|j|\le P$.
Vaughan's identity with cutoffs $P^{1/8}$ gives a long type I
variable of length $\gg P^{3/4}$, and type II lengths
$U\ge V\gg P^{1/8}$ with $UV\asymp P$. After Cauchy the
off-diagonal parameter for $v\ne v'$ is comparable to
$|j|K|v-v'|/(L^3 V)\gg P^{0.3}$. A sufficiently high fixed
derivative eliminates the linear twist and gives a power saving
in both ranges as in that reference. Thus each class costs
$O(P^{1-c_2})$ for some $c_2=c_2(\epsilon)>0$ by additive
orthogonality and the bounded absolute Fourier sum. The tail
beyond $P$ decays faster than any power. Take $\nu<\delta$
and $2\nu<c_2$. The same integer progression estimate there,
with the same extra smooth factor, gives for $b\le P^{1-\eta}$
and any residue class
$$
 \sum_{y\equiv a\bmod b} W(y)=
    \frac{\beta P\widehat F(1)}b+O_{\eta,\epsilon}(P^{1-c_\eta}/b)
                                                                    \tag{6}
$$
with $c_\eta>0$. Here $y$ ranges over integers.

We include the sieve details to indicate exactly how much
uniformity in (5) is required. Set $M=2H\cdot9\cdot5\cdot11\cdot13$
and prescribe
$$
 p\equiv H-1\bmod 2H,\qquad p\equiv4\bmod9,\qquad
 p\equiv2\bmod 5,11,13 .
$$
Since $H\ge8$, reciprocity gives the three signs of (1). The
integers $U=(p-1)/6$ and $V=(p+1)/H$ are coprime and both prime
to $M$. Follow the two-neighbour sieve of #947 §2.2, using the
elementary upper and lower product truncations given there.
For a cutoff $z$ they have level $z^{C_0}$ for an absolute $C_0$
and coefficients $O(1+\log\log z)$ per squarefree modulus before
counting classes. The products give absolute-factor upper and lower
estimates when the local forbidden densities are at most $3/r$ or
$2/(r-1)$ at primes $r\ge7$.

Choose a small fixed $\xi$ with $C_0\xi<1/4$, then $\theta<\xi$
with $C_0\theta<\nu/2$, and finally
$0<\rho<\min(\nu/2,\theta/4)$. Sieve $UV$ free of primes
$r\le z=P^\theta$ outside $S$. Two reduced classes are removed
per prime. By Mertens the density product is
$\asymp(\theta L)^{-2}$. For moduli $d$ with $2^{\omega(d)}\le L^{16}$
use (5), where $\omega$ counts distinct prime factors. Otherwise
use $O(P L^2/(Md))$ per class, since $Md<P$ and the reciprocal
totient costs at most a log factor. The sum of these latter
errors is bounded before truncation coefficients by
$$
       O\left(\frac{P L^2}{M L^{16}}
                   \sum_{d\le P}\frac{4^{\omega(d)}}{d}\right)
                   \ll\frac{P}{M L^{10}} .
$$
Thus after division by $\log p\asymp L$ the surviving weight
is at least $c_3\beta P/(H\theta^2 L^3)$ with $c_3>0$
independent of sufficiently small fixed $\theta$.

Square factors cost $O(P/z+\sqrt P)$ by summing over $r^2\mid p\pm1$
for $r>z$. If $U$ or $V$ has a factor above $P^{1-\theta}$ it is
itself prime, since both are less than $P$ and are rough. For this
event use (6) on integers in our class, with three forbidden
classes $0,1,-1$ up to $z$ and just two ($0$ and the appropriate
neighbour) from $z$ to $P^\xi$, always outside $S$. The upper
product costs
$$
        \ll \frac{\beta P}{H(\theta L)^3}
                  \left(\frac{\theta}{\xi}\right)^2 .
$$
The level times $M$ is below $P^{1/2}$. Errors in (6) are
negligible by $\sum_{d\le P}3^{\omega(d)}/d\ll L^3$.
Taking $\theta$ sufficiently small retains a fixed fraction
of the lower bound.

For each missing prime $q$ in $E(m)$, impose either of
$p\equiv\pm1\bmod q$ and use (6) at level $P^{C_0\lambda}$
with $C_0\lambda<\theta/4$. Three forbidden classes apply
up to $P^\lambda$, and $MqP^{C_0\lambda}\le P^{1-\theta/2}$
for large $P$. The cost is $O_\theta(\beta P/(HqL^3))$.
Choose $\kappa$ small. Since $W\le1$, the claimed count remains.
For each remaining prime, $UV$ is squarefree, divides $n-1$ and
is prime to 6. As $3\nmid m$,
$(p^2-1)/2=3HUV$ divides $n-1$ with odd quotient. This proves (1).
The last step uses the local calculation in
[NeutralThirdBand.lean](https://github.com/porarrirr/yamamura-conjecture/blob/037aaf43e34883c78a3c96ab96c66ab2c9dd1bb4/Yamamura/Research/NeutralThirdBand.lean).
For the two roots $A,B$ of $Z^2+3Z+12$ Frobenius interchanges
them, so both half-period powers equal $12^{(p-1)/2}=-1$.
Thus $11(6^n+2^n-A^n-B^n)=55$ modulo $p$, a nonsquare.
Multiplying $n$ by $p^{2a}$ preserves the test and shifts $e$ by $2a$.

## 4. Actual local squares at a growing set of primes

This shows the new power range is populated even if one first
checks **all** the small local square conditions. Compare the
fixed progressions of [#635](https://github.com/porarrirr/yamamura-conjecture/blob/fcb837b2f8fb7a02edc4020eab8dfa2a55b7616d/research/strategies/least-odd-survivor-witness.md).
There is an absolute $c>0$ such that in every sufficiently large
block $X=\sqrt{(8/5)2^j}$, $X\le m\le1.01X$, there are
$X^{1-o(1)}$ prime roots and $X^{1-o(1)}$ odd composite roots
with the following properties.

* $m^2$ is strictly in the third dyadic quarter and
  $H$ exceeds every fixed power of $\log\log X$ eventually.
* The actual discriminant is a square over $\mathbb Q_q$ for
  every prime $q\le(\log X)^c$.
* It is a nonsquare over $\mathbb Q_p$ for at least
  $\gg P/(H L^4)$ primes $P<p\le2P$ with $P=(\log X)^{1/3}$.
  In particular the least local nonsquare prime lies between
  $(\log X)^c$ and $2(\log X)^{1/3}$.

Use §1 with $\epsilon=1/3$ and $P$ as above. Choose the power
of two $P^{\rho/2}<H\le2P^{\rho/2}$ and put
$Y=P^{\rho/5}=(\log X)^c$, $c=\rho/15$. Set
$$
 B_q=\operatorname{lcm}(q,q-1,q^2-1,\ldots,q^{q-1}-1)
       \quad(q\text{ odd prime}).
$$
The 2-part of every $B_q$ for $q\le Y$ divides $H$ for large
$P$. For odd $i$ the 2-part of $q^i-1$ is that of $q-1$.
For even $i$ it is at most $(q+1)i$ by lifting the exponent
and using that one of $q-1,q+1$ has 2-part exactly 2.
In particular it is $O(Y^2)=o(H)$.

Let $B$ be the lcm of $H$, all these $B_q$, and all primes
in the range defining $E(m)$. Prescribe
$$
                          m\equiv1+B/2\pmod B.
$$
This is a reduced class, $v_2(m^2-1)=v_2(H)$, $3\nmid m$ and
$E(m)=0$. Indeed $m^2-1$ is an odd multiple of $B$ since $8\mid B$.
Also $\log B\ll P+Y^3\log Y=o(\sqrt{\log X})$. Section 1
gives (1) and the negative third-band units, which are genuine
local nonsquares by the resultant congruence. The entire interval
squares into the strict third quarter.

Here are the local checks at **every** smaller prime $q\le Y$.
Let $G_n=1+x+\cdots+x^{n-1}$, $A_n=\operatorname{lcm}(1,\ldots,n)F_n$.
The rational squareclass of $\operatorname{Res}(G_n,A_n)$ is that
of the discriminant by the
[full product identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean).
For odd $q$ take $q^e\le n<q^{e+1}$ and $J=\lfloor n/q^e\rfloor$.
Modulo $q$, $A_n=c_q H_J^{q^e}$ for $c_q\ne0$ and
$H_J=\sum_{i=1}^J x^i/i$. Every nonzero root $z$ of $H_J$
has degree $i\le J\le q-1$ and $q^i-1\mid n-1$.
Thus $G_n(z)=1$ if $z\ne1$. At 1, $G_n(1)=n\equiv1\bmod q$.
At 0 it is also 1. Multiplicities cause no change. The leading
coefficient of $H_J$ and $c_q$ enter the resultant to even
powers and $G_n$ is monic, so the residue is a nonzero square.
This gives a local square by Hensel's lemma. At 2,
[the checked dyadic formula](../../Yamamura/Research/DyadicDiscriminantMod8.lean)
`res_G_Q_mod_eight` gives residue 1 modulo 8 in this quarter.
Swapping the polynomials has even sign exponent $n(n-1)$.
This proves the claimed local square at 2 as well.

For the counts, apply the smoothed formula (11.7) in Petrow's
notes with a fixed nonnegative nonzero function supported in
$(1,1.01)$. The absolute error $O(X\exp(-c'\sqrt{\log X}))$
is negligible even relative to $X/B^2$. For clarity, a nearly
exceptional zero cannot invalidate the lower bound in this range.
By Landau–Page (see [Maynard, p. 9](https://arxiv.org/pdf/1405.2593#page=9))
at most one primitive real character of conductor dividing $B$
can have a zero above $1-c''/\sqrt{\log X}$ for sufficiently
small absolute $c''$. The other exceptional terms together
are negligible by $B=\exp(o(\sqrt{\log X}))$. In the subtractive
case for that one zero $\beta_0$, the ratio of its Mellin
factor to the principal one is at most 1 by the support of
the test. The surviving fraction of the main term is at least
$1-X^{\beta_0-1}\gg\min(1,(1-\beta_0)\log X)\gg B^{-1}$
by Siegel's bound. Prime powers are negligible. This gives
$X^{1-o(1)}$ distinct primes after dividing by $O(\log X)$.
For composites take a fixed representative $a=1+B/2>1$ for this
block and multiply by integers congruent to 1 modulo $B$ in
$[X/a,1.01X/a]$. Their number is $\gg X/B^2$.

## 5. Reproduction and what is open

[The standalone control](../../Yamamura/Research/check_power_two_progressions.py)
uses Python 3.12.16 and SymPy 1.14.0. For each $k$ it chooses
the first prime in the CRT class of §3, below $2^{64}$. Set
$D=(p^2-1)/2$ and $B'=\operatorname{lcm}(D,B_q:q\le Y,\ q\text{ odd prime})$.
The script places two roots congruent to $1+B'/2$ and $1$ modulo
$B'$ in a common third band and strict third quarter. It checks
the period divisibilities for every prime through $Y$, and computes
the trace at each full exponent by powering in the quadratic
quotient. The two residues are 55 and 121, with opposite signs.
The dyadic check uses the quarter and the local implication in §4.

| $k$ | $Y$ | $p$ | $e$ | Degree bits |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 13 | 20196607 | 29 | 706 |
| 12 | 23 | 74559487 | 125 | 3271 |
| 20 | 31 | 22610444287 | 237 | 8154 |
| 28 | 43 | 8598792962047 | 544 | 23376 |
| 36 | 53 | 11542329471008767 | 726 | 38740 |
| 40 | 61 | 283501376640647167 | 1097 | 63602 |

```sh
python3 Yamamura/Research/check_power_two_progressions.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/imports.json
```

These are finite checks of the CRT, local periods and trace, with
no numerical claim about $\rho$ or the asymptotic threshold. The
even shift is a control for this particular prime. Neither root
is claimed to pass every second-band test. No Lean statement,
axiom, verification code or selected route is changed in this PR.

For a genuine remaining root, one still needs to handle large
missing mass at all usable scales or a 2-part beyond the proved
range. No estimate here forces either quantity to be small for
an arbitrary root. The result is a pointwise sufficient condition
and a construction, not a solution for all odd squares.
