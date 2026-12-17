# The first missing prime power in the second band

[Prime roots #870](https://github.com/porarrirr/yamamura-conjecture/issues/870) ·
[Composite roots #871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The finite argument uses [GrowingResidues.lean](../../Yamamura/Research/GrowingResidues.lean).
No analytic axiom occurs in the code.

## Finite statement

Put $L_Y=\operatorname{lcm}(1,\dots,Y)$. Fix positive $U$ and a closed
degree interval $[A,H]$. For $b=r^{a+1}\le Y$ with $r$ prime and
$b\nmid8$, test each $1\le j<r$. A test succeeds if there are a prime
$p\ge5$, $e\ge1$, $d\mid U$ and $x\in\mathbb F_p$ with
$$
  2p^e\le A\le H<3p^e,\qquad x^b=1,\quad x^d=2^d,\qquad
  \left(\frac{3(1+2x^{r^a j})}p\right)=-1.                  \tag{1}
$$
This is the finite input `Supply`. All four choices can change with the digit.
If $d$ is invertible modulo $b$ and $(2^d)^b=1$, use $x=(2^d)^{d^{-1}\bmod b}$.
There is no restriction $d\equiv1\bmod b$.

For any odd $m$ with $n=m^2\in[A,H]$ and $U\mid n-1$ the value is exact,
$$
  2^n=2x^{(n-1)\bmod b}\pmod p.
$$
If $L_Y\nmid n-1$, some prime power at most $Y$ fails to divide $n-1$.
Take the first missing power of its prime. The corresponding nonzero
digit gives (1), so $p$ detects $m$. The discriminant is nonsquare and
the group symmetric at every degree $(mp^i)^2$, $i\ge0$, by the
[checked band implication](../../Yamamura/Research/OddSquareCriterion.lean).
In particular a residual root in this class must have $L_Y\mid n-1$.
Conversely when $L_Y\mid n-1$ every row with $b\le Y$ and $d\mid U$
gives 9. Other primes can still detect the root.

The interval and $U$ can be fixed before choosing the root. The
[fixed modulus construction of #949](https://github.com/porarrirr/yamamura-conjecture/blob/0544cd34946881ca5541a6b4e6533b398b9661ed/research/strategies/one-residue-kummer.md)
realizes whole sign tables at one prime. Here a first digit only requires
one sign at a time. This also avoids keeping the base prime fixed as in
[#946](https://github.com/porarrirr/yamamura-conjecture/pull/946).

## Two unconditional finite checks

Run from the repository root with CPython 3.12.16, standard library only.

```sh
python3 Yamamura/Research/check_growing_residues.py
lake build Yamamura.Research.GrowingResidues
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/growing.json
```

1. $A=3\cdot2^{254}$, $H=\lfloor1.01A\rfloor$, $U=1417694555596$,
   $Y=9$. Six primes $103,1543,2141,4391,4397,6733$ cover all 14
   digits. Even restricting to $m\equiv1\bmod U$ gives
   $1\,010\,423\,745\,942\,366\,523\,664\,660$ roots with $2520\nmid m^2-1$.
   The script counts progressions modulo $\operatorname{lcm}(U,2520)$
   between exact square root endpoints. The Lean instance is
   `nine_tower`. The count is separate.
2. $Y=64$, $U=2\prod_{64<q\le3000}q$ over primes, $A=3\cdot2^{8503}$,
   $H=\lfloor1.01A\rfloor$. Check every $p=1+2bv$ with $v\le6000000$
   a product of two distinct primes from that product, $b$ odd from
   3 to 63 or $16,32,64$, in the common second band. Use $d=2v$
   for odd $b$ and $d=v$ otherwise. Exact integer roots give all band
   endpoints and trial division verifies primality. There are 80,199
   candidate pairs and 6,858 prime rows. None of the latter has a zero
   entry. Every one of the 499 digits has at least 34 witnesses.
   For each of the 34 moduli $B$, extend each row for $b\mid B$ by
   periodicity to labels $1,\ldots,B-1$. All 34 matrices have binary
   rank $B-1$, with 1,101 pivots in total. These are ranks of
   **label tables**, which include labels not attained by a square.
   For each odd $B$ the script constructs one root for each attained
   nonzero label by CRT with $m\equiv1\bmod U$, and checks one
   negative row by direct modular powering with exponent $m^2$.
   This gives 411 checks, counting a label separately at each modulus.
   The large tables and these counts are outside Lean.

These are detected roots outside the residual set. The missing general
input is a supply of tests at a prescribed root, or another argument
when its available common divisors do not support such tests.

## Growing moduli, conditional on Dedekind GRH

This section and the rest of the note are a **paper proof candidate**.
Use GRH for the Dedekind zeta functions of the fields below. In particular
there are nonabelian extensions of the rationals here. Dirichlet GRH
alone does not supply the input. We use the moving band and the two
cutoffs of [#965, §§4–6](https://github.com/porarrirr/yamamura-conjecture/blob/e7f1e1d627efb0a89d13e3149bcea52631d15f3e/research/strategies/large-integer-shifts.md).
Here the exponent used by that argument would be 1, whose test value is
the square 9.

Let $X$ be sufficiently large and measure **degree**. There are absolute
constants $0<\delta<\theta<\lambda<1/10$ and $\kappa>0$ with the following
properties. Write
$$
 P=(\log X)^{1/(1-\lambda)},\quad L=\log P,\quad z=P^\theta,\quad
 Y=\lfloor P^\delta\rfloor,\quad
 \mathcal Q=\{q\text{ prime}:z<q\le P^{1-2\lambda}\}.
$$
Take any $E\subseteq\mathcal Q$ with $\sum_{q\in E}1/q<\kappa$ and let
$U=2\prod_{q\in\mathcal Q\setminus E}q$.

1. The input (1) holds on the integer interval $[X,1.1X]$ at **all**
   its indicated digits. At modulus $b$ each has $\gg P/(bL^3)$
   distinct witness primes in $(P,2P]$. In particular, for an individual
   residual $m$ with $m^2$ in this interval,
   $$
   \sum_{\substack{q\in\mathcal Q\\q\nmid m^2-1}}\frac1q<\kappa
        \quad\Longrightarrow\quad L_Y\mid m^2-1.                   \tag{2}
   $$
   Take precisely the missing primes for $E$. The constants are uniform
   in the prime and the exponent of the first missing prime power.
2. Fix any odd $B$ with $1<B\le Y$, $\varphi(B)/B\ge1/2$, or
   $B=2^a\le Y$, $a\ge4$. On the same interval there are rows as in (1)
   with moduli $b\mid B$, $b>1$, whose binary sign matrix on
   **all** labels $1,\ldots,B-1$ has rank $B-1$. Its entry in column
   $j$ is the sign bit of $3(1+2x^j)$. All entries are units.
   Every nonempty subset of these columns has a negative product on
   $\gg P/(BL^3)$ distinct primes. This assertion allows the primes to
   depend on the subset and uses only fields of polynomial degree.

For the consequence of 2 take any finite list of odd integers
$n\in[X,1.1X]$ with $U\mid n-1$. Write $W_n$ for the full product of
the nontrivial conductor resultants of the cleared truncated logarithm.
In any square relation among the $W_n$, **each nonidentity class of
$n\bmod B$ occurs evenly**. Indeed the
[second-band formula of #945](https://github.com/porarrirr/yamamura-conjecture/blob/e8db6763b0f1adc659a99559a061c175aec15cbc/Yamamura/Research/SignedBandProduct.lean)
gives $3(2^n+1)=W_n w^2\bmod p$ for some $w$, by taking the auxiliary
square factor to be 1. This is a unit at the selected primes. The
label is $j=n-1\bmod B$, with positive sign for label zero. Test the
subset of labels of odd multiplicity. At odd squares the same assertion
holds for the discriminants by the
[exact identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean).
The product used here includes all conductors even when $p\mid n$.

The restriction on $\varphi(B)/B$ in 2 is harmless for (2), since each
odd prime power has ratio at least $2/3$. It ensures a bounded loss
when restricting to primitive phases in the proof below.

### 1. Matching a single phase by a radical extension

For odd $b>1$ use $K=\mathbb Q(\zeta_b)$, $h=2b$, $d=2v$.
For $b=2^a$, $a\ge4$, use $K=\mathbb Q(\zeta_{2b})$, $h=2b$, $d=v$.
All roots of unity are chosen compatibly. We want
$$
                 p=1+hv,\qquad (v,2b)=1 .
$$
Then $(2^d)^b=1$ in both cases, by the supplementary law for 2
in the even case. Let $x=(2^d)^{d^{-1}\bmod b}$.
For a unit $y\bmod b$ set
$$
 c_y=\begin{cases}
  2\zeta_b^{-y} & b\text{ odd},\\
  \sqrt2\,\zeta_{2b}^{-y} & b\text{ even},
 \end{cases}\qquad M_y=K(c_y^{1/b}).
$$
At a degree-one prime of $K$ above $p$, splitting in $M_y$ means
$c_y^{(p-1)/b}=1$ in the residue field. This is precisely
$x=\zeta_b^y$ there. In fact the two conditions before taking the
$d$-th root are $2^{2v}=\zeta_b^{2vy}$ and $2^v=\zeta_b^{vy}$,
respectively. We only use unramified primes. For odd $b$ and
$b=r^{a+1}$ the digit $r^aj$ needs just the phase modulo $r$.
Using the whole of $b$ also works and lets us handle arbitrary products.

For squarefree $t$ put $K_t=\mathbb Q(\zeta_{ht})$, so $t\mid v$
corresponds to splitting in $K_t$. Over **every** such $K_t$ the radical
extension still has degree $b$. In the odd case the valuation of $c_y$
at 2 is 1 or 2, coprime to $b$. In the even case $c_y$ is nonsquare
even in the union of cyclotomic fields. Otherwise a root of unity
times a square root of $c_y$ gives a fourth root of 2 in an abelian
extension of $\mathbb Q$, impossible since the real fourth root
generates a nonnormal field. The degree follows by Kummer theory,
or by noting that the conjugates of a radical differ by a subgroup
of the $b$-th roots of unity. Any proper subgroup for even $b$ here
would make $c_y$ a square.

For an intended product of signs let $S\subseteq\{1,\ldots,B-1\}$
be nonempty, $b\mid B$, and use just one additional square root,
$$
      u_y=\prod_{j\in S}3(1+2\zeta_b^{yj})\in K.
$$
The towers to be counted end with $F_{t,y}=K_t(c_y^{1/b})$ and
$F_{t,y}(\sqrt{u_y})$. They need not be normal over $\mathbb Q$.
For a prime $p$ write $a_F(p)$ for the number of degree-one primes
of $F$ above it. Each splitting prime of $K_t$ contributes
$[K_t:K]$ primes over a specified prime of $K$. The next step
contributes either $b$ or zero by the radical test. At the last step
write $F^+_{t,y}=F_{t,y}(\sqrt{u_y})$. The multiplicity is
$[F^+_{t,y}:F_{t,y}]$ for a positive sign and zero for a negative one.
The degree may be one. Thus before imposing $(v,2b)=1$, use the weight
$$
 \frac{1}{b[K_t:\mathbb Q]}
 \sum_{y\in(\mathbb Z/b)^\times}
 \left(a_{F_{t,y}}(p)-\frac{a_{F^+_{t,y}}(p)}{[F^+_{t,y}:F_{t,y}]}\right).
                                                                  \tag{3}
$$
This counts the negative product with $t\mid v$, averaged over
the primes of $K$. On $(v,2b)=1$ there is exactly one matching unit
$y$ at each such prime if $x$ has order $b$, and none otherwise.
The sign is independent of that prime because the image of
$\zeta_b^y$ is the actual $x$. Without coprimality the weight may
exceed 1. It is nonnegative and is **the same weight for $t=1$
times the indicator of $t\mid v$**. This is sufficient for the sieve.

Omit primes dividing $2b\cdot3(2^b-(-1)^b)$ throughout, so every
label is a unit. Indeed a vanishing $1+2\zeta_b^j$ forces
$(-2)^b=1$. The logarithm of the product of the excluded primes is
$O(b+\log(2b))$. The sieve moduli will be less than $P$, so primes
of the moving band do not divide them.

### 2. Which subset to test at which divisor

Call a product *non-invariant* here if for some automorphism $\tau$ of
$K$ the ratio $\tau(u_1)/u_1$ is nonsquare in $K$. This then holds for
all unit $y$. In this case $u_y$ stays nonsquare in $F_{t,y}$.
Indeed a square root in a cyclotomic extension forces every such ratio
to be a square in $K$. To see this, the quadratic extension of $K$
would be abelian over $\mathbb Q$ and $\tau(\sqrt u)/\sqrt u$ is fixed
by its group over $K$. For odd $b$ the further extension has odd degree.
For even $b$ the unique quadratic step of the cyclic radical extension
is $K_t(\sqrt{c_y})$. If that step provided the square root then
$u_y/c_y$ would be square in $K_t$. But every $\tau(c_y)/c_y$ is a
square in $K$, since $-1$ is square and the exponent difference
on $\zeta_{2b}$ is even. This again gives a contradiction.

For **one digit** with $b$ odd put $B=b$, $S=\{r^a j\}$.
Complex conjugation gives the required nonsquare ratio. Indeed a
square congruent to 1 modulo 2 is 1 modulo 4 in the local integers at
all primes over 2, because 2 is unramified. Reducing the ratio modulo
4 would therefore identify a nonidentity $r$-th root with its inverse
modulo 2, impossible for odd $r$. For the binary digit $j=1$,
$b=2^{a+1}\ge16$, the phase has order $b$, so the product is $-3$.
It has negative sign as soon as $3\nmid v$, since the prime is then
$2\bmod3$. This will be an automatic sieve condition.

For **arbitrary subsets** we spell out the choice of $b$. For odd $B$
use the argument of [#949, §5](https://github.com/porarrirr/yamamura-conjecture/blob/0544cd34946881ca5541a6b4e6533b398b9661ed/research/strategies/one-residue-kummer.md)
at all divisors. If a non-invariant product occurs, take that divisor.
Otherwise, writing $C(T)=\sum_{j\in S}T^j$, the modulo 4 calculation
gives $C(\zeta_b^w)=C(\zeta_b)$ modulo 2 for every $w$ coprime to $b$.
Indeed each factor is $1+2(1+\zeta_b^j)$ modulo 4.
The polynomials $\Phi_b\bmod2$ over all $b\mid B$ are pairwise coprime,
including the trivial factor at 1. Thus $C(T^w)=C(T)$ modulo $T^B-1$
over $\mathbb F_2$ for every unit modulo $B$.
So $S$ is a union of entire orbits by additive order.

Choose a present order $s>1$ with the fewest distinct prime factors and take
$$
 b=\prod_{\ell\mid s,\ \ell\ {\rm prime}}
             \ell^{v_\ell(B)-v_\ell(s)+1}.
$$
An orbit of order $w$ maps to copies of the primitive roots of order
$t'=w/\gcd(w,B/b)$, each with multiplicity $\varphi(w)/\varphi(t')$.
For $t'=1$ the product is square. For $t'>1$ one copy has rational
product $3^{\varphi(t')}\Phi_{t'}(-2)$, congruent to 3 modulo 4 exactly
when $t'$ is squarefree, by Möbius inversion of $2^j+1$ at odd $j$.
The multiplicity is odd exactly when $w,t'$ have the same prime support.
Both conditions together require $w$ to be a product of a nonempty
subset of the exact prime powers of $s$. Only $s$ itself occurs by
minimality. Thus $u_y=D$ is a positive rational integer independent
of $y$, with $D\equiv3\bmod4$. If $3\nmid b$ then 3 has even valuation
in $D$, since $\Phi_{t'}(-2)\equiv\Phi_{t'}(1)\not\equiv0\bmod3$
for $1<t'\mid b$. For $p\equiv3\bmod4$ and $p\equiv1\bmod b$,
quadratic reciprocity gives
$$
 (D/p)=-\prod_{\ell\ge5,\ \ell\nmid b,\ v_\ell(D)\ {\rm odd}}(p/\ell).
                                                                  \tag{4}
$$
All products indexed by $\ell$ here run over primes.

For $B$ a power of 2, take $b=B$. Every order $s=2^i\ge4$ has a prime
of odd valuation in $\Phi_s(-2)=2^{s/2}+1$, between consecutive
squares and coprime to 6. The order of $-2$ at that prime is $s$,
so it can occur at no other order. At any prime above it in $K$,
exactly one factor of that order vanishes and has odd valuation.
Conjugation by the Galois group carries this to every index of
the orbit. Any partially occupied orbit therefore gives a non-invariant
product. For a union of orbits the product $D$ is rational, and
each present orbit of order at least 4 supplies an odd prime factor
$\ell\ge5$ of odd valuation outside $b$. The order-two orbit alone
has already been treated. Thus in all rational cases the desired sign
is either automatic after sifting or can be imposed using a nontrivial
product of quadratic characters at primes $\ell\ge5$ outside $b$.

### 3. Uniform prime ideal estimate used in (3)

Fix nonnegative smooth bumps $f,\psi\le1$ of positive integral, compactly
supported in $(1,2)$ and $(-.01,.01)$. Take
$$
 J=\log(X/2.4),\qquad
 W(t)=f(t/P)\sum_{e\in\mathbb Z}\psi(L(J/\log t-e)),\qquad
 H_0=\frac{P}{L}\int f\int\psi.
$$
Positive weight forces $|\log(p^e/(X/2.4))|\le .02$ with $e>0$
and puts the prime in the common second band. For a field $F$ of
degree $N$ and absolute discriminant $\Delta$, Dedekind GRH gives
$$
 \sum_p a_F(p)(\log p)W(p)
 =H_0+O_\lambda\big(P^{1-7\lambda/16}
                   (\log\Delta+N\log P)\big).                     \tag{5}
$$

Here are the details of the dependence on $F$. In the Fourier expansion
the coefficients $L^{-1}\widehat\psi(j/L)$ have bounded absolute sum.
Truncate at $|j|\le P^{\lambda/8}$ with error smaller than any inverse
power of $P$ times $N$ in the sum. With $T=P^{1-7\lambda/8}$, the
Mellin transform per mode is
$$
 M_j(s)=\int f(t)e^{2\pi i jJ/\log(Pt)}t^{s-1}\,dt .
$$
On $-1/2\le\Re s\le2$ its vertical $L^2$ norm and that of its derivative
are bounded by Plancherel. Above height $T$ both decay faster than
any inverse power of the height by integration by parts in $\log t$,
since all positive-order derivatives of the added phase are $O_k(T/L^2)$.
On height at most $T$ the sum of the suprema of $|M_j|$ on unit
intervals of a fixed vertical line is $O(\sqrt T)$ by the unit-interval
Sobolev inequality and Cauchy–Schwarz.

Apply Mellin inversion to the logarithmic derivative of the Dedekind
zeta function, moving the line from 2 to $-1/2$.
For the standard analytic properties and contour argument see
[Grenié–Molteni, §§2–3](https://arxiv.org/pdf/1312.4465).
The zero count of
[Hasanalizade–Shen–Wong](https://arxiv.org/pdf/2102.04663)
gives $O(\log\Delta+N\log(|t|+3))$ zeros in each unit height interval
by differencing, including bounded heights by counting to height 3.
The horizontal integrals tend to zero along heights avoiding those
zeros by a sufficiently small constant times the reciprocal of this
bound. Indeed subtract the completed logarithmic derivative at $2+it$
in the Hadamard expansion. The tail at distance over one sums with
inverse-square weights, the near terms cost at most the square of the
zero bound, and Stirling handles the gamma factors. On the new vertical
line the functional equation and absolute convergence at $3/2$ cost
$O(\log\Delta+N\log(|t|+3))$. The residues at zero cost $O(N)$.
By GRH the nontrivial zeros cost
$O(\sqrt{PT}(\log\Delta+N\log P))$. The pole at 1 gives $PM_j(1)$,
negligible for $j\ne0$ by integration by parts with parameter
$|j|J/L^2$, and yielding $H_0$ after the zero Fourier coefficient.
Prime powers and higher residue degrees cost $O(N\sqrt P L^2)$
by summing over rational prime powers. This proves (5).

In our fields $N\le 4 b^2t$. The log discriminant per degree is
$O(B+\log(2bt))$. Start with the cyclotomic discriminant bound
$\log(ht)$ per degree. Use the power-basis discriminant of $T^b-c_y$
at the next step, with every conjugate of $c_y$ of absolute value
at most 2. The last step if nontrivial has relative discriminant
dividing $(4u_y)$ and $|\sigma(u_y)|\le9^B$ for every embedding.
The excluded primes cost $O(N(B+1))$ before normalization.
Consequently replacing each prime count in (3) by its main term
has total error at most
$$
            O_\lambda(P^{1-7\lambda/16}(Bt)^6 L)                 \tag{6}
$$
per squarefree $t$. The loose exponent absorbs the sum over at most
$b$ values of $y$. We never adjoin the square roots for different
subsets at once. Estimate (5) is applied once per field for **a given**
subset. It is uniform, so there is no factor $2^B$ in the error.

### 4. Sifting the cofactor

We detail both the main term of the signed sieve and its losses.
Write $h=2b$ as above. Use the probability model obtained by choosing
a uniform reduced residue $p$ subject to $p\equiv1\bmod h$, with
independent lifts at the primes in the sieve and in the discriminant
of $\mathbb Q(\sqrt D)$ when $D$ is rational. The event for a prime
$\ell$ is $\ell\mid v=(p-1)/h$ and has probability
$$
 g(\ell)=
 \begin{cases}1/\ell &\ell\mid h,\\ 1/(\ell-1)&\ell\nmid h.\end{cases}
$$
For squarefree $t$ the probability of $t\mid v$ is $\varphi(h)/\varphi(ht)$.

In the non-invariant case the main term of (3), weighted by
$W(p)\log p$, is
$$
            \frac{H_0}{\varphi(h)}\frac{\varphi(b)}{b}
                   \Pr(t\mid v)\cdot\frac12.                      \tag{7}
$$
Indeed all the last degrees are 2. In the rational case replace
$\Pr(t\mid v)/2$ by $\Pr(t\mid v,\ (D/p)=-1)$, denoting joint
probability. To check this, a square root of $D$ in $F_{t,y}$ must
already be in $K_t$. For odd $b$ this follows by odd degree. In the
even case otherwise $D/c_y$ would be a square in $K_t$, contradicting
the nonsquareness of $c_y$ in the union of cyclotomic fields since
$\sqrt D$ belongs to that union. Thus the conditional probability is
zero when $\sqrt D\in K_t$ and $1/2$ otherwise by restriction of
cyclotomic automorphisms. This explains the degree normalization in
(3), also when the quadratic character has become principal.

On excluding $\ell\mid v$ for all primes $\ell\le z$ we have
$v$ odd, $(v,b)=1$ and $3\nmid v$, provided $\delta<\theta$.
For (4), or for the binary rational case with an external prime
$\ell\ge5$, fix the other residues. At $\ell$ either sign has conditional
probability at least $(\ell-3)/(2(\ell-2))\ge1/3$ since at most the
residue 1 is forbidden among the units. With no such prime the sign
is already negative. Thus the model probability of sifting and
getting the required sign is at least $\prod_{\ell\le z}(1-g(\ell))/3$.

For precision, the elementary upper and lower inclusion-exclusion
polynomials of [#965, §5](https://github.com/porarrirr/yamamura-conjecture/blob/e7f1e1d627efb0a89d13e3149bcea52631d15f3e/research/strategies/large-integer-shifts.md)
have expected gap at most $1/12$ of the unsigned survival probability.
Treat 2 and 3 exactly. At the other primes the forbidden probabilities
are at most $2/\ell$. In the groups
$(z^{2^{-i-1}},z^{2^{-i}}]$ truncate at the even order $2(i+c)$ for
an upper polynomial $U_i$ and one order earlier for a lower $L_i$.
Multiply the upper polynomials, and subtract
$\sum_i(U_i-L_i)\prod_{j\ne i}U_j$ for a lower bound. The pointwise
bounds follow by telescoping. Each group has bounded total density and
survival bounded below by Mertens. Its expected gap divided by
survival is $\ll C^{2(i+c)}/(2(i+c))!$ with $C$ absolute. Independence
and a sufficiently large fixed $c$ give the stated relative error.
The moduli are at most $z^{C_0}$ for an absolute $C_0$ by summing
$2(i+c)2^{-i}$, with coefficients $O(1+\log\log P)$.
Multiplying by the nonnegative sign indicator leaves the absolute
model gap no larger. This avoids any independence assumption on the
sign and sifting.

Take $7 C_0\theta+8\delta<\lambda/4$. Then (6) summed with these
coefficients is $o(P/(bL^2))$. Mertens gives
$\prod_{\ell\le z}(1-g(\ell))\gg1/(\theta L)$ with an absolute constant.
Since $\varphi(b)/b\ge1/2$, we have a lower bound
$$
                  \gg \frac{P}{b\theta L^2}                       \tag{8}
$$
in log weight. The constant is independent of the small fixed parameters
once $X$ is sufficiently large. Nonsquarefree $v$ cost
$O(L(P/(bz)+\sqrt{P/b}))$ by summing multiples of prime squares
above $z^2$. We can now count rational primes without phase weights
for the remaining losses.

### 5. Upper cutoff and exceptions

For any fixed $0<\tau\le1/2$ and modulus $D_0\le P^{1-\tau}$ we have
$$
 \sum_{n\equiv a\bmod D_0}W(n)=H_0/D_0+O_{\tau,\lambda}(P^{1-\nu}/D_0)
                                                                  \tag{9}
$$
for some $\nu>0$. This is the integer estimate (7) of #965.
Indeed with $N_0=P/D_0$ the $k$-th derivative on the progression of
the nonzero Fourier phase $jJ/\log n$ has fixed sign and size
$\asymp_k R/N_0^k$, $R=|j|J/L^2\in[P^{1/2},P]$.
Choose an integer $k>10/\tau$. In
[Heath-Brown, Theorem 1](https://arxiv.org/pdf/1601.04493)
the three normalized terms, up to $N_0^\varepsilon$, are
$(R/N_0^k)^{1/(k(k-1))}$, $N_0^{-1/(k(k-1))}$ and
$R^{-2/(k^2(k-1))}$. All save a fixed power, also after partial
summation against $f$. The zero mode follows by summation against
the smooth bump. This proves (9).

For $p=1+2bhw$ with $h$ now denoting a factor of $v$,
sieve the two integers $w,p$ at primes $5\le\ell\le P^\xi$ away
from $2bh$. By (9) and the upper polynomial just described, if
$2bhP^{C_0\xi}\le P^{1-\tau}$ the total $W$ weight is
$$
 \ll \frac{P}{bh\,\xi^2 L^3}
    \prod_{\ell\mid bh,\ \ell\ge5}(1-2/\ell)^{-1}.                 \tag{10}
$$
There are two forbidden residues, and the error from (9) is at most
$O_{\tau,\lambda}((1+\log\log P)P^{1-\nu}L^2/(bh))$ by summing
$2^{\omega(t)}/t$ over squarefree sieve moduli. The factor due to
$b$ in (10) is bounded absolutely by $\varphi(b)/b\ge1/2$ and
$\sum_\ell\ell^{-2}<\infty$.

If $v$ has a prime factor $w>P^{1-2\lambda}$, then $h<P^{2\lambda}$
and all primes of $h$ exceed $z$. Take $\tau=1/2$ and a fixed
$\xi<1/(4C_0)$, independent of $\lambda,\theta$. Both large primes
pass this upper sieve. The sum over these $h$ of the correction factor
for $h$ divided by $h$ is
$$
 \le\prod_{z<\ell\le P^{2\lambda}}
 \left(1+\frac{(1-2/\ell)^{-1}}{\ell-1}\right)
 \ll \lambda/\theta.
$$
Restoring $\log p$ in (10), the loss relative to (8) is $O(\lambda)$.
Choose $\lambda$ sufficiently small first, then $\theta,\delta$.
For $q\in E$ use $h=q$, $\tau=\lambda$,
$0<\xi<\min(\theta,\lambda/(2C_0))$ and $\delta<\lambda/4$.
Here $w=v/q$ has no small prime factors and passes that sieve.
The relative loss is $O_{\lambda,\theta}(\kappa)$, so choose $\kappa$
sufficiently small last. A fixed fraction of (8) survives. Dropping
the log weight and using $W\le1$ proves both assertions.

### 6. Scope and remaining obstruction

The hypothesis is consistent with actual third-quarter odd squares.
For example take $X=3\cdot2^k/2$ with large $k$, and $E$ empty.
The logarithm of $U L_Y$ is $O(P^{1-2\lambda}+Y)=o(\log X)$.
The interval of possible roots has length $\gg\sqrt X$. Choose
$m\equiv1\bmod U$ and $m\equiv0\bmod3$ to force a missing digit,
or $m\equiv1\bmod U L_Y$ to defeat every constructed test. The latter
can still have a different second-band witness. These constructions
make no assertion of actual residual roots.

For the fixed conjecture one needs a pointwise argument when the
missing-prime sum in (2) is large or $L_Y\mid m^2-1$.
Also, replacing Dedekind GRH in (5) by the Dirichlet input alone
would require an additional argument for the radical fields.
The rank assertion concerns products across degree labels. It does
not separate the individual conductor factors within a residual degree.

## 7. Consequence inside a single degree

The same estimates apply to many divisors of a **single** degree,
as opposed to varying the degree of the polynomial. Keep the
Dedekind GRH assumption, including its cyclotomic special cases, and
the parameters above. For an odd $n\in[X,1.1X]$ put
$$
 A_n=\operatorname{lcm}(1,\ldots,n) F_n,\quad
 R_d=\operatorname{Res}(\Phi_d,A_n),\quad
 V_l=\prod_{d\mid l,\ d>1}R_d\qquad (l\mid n).
$$
For a list of lengths $l\mid n$ with $U\mid l-1$ the parity assertion
of 2 holds for the $V_l$, with labels $l-1\bmod B$. Indeed
the same second-band calculation uses the monic resultant with
$1+Z+\cdots+Z^{l-1}$ at this fixed $A_n$. It gives
$$
 V_l\equiv c_p^{l-1}\big(2^{1-l}(1+2^l)/3\big)^{p^e}\bmod p,\qquad
 c_p=\operatorname{lcm}(1,\ldots,n)/p^e,
$$
also for $p\mid l$. The two surviving terms of $A_n$ are
$c_p(Z+Z^2/2)^{p^e}$ modulo $p$, and the resultant evaluates
the geometric sum at $-2$. Thus the labels use exactly the
same sign table. See also [#965, §3](https://github.com/porarrirr/yamamura-conjecture/blob/e7f1e1d627efb0a89d13e3149bcea52631d15f3e/research/strategies/large-integer-shifts.md).

### All conductor factors for a growing number of divisors

Take $B$ to be the largest power of 3 at most $Y$ and choose any
nonempty pattern of positive exponents $e_1,\ldots,e_t$ satisfying
$$
             \tau=\prod_i(1+e_i)\le\varphi(B).
$$
Put $w_i=\prod_{h<i}(1+e_h)$. Suppose $n=\prod_i r_i^{e_i}$
in the indicated interval with distinct primes
$$
             r_i\equiv1\bmod U,\qquad
             r_i\equiv 2^{w_i}\bmod B.                             \tag{11}
$$
Then **all $\tau-1$ nontrivial conductor factors $R_d$ are independent
modulo rational squares**. In fact each length $l=\prod_i r_i^{f_i}$
is $1\bmod U$ and has residue $2^{\sum_i w_i f_i}\bmod B$.
The exponents run exactly once through $0,\ldots,\tau-1$.
The order of 2 modulo $3^k$ is $2\cdot3^{k-1}$ by lifting the
exponent in $4^h-1$. Hence the nontrivial lengths have distinct
nonidentity residues. The rank statement applies to every nonempty
subset of them. The divisor incidence matrix taking the $R_d$ to
the $V_l$ is triangular with diagonal 1 over $\mathbb F_2$. This
also proves the claim for the $R_d$. Every nonempty product has a
negative test at $\gg P/(BL^3)$ primes. For even $e_i$ the full
product gives nonsquare discriminant. In particular $t=1$, $e_1=2$
separates both layers of a prime root. One may take $t=1$ and
$e_1=\varphi(B)-2$ even, giving $\tau-1\asymp P^\delta$ independent
columns at a single odd square. The construction is in the shift 1
case where all the classical residues modulo $U$ coincide.

These progressions really occur in the stated range under the same
assumption. Take $E=\varnothing$, $A=\sum_i e_i<\tau$,
$T=X^{1/A}$, and select all the primes in
$(T,(1+.01/A)T)$. The classes in (11) are reduced modulo $UB$
and this interval puts $n$ in $[X,1.1X]$. Uniformly in the pattern,
$$
   \log(UB)\ll P^{1-2\lambda}+\log P=o(\log T),\qquad
   \log T\ge P^{1-\lambda-\delta}.
$$
Dirichlet GRH follows here from the cyclotomic zeta assumption
by factoring into Dirichlet $L$-functions (include all cyclotomic
fields for this realization assertion). The GRH prime number
theorem in progressions gives the log-weighted main term
$.01 T/(A\varphi(UB))$ with error $O(\sqrt T\log^2(TUB))$ by
subtracting at the two endpoints. For the estimate one can also
use [#965, §8](https://github.com/porarrirr/yamamura-conjecture/blob/e7f1e1d627efb0a89d13e3149bcea52631d15f3e/research/strategies/large-integer-shifts.md)
with a smooth weight of width $1/A$, since any fixed power of
$A$ is $T^{o(1)}$. There are $T^{1-o(1)}$ primes per prescribed
class. In particular we can keep them distinct. Choosing
$X=1.6\cdot2^k$ puts these examples strictly in the third quarter
because $n/X\le e^{.01}$. Conversely replacing all second
congruences in (11) by 1 makes the entire table blind, including
every length, and is just as realizable.

### Mixed labels

There is a second extension using just the projection of
[#1037, §2](https://github.com/porarrirr/yamamura-conjecture/blob/dbd6b9a3fb44c588302e7c89ff8f6ecf76470ba9/research/strategies/mixed-residue-support.md).
Allow any $1<B\le Y/2$ with $\varphi(B)/B\ge1/3$ and use labels
$(l-1)/2\bmod B$ for $U\mid l-1$. Then all $B-1$ nonzero labels
again have full binary rank, with the same order of magnitude for
the number of negative tests of any nonempty subset. Here we need
no fixed-field distribution statement from that note.

For a set of labels choose a largest order $s$, and let $d$ be
the divisor of $B$ supported on the primes of $s$, retaining their
full powers. Take $b=d$ for odd $d$ and $b=2d$ otherwise.
Then $b\le Y$, $\varphi(b)/b\ge1/3$, and the factors for a unit
phase are $3(1+2\zeta_b^{2yj})$. For even $b$ we have $4\mid b$,
so $\sqrt2\in K$. The degree argument of §1 for $c_y$ still
applies. Besides nonsquareness we must exclude an $\ell$-th power
for any odd prime $\ell\mid b$. This follows since its valuation
at 2 in $K_t$ is a power of two. All discriminant bounds remain
valid with absolute constant changes. The lower bound on the totient
ratio gives just a different absolute constant in (8) and (10).
Take the small parameters for both applications from the start.

If $s>3$, the private valuation argument in the cited §2 supplies
$\rho\ge5$ outside $2b$ at which $u_y$ has odd valuation at some
prime above $\rho$, for every unit $y$. In (3), whenever $\rho\nmid t$,
the fields $F_{t,y}/K$ are unramified there by their radical
discriminants. Thus (7) holds exactly for these $t$. Omit $\rho$
from the lower sieve. If $\rho\le z$, subtract the **unsigned**
upper sieve bound for $\rho\mid v$ (use the first term of (3)).
In units of the main factor of (7) before the $1/2$, times the
survival probability away from $\rho$, this leaves at least
$$
       \tfrac12(1-1/12) - \tfrac1{\rho-1}(1+1/12) \ge 3/16 .
$$
There is still a positive absolute margin. In §4 increase $C_0$
by 1 to allow this extra prime. If $\rho>z$ no subtraction is
needed. The upper cutoff and exceptional prime estimates are
unchanged. For $s=2$ the product is $-3$ times a square. For $s=3$
only order three survives after projection, with either a
non-invariant singleton (complex conjugation ratio $-1$) or
the pair of product 27 times a square. The sifted primes for
the pair are $1\bmod3$, $3\bmod4$, so the sign is negative.
This proves the extension. It still requires the common divisibility
hypothesis. In particular full column rank here does not by itself
eliminate the zero label of the full length.
