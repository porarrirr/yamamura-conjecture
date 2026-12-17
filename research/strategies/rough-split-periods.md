# Second-band witnesses from one half of the auxiliary primes

For [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The analytic assertions are **paper proof candidates**. The finite
tests at shifts $3,-3$ are in
[RoughSplitPeriod.lean](../../Yamamura/Research/RoughSplitPeriod.lean).

## 1. Pointwise statement

Fix an integer $t\ne 0,1$ with $t\ne -12a^2$ for integers $a$.
Let $\chi$ be the primitive quadratic character of $\mathbb Q(\sqrt t)$
if $t$ is nonsquare. If $t$ is a positive square use the character of
$\mathbb Q(\sqrt3)$ instead. Put $P=(\log X)^{1/3}$ and $L=\log P$.

**Claim.** There exist $\theta,\kappa>0$ such that, for all sufficiently
large $X$ and each odd $m\in[X,1.01X]$, if
$$
 E_t(m)=\sum_{\substack{P^\theta<q\le P^{1-\theta},\ q\ {\rm prime}\\
             \chi(q)=1,\ q\nmid m^2-t}} \frac1q <\kappa ,
 \tag{1}
$$
then $\gg_t P/L^3$ distinct primes $p\in(P,2P]$ satisfy
$$
 2p^e\le m^2<3p^e\quad(e\ge1),\qquad
 \left(\frac{3(1+2^{m^2})}p\right)=-1.
 \tag{2}
$$
Each such prime proves nonsquareness of the rational discriminant and
the symmetric group in every degree $(mp^j)^2$ for $j\ge0$ by
[Detects.tower](../../Yamamura/Research/OddSquareCriterion.lean).
The local sign proves existence of an odd valuation somewhere. It does
not assert that the valuation at the testing prime is odd.

For nonsquare $t$, (1) charges only primes at which the congruence
$m^2=t$ is soluble. For square $t>1$ it leaves half the primes free
even though the congruence is soluble there. Constants can be chosen
simultaneously for any fixed finite list by taking minima. A residual
root has to violate (1) for every listed shift.

[PR #944, §6](https://github.com/porarrirr/yamamura-conjecture/blob/df946139b8c5a6eb5abf576ea8f33591c325f211/research/strategies/short-window-binary-rank.md)
and [#948](https://github.com/porarrirr/yamamura-conjecture/blob/71678e60aa57b4772b832335f75da82473d4567e/research/strategies/rational-square-periods.md)
charge missing primes on the full interval.
[PR #952](https://github.com/porarrirr/yamamura-conjecture/blob/a33cfeac0dc17189f5b0f8a38c290ec487e5feb9/research/strategies/inverse-split-period.md)
allows varying negative squares but starts charging split primes at
$\log L$. Here the shifts are fixed. The sum of reciprocals of the split
primes between $\log L$ and $P^\theta$ tends to infinity. We remove
this entire range by a second sieve on the split primes and re-evaluate
the switched sum with the same restriction. Simply charging those primes
as errors in #952 would lose its lower bound.

## 2. Choosing the progression

Write $n=m^2\equiv1\bmod8$. We will take $p=hv+1$ with $v$ odd,
$h\in\{2,4,16\}$, $\chi(v)=1$ and $p\equiv2\bmod3$. At all further
odd primes in the fixed modulus require $v,p$ units. We want (2)'s
sign whenever $v\mid n-t$. Powers of 2 with negative exponents below
are in $\mathbb F_p^\times$.

**The two shifts of absolute value 3.** In both cases take
$v\equiv1\bmod 12$, and require $p\equiv 2$ or $4\bmod 7$.
Both $3$ and $-3$ have symbol $+1$ at $v$ (Jacobi notation).
Reciprocity gives $(3/p)=-1,\ (7/p)=1$.

* For $t=3$ take $h=4$. As $n\equiv1\bmod4$, we have
  $n\equiv3+2v\bmod 4v$. Since $p\equiv5\bmod8$, $2^{2v}=-1$.
  The test is $-21$, a nonsquare.
* For $t=-3$ take $h=16$. We have $4v\mid n+3$ and $2^{8v}=1$.
  Hence $2^{n+3}=\pm1$. Multiplying the test by the square 8 gives
  $27$ or $21$. Both are nonsquares, with no prescribed quartic
  symbol of 2. Here $h=2$ would force $v\equiv2\bmod3$, impossible
  for a product of split primes. With $h=4$ we would get $2^n=2^{-3}$
  and the positive symbol of $27/8$ since both 3 and 2 are nonsquares.

**Other odd shifts.** For $t=-1$, choose $h=2$, $v\equiv1\bmod4$,
$v\equiv2\bmod3$. Then $2v\mid n+1$ and $9/2$ has negative symbol.
Otherwise use $h=4$, $v\equiv1\bmod12$. The sign to prescribe is that of
$$
 B=3(1+(-1)^{(t-1)/2}2^t).
$$
Indeed $n-t$ is $0$ or $2v$ modulo $4v$, according as $t$ is
$1$ or $3\bmod4$. There is a prime $r\ge7$ with odd valuation in $B$.
For $j=|t|\ge5$ odd, $2^j+1$ is neither a square (factor the difference
of squares) nor three times a square (reduce modulo 8).
Also $2^j-1\equiv7\bmod8$ and is prime to 3. Neither sign admits 5.
At 5 use $v\equiv4\bmod5$ if needed. At all $r\ge7$ in the modulus
we can prescribe $(v/r)$ and $(p/r)$ independently. In fact the count
of residues with two specified signs, omitting $v=0,-1/h$, is at least
$(r-5)/4$ by expanding the indicators and using the quadratic sum for
$v(hv+1)$, with two distinct roots. Make $v$ a quadratic residue
at every such prime. This gives $\chi(v)=1$ by reciprocity. Fixing
all but one of the $p$-signs lets us prescribe $(B/p)=-1$.

**Even shifts.** First take $h=2$, $v\equiv3\bmod4$,
$v\equiv2\bmod3$. Then $p\equiv7\bmod8$ and $2^v=1$. The test is
$B=3(1+2^t)$. Here $(3/p)=1$ and the odd number $2^{|t|}+1$
is prime to 3 and strictly between consecutive squares. It has a
prime of odd valuation at least 5. We can prescribe the sign of $B$
as above. If 5 enters the fixed modulus, choose $(p/5)=-1$:
$p=2,3\bmod5$ give both choices of $(v/5)$.
For the condition $\chi(v)=1$, note that $(3/v)=1$, and $(2/v)$ can
be chosen either way by lifting modulo 8. A prime $\ge5$ in the
squarefree part of $t$ also allows either sign independently. This leaves
only the signed squarefree parts $-1,-3$. The latter is excluded for
even shifts in the claim. For $t=-a^2$ with $a$ even, change to
$v\equiv1\bmod4$ so $p\equiv3\bmod8$ and $\chi(v)=1$.
Now $2^v=-1$, $n-t$ is odd and $B=3(1-2^t)$.
The coprime factors $2^{a^2/2}\pm1$ include the plus factor, a
nonsquare prime to 3. Again there is a prime of odd valuation at
least 5, and at 5 either sign of $p$ is available.

These choices by CRT give a fixed progression $p\equiv b\bmod K$.
Take $K$ divisible by $2h$, $h\,\mathrm{cond}(\chi)$ and every
prime used above, increasing its 2-part as necessary. Thus
$(b,K)=1$, $b=1+h b_0$, $(b_0,K)=1$, $\chi(b_0)=1$, and $K/h$
contains every prime of $K$. In particular $h\varphi(K/h)=\varphi(K)$.
The split condition will be imposed on **each** prime of $v$ below.

## 3. A sieve with the same cutoff on both sides

We give details of the prime supply, adapting
[Teräväinen, §6, in particular (6.2)–(6.11)](https://arxiv.org/pdf/1611.08585#page=23).
His theorem for sums of two squares does not assert the version with a
different character and the extra roughness constraint. The two changes
are handled below. We use the lower semilinear and upper linear sieve
bounds in his (6.4) and (6.6), i.e. the beta sieve with dimensions
$1/2$ and 1. All implied constants may depend on the fixed progression.

Let $J=\log(X^2/(5/2))$. Take $W(y)=w(J/\log y)$, where $w$ is
the periodization of $\psi(Lu)$ for a nonzero smooth $0\le\psi\le1$
supported on $(-.01,.01)$. Write $\beta=\int_0^1w\asymp1/L$.
On $P<y\le2P$, positive weight implies $|J-e\log y|<.02$ for a
positive integer $e$, hence the entire interval of roots is in the
second band at $y$. Put
$$
 \sigma=3.01,\quad a=1/\sigma,\quad \rho_2=.41,\quad \rho_1=.49,\quad
 y=P^a,\quad z=P^\theta .
$$
We first choose a small fixed auxiliary error, then take $\theta>0$
sufficiently small and fixed, and finally let $P$ tend to infinity.

For primes $r\nmid K$ call $\chi(r)=1$ split and $\chi(r)=-1$ inert.
Let $V_\pm(x)$ be the product of $1-1/(r-1)$ over the corresponding
primes up to $x$. By Mertens in fixed progressions,
$V_\pm(x)\sim c_\pm/\sqrt{\log x}$, $c_+c_-=C_K$, where
$$
 C_K=2e^{-\gamma}\prod_{r>2}\left(1-\frac1{(r-1)^2}\right)
                   \prod_{2<r\mid K}\frac{r-1}{r-2}
$$
(products over primes). These estimates with relative errors
$O_K(1/\log x)$ also give the dimension hypotheses for the sieve.

**Lower sum.** Count primes $p\in(P,2P]$, $p\equiv b\bmod K$ with
weight $W(p)$ such that $v=(p-1)/h$ has no inert factor up to $y$ and
no split factor up to $z$. Denote this count by $S$. At squarefree
$d$ prime to $K$ the condition $d\mid v$ has local density
$1/\varphi(d)$ among the primes of the progression. We claim that
for any fixed small $\varepsilon>0$ and all sufficiently small $\theta$,
$$
 S\ \ge\ \frac{\beta P}{\varphi(K)L}V_-(y)V_+(z)
      \left(f(\rho_2\sigma)-\varepsilon+o(1)\right),\qquad
 f(s)=2\sqrt{\frac{e^\gamma}{\pi s}}\operatorname{arsinh}\sqrt{s-1}.
 \tag{3}
$$
Here $1<s<2$. The prime main term may equivalently use
$\beta\int_P^{2P}du/\log u$ in place of $\beta P/L$.

Indeed, let $B^-$ be the lower semilinear weight on the inert
primes at level $P^{\rho_2}$, and $B^+$ a nonnegative upper weight
on the same primes with independent mean $O(V_-(y))$.
For the latter it suffices to sieve only up to a smaller fixed power
of $P$ with level $P^{.1}$. Take upper and lower fundamental-lemma
weights $A^\pm$ for the split primes up to $z$ with level $P^{.0001}$.
With $\theta$ small, their independent means are $V_+(z)$ times
$1+O(\varepsilon')$, for arbitrarily small fixed $\varepsilon'$.
Then
$$
             B^- A^+ - B^+(A^+-A^-)
$$
is a pointwise lower bound, by first replacing $B^-$ by the actual
inert indicator and $B^+$ by the same indicator. Independence of the
two sets of primes gives (3) with the distribution errors estimated
in §5. In particular we have not multiplied two potentially negative
lower weights. The elementary upper and lower weights can be obtained
by the grouped truncations of [#949, §4](https://github.com/porarrirr/yamamura-conjecture/blob/0544cd34946881ca5541a6b4e6533b398b9661ed/research/strategies/one-residue-kummer.md).
In successive groups $(z^{2^{-i-1}},z^{2^{-i}}]$ use the even order
$2(i+c)$ and the preceding odd order. The product of the uppers
minus the sum of individual gaps times all other uppers gives the
lower polynomial. The sum of relative gaps is bounded by the sum
of $O(M^{2(i+c)}/(2(i+c))!)$ for fixed $M$, since each group's
density sum is bounded and its survival product bounded below.
First choose $c$ large, then $\theta\sum_i 2(i+c)2^{-i}<.0001$.

**Switched sum.** If a surviving $v$ has any inert factor, it has
exactly two counted with multiplicity. In fact $\chi(v)=1$ and
$y^4>P\ge v$. Write $v=u k l$ where $k\le l$ are inert primes above
$y$ and every prime of $u$ is split and above $z$. To upper bound
the weight $T$ of these rows, retain $k$ and $u$ but allow $l$ to be
any prime giving the progression and size conditions. Keep
$k^2u\le 2P/h$ and allow the entire interval $P<1+hukl\le2P$
for $l$. Sieve $1+hukl$ from above at $P^{1/5}$ with level $P^{\rho_1}$.
For $d$ prime to $Kuk$ the two congruences for $l$ specify one unit
class modulo $(K/h)d$. The main term for the inner prime sum is
$$
 \frac{\beta}{\varphi(K/h)\varphi(d)}
 \int_P^{2P}\frac{dw}{h u k\log((w-1)/(h u k))}
$$
up to the negligible change of variable from $w-1$ at endpoints.
For $(d,uk)>1$ the actual divisibility is impossible and these
primes are omitted in the sieve at that $u,k$. The linear sieve
product is $(5+o(1))C_K/L$ uniformly, since $uk$ has $O_\theta(1)$
prime factors all above $z$. Use the upper sieve function
$F(5\rho_1)=2e^\gamma/(5\rho_1)$ and §5. With $x_j=\log j/L$ this gives
$$
 T\le\frac{\beta P C_K}{\varphi(K)L^2}
 \left(\frac{2e^\gamma}{\rho_1}+o(1)\right)
 \sum_{\substack{u,k\ {\rm as\ above}\\uk^2\le2P/h}}
       \frac{1}{uk(1-x_u-x_k)}
 +o(\beta P/L^2).
 \tag{4}
$$
All denominators $1-x_u-x_k$ are bounded below by $a$. No prime
density or parity saving has been used on $l$ beyond its progression.

## 4. Recomputing the switched constant

For fixed $\theta$ the sum in (4) tends to $\int G\,d\mu_\theta$, where
$$
 G(u)=
 \begin{cases}
 \displaystyle\frac{\log(\sigma(1-u)-1)}{2(1-u)} &0\le u\le1-2a,\\
 0&u>1-2a ,
 \end{cases}\qquad
 \mu_\theta=\sum_{j\ge0}\frac{\nu_\theta^{*j}}{j!},\qquad
 d\nu_\theta(x)=\mathbf 1_{\theta<x\le1}\frac{dx}{2x}.
$$
Indeed Mertens in the split classes gives $\nu_\theta$ as the
limit of the measures with mass $1/q$ at $\log q/L$. Repetitions
in the products cost $o(1)$ by $\sum_{q>z}1/q^2=o(1)$ and the number
of factors is bounded at fixed $\theta$ on the range of integration.
The term $j=0$ has mass 1 at 0 and must be kept. In the inert
variable $k$ the integral is
$\int_a^{(1-u)/2}dr/(2r(1-u-r))=G(u)$ on the nonempty interval.
The boundary $x_u+2x_k=1$ has measure zero, including at the atom.

Here is a way to take the second limit without assuming a mean-value
theorem uniform in a moving set of excluded primes. The probability
measure $\sqrt\theta\,\mu_\theta$ has Laplace transform
$$
 \exp\left(\int_\theta^1(e^{-sx}-1)\frac{dx}{2x}\right).
$$
It converges weakly to a probability measure $\mu$ by continuity at
zero of the limiting transform $H$. Equivalently sum independent
compound Poisson variables on successive dyadic subintervals of
$(0,1]$ with intensity $dx/(2x)$. Their expectations sum to $1/2$,
and omitting the jumps up to $\theta$ costs at most
$\mathrm{Lip}(G)\theta/2$ in the expectation of $G$.

Differentiation gives $-H'(s)=H(s)(1-e^{-s})/(2s)$, whence
$u\,d\mu(u)=\tfrac12(\mu * \mathbf 1_{[0,1]}du)(du)$ by uniqueness
of Laplace transforms. Also $H(s)\sim e^{-\gamma/2}s^{-1/2}$ by the
integral for Euler's constant, so there is no atom at zero. On $(0,1)$
the cumulative function $M$ is locally absolutely continuous and
$u M'(u)=M(u)/2$. Thus the density is a constant times $u^{-1/2}$.
The large-$s$ asymptotic fixes the constant at $e^{-\gamma/2}/\sqrt\pi$.

Normalize (3) and (4) by $\beta P C_K/(\sqrt\theta\,\varphi(K)L^2)$.
Sending the auxiliary error and $\theta$ to zero after the large-$P$
limit, the difference of the bounds is
$2e^{\gamma/2}/\sqrt\pi$ times
$$
 \frac{\operatorname{arsinh}\sqrt{\rho_2\sigma-1}}{\sqrt{\rho_2}}
 -
 \frac1{\rho_1}\int_0^{\sqrt{1-2/\sigma}}
       \frac{\log(\sigma(1-x^2)-1)}{1-x^2}\,dx> .72-.652>0 .
 \tag{5}
$$
The integral uses $u=x^2$. The rational bounds from #952 are
replayed locally below. Thus a **fixed** sufficiently small $\theta$
leaves weight $\gg \beta P/(\sqrt\theta L^2)$ with every factor of
$v$ split and greater than $P^\theta$. The implied lower constant
is independent of all sufficiently small $\theta$.

## 5. Distribution errors for the two sieves

We detail the estimates because using the asymptotic for unrestricted
split products from the original switching argument would not justify
(4). All moduli below are prime to $K$ unless a fixed part is displayed.
We use the nonlinear phase method of
[#952, §§3–4](https://github.com/porarrirr/yamamura-conjecture/blob/a33cfeac0dc17189f5b0f8a38c290ec487e5feb9/research/strategies/inverse-split-period.md).
Here the lower weight includes a new factor $d_0\le P^{.0001}$ and
the upper sum has a restricted coefficient on $u$.

Both (3) and (4) allow an aggregate error $O_A(P/L^A)$ for any fixed
$A$. In (3) sum over the lower semilinear moduli $d_1\le P^{.41}$
times the split moduli $d_0$; the other product of weights has
$d_1\le P^{.1}$. In (4) use the upper linear moduli $d\le P^{.49}$,
summed jointly with $u,k$. Coefficients on moduli are bounded by powers
of the divisor function with at most logarithmic factors.

Expand $W$ in modes of $J/\log w$ with coefficients
$L^{-1}\widehat\psi(j/L)$. Their absolute sum is bounded and the tail
$|j|>P$ saves arbitrary powers of $P$. The constant term is $\beta$.

**Zero mode.** For (3) the
[Bombieri–Vinogradov theorem](https://kskedlaya.org/18.785/bombieri.pdf)
applies to $Kd_0d_1\ll_K P^{.4101}$. The factors are coprime and the
two sets of primes disjoint. Logarithmic multiplicities are absorbed by
increasing the log saving.

For (4), the progression for $ukl$ has modulus $Q=(K/h)d$ and is
invertible. Put $b'=uk$. The conditions are
$b'l\equiv b_0\bmod K/h$ and $h b'l\equiv-1\bmod d$.
Here $b'\gg P^a$, $b'\ll P^{1-a}$ and $l\gg P^a$ on the range in
question. The number of representations of $b'$ is divisor bounded.
Character orthogonality gives the stated density $1/\varphi(Q)$ on
the principal term, retaining $(b',Q)=1$, by the prime number theorem
for $l$. The sum of $1/(uk)$ is bounded for fixed $\theta$ by the
Euler product on $(P^\theta,P]$ and Mertens. The errors allowed by
the prime number theorem therefore suffice even after summing
$1/\varphi(Q)$.

For nonprincipal characters write $Q=rs$ with primitive conductor $r$.
On dyadic ranges $b'\asymp B,l\asymp H,r\asymp R$, $BH\asymp P$,
insert coprimality to $s$ into each coefficient. The product interval
can be separated by Perron at half integers with height $P^{10}$,
costing $O(L)$ in coefficient mass. At fixed $s$, Cauchy–Schwarz
and the multiplicative large sieve bound the contribution, up to log
powers, by
$$
 \frac{\sqrt{(B+R^2)(H+R^2)BH}}{R\varphi(s)} .
$$
Indeed $1/\varphi(rs)\le(r/\varphi(r))/(R\varphi(s))$ for $r\ge R$,
and the coefficient square sums are bounded by their lengths times log
powers. This suffices after summing $1/\varphi(s)$ when
$L^{C(A)}\le R\ll_K P^{.49}$. For smaller conductors apply
Siegel–Walfisz to $l$ for each $b'$ before separating the interval.
Primes dividing $s$ cost $O(L)$ per inner sum and the conductor sum
costs only log powers. No cancellation in the coefficient on $u$
is asserted.

**Nonzero modes.** For $1\le |j|\le P$, the phases on products are
$F(w)=jJ/\log(cw+c')$ with $(c,c')=(1,0)$ or $(h,1)$. Put
$T_0=|j|J/L^2$. On $u\asymp U,v,v'\asymp V,UV\asymp P$,
$V\ll\sqrt P$, for each fixed derivative order $b\ge1$,
$$
 \left|\partial_u^b F(uv)\right|\asymp_b T_0/U^b,\qquad
 \left|\partial_u^b(F(uv)-F(uv'))\right|\asymp_b
         \frac{T_0|v-v'|}{U^b V L}\quad(v\ne v').
$$
For $c'=0$, differentiation gives $jJu^{-b}$ times a polynomial
in $1/\log(cuv)$ with first term $(-1)^b(b-1)!/\log^2(cuv)$.
Use the mean value theorem in $\log v$ for the difference.
The shift by 1 changes each derivative by $O_b(T_0/(P U^b))$.
On a progression of step $D$ with ambient length $H=U/D\gg P^\eta$,
the derivative in the progression variable is of order $T'/H^b$ with
$P^2\le T'\le P^{4.2}$. Choose $b>10/\eta$. By
[Heath-Brown, Theorem 1](https://arxiv.org/pdf/1601.04493#page=3)
the exponential sum over any subinterval is $O_\eta(H P^{-\nu})$,
some $\nu>0$. For lengths below $HP^{-1/(2b)}$ use the trivial
bound, otherwise the derivative times the length to the power $b$
is $\gg P^{3/2}$, and the derivative is $O(P^{-5})$.
This also works for a single integer variable of length $\asymp P$.

For clarity, the bilinear step permits arbitrary divisor-bounded
coefficients separately on $u,v$ and on the pair of factors of the
squarefree modulus $d=rs$, $r\asymp R,s\asymp S$. Use the congruence
$uv\equiv 1\bmod d$ or $huv\equiv-1\bmod d$ as appropriate, and the
additional fixed class. A power saving holds when
$$
                 R\le V P^{-\eta},\qquad RS^2\le U P^{-\eta}.
 \tag{6}
$$
Cauchy–Schwarz in $r,u$ costs $RU P^{o(1)}$ in the squared bound.
For fixed $r,s,s'$ put $g=(s,s')$. Compatibility forces
$v=v'\bmod rg$; there are $O(V^2/(rg))$ off-diagonal pairs.
The remaining $u$ are in a progression of step $r[s,s']$ up to
a fixed factor, of ambient length $\asymp Ug/(RS^2)$.
For $v\ne v'$ the preceding derivative bound thus gives
$O(P^{-\nu+o(1)}UV^2/R)$ after summing $r,s,s'$ inside Cauchy.
The diagonal there is $O(P^{o(1)}UV)$ since
$\sum_{s,s'\asymp S}(s,s')\ll S^2\log(2S)$. This proves the saving.
The original product interval only shortens the inner intervals.

Here are the factorizations verifying (6), so that no distribution
past the available levels is implicit. Constants in dyadic endpoints
can be absorbed with $\eta=.0003$. Put $Z=V P^{-.001}$.

* For (3) replace the prime sum by a von Mangoldt sum by partial
  summation. Proper prime powers cost $O(P^{1/2+o(1)})$ even summed
  over the moduli, by the divisor bound on $p^i-1$. With
  $M=\mu\,\mathbf1_{[1,(3P)^{1/3}]}$ use the three-factor
  Heath-Brown identity
  $\Lambda=\sum_{i=1}^3(-1)^{i-1}\binom3i M^{*i}*1^{*(i-1)}*\log$
  on this range. It follows by expanding
  $(\mathbf1_{\{1\}}-M*1)^{*3}*\Lambda$. After dyadic division, a
  variable of length at least $P^{2/3}$ has constant or logarithmic
  weight and admits the single-variable estimate in progressions.
  Otherwise group into two factors with $P^{1/3}\ll V\ll\sqrt P$:
  take a variable in the middle third of the log range or multiply
  smaller ones until reaching the first third.
* In the lower semilinear support write $d_1=q_1\cdots q_j$ in
  decreasing prime order. We have $q_1\le P^a<Z$ and
  $q_1q_2^2\le D=P^{.41}$ when $j\ge2$. Use the largest prefix
  $r\le Z$. If all fit, $rs^2\le D P^{.0002}$ after placing $d_0$
  in the other factor. If the second prime crosses $Z$, then
  $r>Z^2/D$ and $rs^2\le D^3P^{.0002}/Z^2$. At a later crossing
  $r>Z^{2/3}$ and $rs^2\le D^2P^{.0002}/Z^{2/3}$.
  Each fits (6), including at the extremes of $V$. The
  fundamental-lemma upper error product may use $r=d_0d_1,s=1$.
* For (4) group $k$ against $ul$. The constraint $uk^2\le2P/h$
  separates by Perron at the intervening half integer as before.
  The restriction to split primes above $z$ is entirely on $u$.
  Since $P^a\le k\ll\sqrt P$, either ordering of the two dyadic
  variables gives $V\gg P^a$. In the upper linear support at
  $D=P^{.49}$ we have $q_1\cdots q_{i-1}q_i^3\le D$ for odd $i$,
  hence $q_1\cdots q_{i-1}q_i^2\le D$ for all $i$ by the preceding
  odd inequality. Take factors for $r$ from the smallest until the
  first rejection $q_i$. Then $r>Z/q_i\ge Zd/D$, so
  $rs^2=d^2/r\le D^2/Z$. If all fit, $s=1$. This proves (6).

Summing dyadic ranges and the Fourier coefficients preserves a power
saving. The zero modes and the nonzero modes together justify the
two aggregate remainders used in §§3–4.

## 6. Removing the remaining losses

The preceding single-variable estimate gives for fixed $\tau>0$,
every $d\le P^{1-\tau}$ and class $b'\bmod d$,
$$
 \sum_{P<w\le2P,\ w\equiv b'\bmod d}W(w)
 =\frac{\beta P}d+O_\tau(P^{1-\nu_\tau}/d).
$$
Consequently an upper sieve on the other primes up to $P^\xi$
forbidding at most two classes per prime, with $\xi>0$ sufficiently
small in terms of $\tau$, costs at most a constant times
$\beta P/d$ times the independent survival product. Indeed use
the grouped upper polynomial in §3 with sieve level $P^{\tau/2}$.
The progression error with $\tau/2$ saves a power even after
summing over the sieve divisors $e$, since
$\sum_{e\le P}2^{\omega(e)}/e\ll L^2$.

1. If $q>P^{1-\theta}$ divides $v$, then $v=q$ since $v<P$ and
   every prime factor exceeds $P^\theta$. Sieve both $p$ and
   $(p-1)/h$ for primality, excluding 0 and 1 outside $K$, with a
   fixed small exponent independent of $\theta$. The loss is
   $O_K(\beta P/L^2)$. Choose $\theta$ small enough to absorb
   this using the factor $1/\sqrt\theta$ in §4.
2. All $q^2\mid v$ with $q>P^\theta$ together cost
   $O(P^{1-\theta}+\sqrt P)$ even without primality or weights.
3. At a missing split $q\in(P^\theta,P^{1-\theta}]$, use $p=1\bmod q$
   and sieve outside $Kq$ up to a small fixed power $P^\xi$ with
   $\xi<\theta$. Exclude 0 and 1, necessary by primality of $p$ and
   roughness of $v$. This loses $O_{K,\theta}(\beta P/(q L^2))$.
   Choose $\kappa$ small after fixing $\theta$.

The surviving $v$ are squarefree with each prime dividing $m^2-t$.
Thus $v\mid m^2-t$, and §2 proves (2). The remaining weight is
$\gg_t\beta P/L^2$, hence so is the number of primes. This finishes
the paper argument.

## 7. Scope, examples and unfinished cases

Choosing one root of $t$ at each split prime in (1) is possible
for large $X$. The log of their product is $O(P)=o(\sqrt{\log X})$.
CRT, with the additional choice $m=3\bmod6$, gives composite roots
in every sufficiently large interval. For prime roots use the same
[Landau–Page and progression argument as #952, §6](https://github.com/porarrirr/yamamura-conjecture/blob/a33cfeac0dc17189f5b0f8a38c290ec487e5feb9/research/strategies/inverse-split-period.md)
([Maynard, (6.15)](https://arxiv.org/pdf/1405.2593#page=10)).
Omit one prime from the modulus for each possible exceptional conductor
at the two endpoints, at cost at most $2P^{-\theta}$ in (1).
Summing (6.15) over the remaining nontrivial conductors loses
$\exp(O(P))$ against a saving $\exp(-c\sqrt{\log X})$.
The prescribed residues are units and the main term in the
von Mangoldt sum is asymptotic to $.01X/\varphi(M)$ for the remaining
modulus $M$. Removing prime powers still leaves $X^{1-o(1)}$ primes.
For $X=\sqrt{(8/5)2^j}$ the entire interval is in the third quarter.

There is a direct separation at $t=-3$. One can set $m=1$ at
**every** prime $5\le q\le P^\theta$, and choose $m^2=-3$ at the
split primes of (1). One may impose an additional fixed divisor
coprime to these moduli for composite roots. This makes the mass
of missed split primes between $\log L$ and $P^\theta$ diverge.
The primes $q=2\bmod 3$ in the middle range also give a fixed
positive missing mass if charged. For a fixed different rational
shift, the split primes in the middle range themselves give a
positive missing mass, as the two prescribed values agree at
only finitely many such primes. These examples are detected, so
they are not examples of residual roots.

For any finite list of shifts in §1 there are also odd roots
with $m=1$ at all auxiliary primes in the respective windows,
by the same CRT bound. Every one of the sums then tends to
$\frac12\log((1-\theta)/\theta)$ for common $\theta$.
Thus the input condition need not hold even at a single listed
shift. Nothing here proves (1) for arbitrary residual roots,
or that a residual root exists. The first remaining goal is to
force a negative sign or an odd valuation of the full product at
an input that evades all these congruence conditions. The exclusion
of $-12a^2$ in §1 is a limitation of these progressions. For
$h=2$, $\chi(v)=(-3/v)=1$ would force $v=1\bmod3$ and hence
$3\mid p$. No impossibility is claimed for larger $h$.

### Verification

The Lean results `plus_three` and `minus_three` have no
analytic or squarefreeness hypotheses. In addition `split_divisor`
and `no_smaller_two_part` prove that for $3\nmid m$ and
$v$ the odd part of $p-1$, $v\mid m^2+3$ cannot give a detector
if $v_2(p-1)\in\{1,2,3\}$. For the 2-part 8, just as for 2, one
would have $v=2\bmod3$ while every such divisor is $1\bmod3$.
The endpoint `examples` uses the following two roots and every
multiple of each by a power of its own testing prime.

| $t$ | $m$ | $p$ | $e$ | $v$ | $2^{m^2}\bmod p$ |
| --- | ---: | ---: | ---: | --- | ---: |
| $3$ | 87768731 | 7877 | 4 | $11\cdot179$ | 7869 |
| $-3$ | 58816621 | 6449 | 4 | $13\cdot31$ | 5643 |

Here the second root is $127\cdot349\cdot1327$ and is prime to 3.
Its $v=403$ is $7\bmod12$. The Lean theorem requires odd $v$ and
$p=2\bmod3$, which suffice without the additional choice
$v=1\bmod4$ used to specify a single progression in §2.

Run with Lean 4.36.0, the pinned Mathlib and Python 3.12.16.

```sh
lake build Yamamura.Research.RoughSplitPeriod
python3 Yamamura/Research/check_rough_split_periods.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/rough-split.json
```

The Python check bounds (5) with rational arithmetic, tests six
levels at each of the two roots and checks the power identity for
all 117 allowed shifts in $[-60,60]$ on the indicated short congruences
with $5\le p\le30000$ and $v>1$. It checks 35,353 pairs and finds
5,390 negative pairs with squarefree split $v$ supported on primes
at least 5. Both quartic signs occur for $-3$. It also checks all
odd $v\le10000$ supported on primes $1\bmod3$ at the three smaller
2-parts. Of the eligible primes, 271 have squarefree $v$ and 17
have a repeated prime factor. The finite tests do not certify any
asymptotic threshold.
