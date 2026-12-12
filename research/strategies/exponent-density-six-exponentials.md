# Uniform density one on fixed exponential-polynomial families

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7640053791), mathematical research, exploration node `target`. Paper proof candidate with [Lean algebra](../../Yamamura/Research/ExponentDensity.lean). This combines the reciprocal sign of [#51](https://github.com/porarrirr/yamamura-conjecture/pull/51), the family of [#108](https://github.com/porarrirr/yamamura-conjecture/pull/108) and the prime-order construction of [#580](https://github.com/porarrirr/yamamura-conjecture/pull/580). The time parameter here runs over **integers**. Continuous logarithmic averaging would miss a possible rational relation between a pair of phases and 1.

## Result

Fix a nonempty finite set $S$ of odd primes and nonconstant integral polynomials $P_r\in\mathbb Z[T]$ with positive leading coefficients for $r\in S$. Write
$$
 N(t)=\prod_{r\in S}r^{P_r(t)},\qquad D_n=\operatorname{disc}\left(1+\sum_{j=1}^n X^j/j\right).
$$
All the discriminants are nonzero. For $M$ the largest power of two at most $n$, $MF_n$ reduces to $X^M$ modulo 2, coprime to $G_n=F_n'$ since $G_n(0)=1$. Hence the normalized resultant is odd.

Use $t\in\mathbb N$ and discard the finite initial segment before all exponents are nonnegative and $N>1$. This includes products of arbitrary odd fixed bases to eventually nonnegative polynomial powers, after collecting prime exponents and absorbing constants into the multipliers below.

Fix $s\ge1$ and $0<\rho<1$. Allow **arbitrary positive odd multipliers** $c_1<\cdots<c_s$ with $c_s/c_1\le2-\rho$ and $c_{i+1}/c_i\ge1+\rho$. Write $[x]$ for the rational squareclass of $x\ne0$. **For every fixed $d\ge0$,**
$$
 \lim_{H\to\infty}\sup_{u\ge0,\ (c_i),\ \dim V\le d}
 \frac1H\#\left\{u<t\le u+H\ \middle|
 \big([D_{c_iN(t)}]\bmod V\big)_{i=1}^s\ \text{is linearly dependent}\right\}=0 ,
$$
where $V$ ranges over binary subspaces of $\mathbb Q^\times/\mathbb Q^{\times 2}$. In particular the multipliers and subspace can be chosen **after** seeing the interval. The ratio condition is automatic for one multiplier.

* For any fixed odd $b>1$ the exponents $k$ with $D_{c b^{2k}}$ square have upper Banach density zero **uniformly in all odd $c\ge1$**. Thus there is a bound depending only on $b$ on the length of a geometric progression of square-discriminant exceptions with ratio $b^2$, regardless of its initial term. This holds also on any fixed arithmetic progression and for polynomial exponents such as $k=t^2$. It includes mixed examples such as $3^{2t^2}5^{2t}$.
* In fact each nonempty product of the discriminants differs from any prescribed rational squareclass at arbitrarily many distinct local tests, in the following precise sense. For fixed $K$ and $\epsilon>0$, a **finite** set of primes, avoiding any preassigned finite set, suffices to give at least $K$ local mismatches for all but an $\epsilon$ fraction in every sufficiently long interval, uniformly in the prescribed class and multipliers. One can require this simultaneously for all such products and all classes in $V$ within the same bound. The exceptional indices may depend on $V$.
* For $b^{2k}$ the same relative density conclusion holds within the strict third dyadic quarter. The fractional parts of $2k\log_2 b$ are uniformly distributed in long intervals, and the specified quarter has positive logarithmic length. This also follows for $c_iN(t)$ individually from the polynomial phase below.

The natural-density version also holds with the parameter restricted to primes (§5). For a single sequence the assertion improves a positive-density, bounded-gap family of witnesses to a uniform density-one conclusion. An estimate in terms of the largest **degree** alone, such as #688, can be vacuous on these sparse sequences. The argument gives no effective threshold in $H$ and leaves individual exceptions possible.

## 1. Two local alternatives uniform in the multipliers

Fix a nonempty subset $I$ of indices and put $c=\max_{i\in I} c_i$. Recall
$$
 c_s/c_1\le 2-\rho,\qquad c_{i+1}/c_i\ge1+\rho .
$$
The constants below are independent of the multipliers subject to these bounds. Take a sufficiently large prime $p$ outside $S$ with $p\equiv3\pmod4$ and $-2$ of odd prime order $\ell\notin S$ modulo $p$. In particular **both $p$ and $\ell$ are allowed to divide any of the multipliers**. Put $y=cN(t)/p^e$, where $e=\lfloor\log_p(cN(t))\rfloor$. For fixed $p$ we can assume $e\ge2+\max_i v_p(c_i)$ by discarding a bounded initial interval independent of the multipliers, since $c_s<2c$ and $N(t)$ grows.

Use either $2-\rho/2<y<2$ (all degrees in $I$ in the first band), or $2<y<2+\rho$ (largest in the second band, all others in the first). Indeed $c_i/c\ge1/(2-\rho)$ and for $c_i<c$ we have $c_i/c\le1/(1+\rho)$.

For odd $n$ in these bands put $G_n=1+\cdots+X^{n-1}$. The derivative and the monic resultant give
$$
 p^{e(n-1)}D_n=(-1)^{(n-1)/2} n\operatorname{Res}(G_n,p^e F_n).
$$
Modulo $p$ the second input is $X^{p^e}$ in the first band and $(X+X^2/2)^{p^e}$ in the second. The respective resultant residues are 1 and $2^{1-n}(1+2^n)/3$ by evaluation at $0,-2$ and Frobenius. This uses no separability modulo $p$. Write $a_i=v_p(c_i)$, $n_i=c_iN(t)$ and $A$ for a target rational squareclass representative.

### Regular alternative, $\ell\nmid c$

Use the second interval for $y$. The element $x=(-2)^{cN(t)}$ has order $\ell$ and all resultant residues are nonzero. The character of the unit part of the whole product is
$$
 S_p(t)=\left(\prod_{i\in I}\chi_p((-1)^{(n_i-1)/2}(c_i/p^{a_i})N(t))\right)
 \chi_p(3(1-x)),
$$
where $\chi_p$ is the Legendre symbol. The normalizing powers are squares. The first factor depends only on $t\bmod2$. A mismatch with the prescribed unit character $\epsilon_p$ of $A$ suffices regardless of its valuation. This formula defines a periodic sign on all parameters by taking exponents modulo the relevant periods. We use its arithmetic implication only in the specified band.

### Singular alternative, $\ell\mid c$

We can now choose a **valuation** mismatch at will. In the first interval the product valuation has parity $\sum_{i\in I}a_i$. In the second interval it has the opposite parity on a subset of uniformly positive logarithmic length. Here is the digit argument, related to [#40](https://github.com/porarrirr/yamamura-conjecture/pull/40) and [#134](https://github.com/porarrirr/yamamura-conjecture/pull/134).

Write $n=cN(t)=p^a d$ with $p\nmid d$, so $\ell\mid d$. The roots of $X^n-1$ in characteristic zero have the form $\eta\xi$ with $\eta^d=1$, $\xi^{p^a}=1$. Modulo the maximal ideal all $\xi$ reduce to 1, and the only singular fiber has $\eta=z$, the Teichmüller lift of $-2$. None of these $p^a$ roots is the root 1 excluded from $G_n$. In $p^e F_n(z\xi)$ modulo $p^2$ only indices divisible by $p^{e-1}$ survive, and the constant term vanishes. Since $e-1\ge a$ and $z^p=z$, the common value modulo $p^2$ is
$$
 U_j=\sum_{h=1}^{2p+j}\frac{p z^h}{h},\qquad j=\lfloor p(y-2)\rfloor .
$$
All terms are integral and $U_j\equiv0\pmod p$. For consecutive digits the difference $U_{j+1}-U_j=p z^{2p+j+1}/(2p+j+1)$ has valuation one. Thus at least $\lfloor\lfloor\rho p\rfloor/2\rfloor$ of the full digit intervals $j=0,\ldots,\lfloor\rho p\rfloor-1$ give valuation exactly one at every root in that fiber. All other roots give units. The resultant therefore has valuation **exactly $p^a$**, an odd number, on these intervals. Endpoints may be omitted.

For sufficiently large $p$ the good digits have total $dy/y$ measure at least $\rho/12$ since there are at least $\rho p/4$ of them and $y<3$. The first interval has measure at least $\rho/4$. Choose whichever alternative disagrees with $v_p(A)\bmod 2$. The mismatch on that set requires no periodic sign condition.

### A common weight

In both cases choose a subset of the qualifying phase interval(s) of length exactly
$$
 w_p=\frac{\rho}{12\log p}
$$
in the coordinate $\{\log_p(cN(t))\}$. This is possible also in the regular case since $\int_2^{2+\rho}dy/y\ge\rho/3$. Trim intervals deterministically from the right if necessary. For each fixed prime the phase sets come from a finite list independent of the multipliers and target. Let $I_p$ be the mismatch indicator $1_{S_p\ne\epsilon_p}$ in the regular case and identically 1 in the singular case. A phase hit with $I_p=1$ now guarantees local disagreement.

## 2. The arithmetic signs

Partition the parameter by the first nonzero binary digit among the derivatives. More precisely, for $s_0=\min_r v_2(P'_r(t))$ finite, a class modulo $2^{s_0+1}$ containing $t$ fixes $s_0$ and the odd squarefree integer
$$
 a=\prod_{r:\ P'_r(t)/2^{s_0}\ \mathrm{odd}} r >1 .
$$
Use $v_2(0)=+\infty$. For any desired loss in density we can retain finitely many such classes. Indeed, as $J\to\infty$ the fraction of residues with $2^J$ dividing every derivative tends to zero. The nested cylinder sets in $\mathbb Z_2$ decrease to a finite set of common roots, since at least one derivative is a nonzero polynomial. Their normalized measures tend to zero by continuity from above. For fixed $J$ the same limiting proportion holds uniformly over integer intervals by periodicity.

Fix one retained class. For each integer $v\ge2s_0+2$ take auxiliary primes $\ell$ satisfying
$$
 v_2(\ell-1)=v,\qquad (a/\ell)=-1.
$$
These include a full reduced progression. Impose $\ell\equiv1+2^v\pmod{2^{v+1}}$ and choose one nonsquare and the remaining square residues at the primes of $a$, using quadratic reciprocity. Delete finitely many primes including $S$. No prime is deleted on account of a multiplier. The sum of $1/\ell$ diverges by [Dirichlet's theorem in reciprocal-sum form](https://mathdept.byu.edu/~nick/ucla/205a/205a-notes.pdf#page=50).

Choose $p=p_\ell\equiv3\pmod4$ dividing $(2^\ell+1)/3$, possible since the latter is 3 modulo 4. For $\ell\ge5$ this integer is prime to 3 by LTE, so $-2$ has exact order $\ell$ modulo $p$. All $p$ are distinct, and any fixed exclusions cost finitely many $\ell$. In the regular case the element $x=(-2)^{cN(t)}$ has odd order $\ell$ and is a nonidentity square. In particular all the character values are signs. The last sign reverses on replacing $x$ by $x^{-1}$ since $1-x^{-1}=-x^{-1}(1-x)$ and $\chi_p(-1)=-1$.

Take any finite selection of these auxiliary primes at possibly different levels $v$. Write $L$ for the lcm of the odd parts of $\ell-1$ in the selection. At level $v$ translate by
$$
 h=2^{v-1-s_0}L .
$$
This even shift preserves the retained class. For any selected $\ell'$ at level $v'\le v$, $\ell'-1\mid h^2$ since $2(v-1-s_0)\ge v$. Thus Taylor expansion over the integers gives
$$
 \frac{N(t+h)}{N(t)}\equiv
 \left(\prod_r r^{P'_r(t)/2^{s_0}}\right)^{2^{v-1}L}\pmod{\ell'}.
$$
Negative powers denote field inverses. The base has character $(a/\ell')=-1$. At level $v$ the exponent is an odd multiple of $(\ell'-1)/2$, giving $-1$. At all lower levels it is a multiple of $\ell'-1$, giving $+1$.

Consequently the translation flips **all regular** $S_p$ at level $v$ and preserves all signs at lower levels. On the retained class, averaged over a common period (a multiple of $2^{s_0+1}$ and all $\ell-1$), each regular mismatch indicator has mean $1/2$ and each singular one has mean 1. Indicators at distinct levels have zero covariance: translate at the larger level to negate the product of the centered indicators. A centered singular indicator vanishes. No decorrelation within a level is required.

## 3. At most one dependent partner for each phase

Let $d_0=\max_r\deg P_r$ and let $\log b$ be the leading coefficient of the real polynomial $\log(cN(t))$, so $b>1$ is an integer supported on $S$. Write $\theta_p=\log b/\log p$. Each is irrational. Call $p,r$ dependent if $1,\theta_p,\theta_r$ are rationally dependent, equivalently $\theta_r=A_r\theta_p+B_r$ for rationals $A_r\ne0,B_r$.

**Each $p$ has at most one distinct dependent partner.** Otherwise take $y$ successively equal to $\log p,\log r,\log s$ for three distinct primes in this class. With $x=\theta_p$, for each we have
$$
 xy=(\log b-B_y y)/A_y,
$$
using $(A_y,B_y)=(1,0)$ for $p$. Thus all six exponentials formed from $(1,x)$ and the three logarithms are algebraic. The pair is rationally independent, and so is the triple by unique factorization. This contradicts the [six exponentials theorem](https://mathworld.wolfram.com/SixExponentialsTheorem.html). We need no decision about individual pairs and no four exponentials conjecture.

For each residue modulo the common period from §2 the phases have uniform marginals, and nondependent pairs are jointly uniform on the two-torus. Indeed the leading coefficient of any nonzero integer combination is an irrational number times a nonzero integer power of the period. Apply the Weyl criterion on that progression. These limits hold uniformly in the starting point. For clarity, the polynomial exponential sum estimate for a fixed irrational leading coefficient is uniform in all lower coefficients: for degree one use the geometric sum, and in higher degree apply van der Corput with fixed cutoff, then the induction hypothesis to each positive difference, whose leading coefficient is the old one times the degree and the shift. Finally let the cutoff grow. Translating an interval changes only the lower coefficients. Approximation from inside and outside by continuous functions handles interval boundaries. The constant term includes $\log_p c$, so uniformity in lower coefficients also gives uniformity in the unbounded multipliers. See also [Weyl equidistribution for polynomial sequences](https://www.epfl.ch/labs/pde/wp-content/uploads/2020/03/Lecture2.1.pdf).

## 4. Two finite variance estimates

At every level $v$, $p_\ell\le 2^\ell$ implies $\sum w_p=\infty$ by §2. Choose $J$ different levels and at each a finite selection with total weight $W_v$ in $[1,5/4]$, possible since $0<w_p<1/4$. This choice precedes the limit in interval length.

On an interval in the retained class, let $X$ count the selected primes where both the band and the mismatch occur. Set $M=\sum_p w_p I_p$, a periodic function. Use uniform probability on the indices in the class in this interval. Given any fixed residue of the common period compatible with that class, the $I_p$ are fixed. By §3 the conditional first moment of $X$ tends to $M$, and
$$
 \mathbb E[(X-M)^2\mid\text{residue}]\le 2M+o(1).
$$
Indeed individual centered band indicators have limiting second moment $w_p(1-w_p)\le w_p$. Cross terms tend to zero except on disjoint dependent pairs. For each such pair use $2ab\le a^2+b^2$ on the two centered contributions. Every individual term is charged at most once extra.

Averaging over a common period gives $\mu=\mathbb E_{\rm per}M\in[J/2,5J/4]$. The variance of $M$ over the period is at most $\sum_v W_v^2/4\le25J/64$: different levels are uncorrelated by §2 and each centered level is bounded by $W_v/2$. The mixed term between $X-M$ and $M-\mu$ tends to zero by the conditional first moment. Consequently
$$
 \limsup_{H\to\infty}\sup_u\mathbb E[(X-\mu)^2]\le 3J .
$$
For $J\ge4K$ the proportion with $X<K$ has uniform limsup at most $48/J$. Here $2(5/4)+25/64<3$. All errors are uniform in the prescribed signs, multipliers and target since the bank is finite, each prime uses finitely many periodic masks and phase sets, and the phase estimates are uniform in the additive offsets. In particular it is immaterial that different intervals might use different target classes.

First discard derivative classes of arbitrarily small total density. On each remaining class take $J$ sufficiently large and use the union of the finitely many banks. Enlarging the bank can only increase the witness count. This proves the local assertion for one product and one assignment. A binary space of dimension at most $d$ has at most $2^d$ target classes. The union bound over these and the $2^s-1$ nonempty products gives the result, since a rational squareclass equality would have no mismatches. No step requires assigning independent random signs to primes.

## 5. Prime parameters

The same conclusions, with **relative natural density among primes** replacing uniform interval density, hold when $t$ is restricted to primes. In particular for any fixed odd $b>1$, the exceptional prime exponents $p$ for $n=b^{2p}$ have relative prime density zero. This does not follow from the ordinary density statement alone.

Here are the changes. In the derivative partition use normalized measure on the odd 2-adic integers. The measure of the discarded set still tends to zero. For a fixed common period $M_0$, primes dividing $M_0$ can be discarded. The [prime number theorem in arithmetic progressions](https://kskedlaya.org/ant/chap-primes-in-ap.html) gives uniform weights on reduced residues modulo $M_0$. Take $M_0$ to be the lcm of $2^{s_0+1}$ and all selected $\ell-1$. Each translating step in §2 is divisible by every prime divisor of $M_0$, so the permutation preserves the reduced residues and the retained derivative class. Both exact covariance cancellations still hold.

For phase averages on this reduced residue class apply [Rhin's theorem, as stated after Theorem 1.5 of Bergelson–Kolesnik–Son](https://people.math.osu.edu/bergelson.1/BKS_Subpols.pdf#page=3). To select one residue, expand its indicator in additive characters modulo $M_0$. Each nontrivial Weyl test then has an added rational linear term, leaving the irrational leading coefficient irrational even in degree one. The resulting phase averages and pair averages along primes suffice for the same finite second moment, with the limit now over $t\le T$ prime. The multiplier affects the exponential sum only by a constant of absolute value one. No uniformity over translated prime intervals is used.

## 6. Two consequences of uniformity

For fixed $b>1$ odd, even if the initial odd integer $c$ varies, the binary rank of the $H$ rational classes $[D_{cb^{2t}}]$, $1\le t\le H$, tends uniformly to infinity. Otherwise choose $V$ to be their span along a bounded-rank subsequence. More generally for any fixed $d$, after omitting **any** $d$ rational primes and the sign, the remaining prime valuation parities of the $s$ discriminants are independent at almost every index, uniformly over that choice for the interval. Take $V$ spanned by $-1$ and those primes. Rank $s$ entails at least $s$ distinct remaining primes with independent rational rows.

Let $F_j$ be any sequence of finite nonempty sets of odd integers greater than one with $|9F_j\mathbin{\triangle} F_j|=o(|F_j|)$. Then the fraction of square-discriminant degrees in $F_j$ tends to zero. Indeed write $f(n)$ for the exception indicator. For any fixed $H$, the average of $f(n)$ over $F_j$ differs by $o(1)$ from the average there of $H^{-1}\sum_{t=1}^H f(9^t n)$ by the triangle inequality for symmetric differences. The latter is uniformly small for large $H$ by the singleton result with $b=3$. Take $j\to\infty$ first. This also applies to multiplicatively Følner sequences of odd degrees.

## Scope of verification and remaining question

The [Lean module](../../Yamamura/Research/ExponentDensity.lean) checks the polynomial shift remainder, Euler sign change, phase rearrangement, cancellation by a permutation, finite orthogonal second moment and numerical tail inequality. The discriminant reduction, choice of primes, transcendence and equidistribution arguments and passage to density are paper mathematics. No enumeration of degrees enters the proof.

An independent [local arithmetic check](../../Yamamura/Research/check_exponent_density.py) uses Python 3.12.11 and python-flint 0.9.0. It compares the resultant reductions of §1 at $p=11$, $\ell=5$, $e=2$ for all 121 odd degrees $121\le n<363$. There are twelve singular second-band inputs. At $n=275$ the resultant of $G_n$ and $11^2F_n$ over $\mathbb Z_{11}$ has valuation 11 and divided residue 7. This checks a ramified fiber with $e-1=a$, sufficient for the digit calculation. When a digit vanishes the check only detects valuation strictly above the fiber size.

```sh
uv run --no-project --python 3.12 --with python-flint==0.9.0 python Yamamura/Research/check_exponent_density.py
lake build Yamamura.Research.ExponentDensity
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/imports.json
```

For a prescribed $k$, the argument permits failure of every selected test at that point. The common period grows with the requested error and the proof takes an interval limit for each finite bank. A pointwise theorem still needs to prevent an isolated simultaneous failure. The fixed Galois statement remains open.
