# Isolating one fourth-band prime in a large family of tests

Mathematical research for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
[Lean](../../Yamamura/Research/IsolatedFourth.lean) ·
[Finite checks](../../Yamamura/Research/check_isolated_fourth.py).

Let $n=m^2$ for an odd positive integer $m$, and write
$$
 L_n=\operatorname{lcm}(1,\ldots,n),\quad A_n=L_n(1+\sum_{i=1}^n X^i/i),
 \quad R_c=\operatorname{Res}(\Phi_c,A_n),\qquad V_s=\prod_{1<c\mid s}R_c
 \quad(s\mid n).
$$
Use the constants
$$
 D=3^{16},\quad P=2D+1=86,093,443,\quad Q=4D/3+1=57,395,629,
 \quad T=922,180,993,\quad N=5P-1=430,467,214.
$$
The letters $P,Q,T$ denote primes. For an odd prime $r\le n$ write
$b_r(n)=\lfloor n/r^e\rfloor$ with $r^e\le n<r^{e+1}$.
A sign means the Legendre symbol of a nonzero residue. At 2 we only
claim reduction to 1 modulo 2.

## 1. Claim and scope

Fix **any finite** prime cutoff $Y\ge N$ and test all primes $r\le Y$
with $b_r(n)\le N-1=430,467,213$. Fix a list of positive exponents
$f_1,\ldots,f_s$. Consider roots $m=\prod_i l_i^{f_i}$, with distinct
odd primes $l_i$. First suppose $f_1=1$.

**Isolation.** A positive lower proportion of roots of this type, with
the proportion allowed to depend on $Y$ and the list, satisfy all of
the following.

* All $l_i>Y$ and $6\cdot2^k<n<7\cdot2^k$ for some $k$.
* For $r=P$, the leading digit is 4, the sign of $R_{l_1^2}$ is
  negative and every other $R_c$ for $1<c\mid n$ has positive sign.
* For every other tested $r$ all $R_c$ have positive sign. In fact
  **all** $r\le N$ are tested. Each $N<r\le Y$ has leading digit $N$.

In particular $P$ detects the actual discriminant by the
[conductor product identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean),
and **no** second-band test at a prime up to $Y$ detects it. This includes
prime roots and semiprime roots. At prime roots the negative sign is in
the upper conductor alone.

**Two independently controllable signs at a second prime.**
Keeping the signs at $P$ unchanged, one can prescribe either sign
independently on each of $R_{l_1}$ and $R_{l_1^2}$ at $Q$ in the
seventh band. The other signs stay positive away from the indicated
locations. In particular both can be negative while the sign of $V_n$
at $Q$ stays positive. Section 5 gives twelve profiles in total.

**General exponents.** If some $f_i$ is not divisible by $3^{15}$,
the claim for the **full product** survives: its only negative sign
among the tested primes can be placed at $P$. This assertion does not
specify individual conductors. It again holds for a positive lower
proportion within the type.

These are paper candidates using exact finite checks. The starting
point is the single-prime construction for 47 and leading digits through
222 in [#953, §3](https://github.com/porarrirr/yamamura-conjecture/blob/9fff63e104ff50bade2280020fcdaabda796f7ed/research/strategies/all-band-conductor.md).
See also the periodic constraints in
[#956](https://github.com/porarrirr/yamamura-conjecture/pull/956)
and the split fourth band of
[#990](https://github.com/porarrirr/yamamura-conjecture/pull/990).
The new step is to remove unnecessary degrees from the congruence
modulus. The remaining conflict in the seventh band is controlled by
a second modulus $T$ with only one additional exceptional prime.
No unmerged Lean module is imported.

The cutoff $Y$ is fixed **before** choosing the roots. The theorem
does not force a root to escape the infinitely many possible choices
of cutoff simultaneously. It provides no example certified to lie in
the residual set of [OddSquareReduction](../../Yamamura/Research/OddSquareReduction.lean).

## 2. Simultaneous leading digits

For each prime $r\le Y$, put $b_r=b_r(N)$ if $r\le N$ and $b_r=N$
otherwise. There are arbitrarily large positive integers $h$ with bounded
gaps (depending on $Y$) and integers $e_r\ge1$ satisfying
$$
 |h\log 2-e_r\log r|<1/(16(N+1))\qquad (r\le Y).                  \tag{1}
$$
For completeness, take the vector $\alpha=(\log 2/\log r)_{r\le Y}$
in the finite torus and the open symmetric box $U$ about zero with
coordinate radii $1/(16(N+1)\log r)$. The closure of its integer orbit
is compact and covered by translates $j\alpha+U$ for $j\in\mathbf Z$.
A finite subcover gives a constant $C$ so that every integer $H$
has $|h-H|\le C$ with $h\alpha\in U$. For large $H$ all $e_r$ are
positive. This uses no linear independence assumption on the logarithms.

For such $h$ choose
$$
             (N+1/4)2^h < n < (N+3/4)2^h .                        \tag{2}
$$
Then $N<n/r^{e_r}<N+1$ by (1) and $|e^u-1|\le2|u|$ for
$|u|\le1/2$. Taking the further base-$r$ digits of $N$ gives exactly
$b_r(n)=b_r$. The endpoints in (2) lie strictly inside the required
third quarter since $6\cdot2^{26}<N<N+1<7\cdot2^{26}$.

## 3. Checking only the degrees that can occur

For $r\le N$ let $b=b_r$ and put
$$
 f_r=b\sum_{j=1}^b X^{j-1}/j\in\mathbf F_r[X],\qquad
 G_s=1+X+\cdots+X^{s-1}.
$$
Here $b<r$ and $f_r$ is monic of degree $b-1$. For $s\mid n$, the sign
of $V_s$ is the sign of $\operatorname{Res}(f_r,G_s)$ whenever nonzero.
Indeed, with $r^e\le n<r^{e+1}$, the terms of $A_n$ that survive are
precisely the multiples of $r^e$. They give a unit scalar times
$(X f_r)^{r^e}$. The scalar contributes a square since $s-1$ is even.
The monic polynomial $G_s$ allows a degree drop in the other argument.
Interchanging the resultant arguments gives no sign, $G_s(0)=1$,
and Frobenius fixes the residue. This calculation includes the
empty product $V_1=1$.

For a monic polynomial $f$ over $\mathbf F_r$ call a degree $j>0$
removable if for some $0<i<j$
$$
             \gcd(f,X^{r^j}-X)\mid X^{r^i}-X.                       \tag{3}
$$
Then no irreducible factor of $f$ has degree $j$, since the degree of
such a factor would have to divide $i$. For every other $1\le j\le\deg f$
require $r^j-1\mid s-1$. Each nonzero root $x$ of $f$ has $x^s=x$ by
its minimal polynomial degree. The same holds at zero for $s\ge1$.
If $s=1$ in $\mathbf F_r$ whenever $f(1)=0$, then $G_s(x)=1$ at every
root, with multiplicity immaterial, and $\operatorname{Res}(f,G_s)=1$.
These implications are the Lean chain `no_factor`, `fixed_root`,
`resultant_one` over an arbitrary finite field.

The key congruence modulus $M$ is the lcm of the primes $r\le N$
and the numbers $r^j-1$ for $1\le j<b_r$, with **all** powers of
3 and $T$ removed. It is fixed, independent of $Y$. The number itself
need not be formed. Suppose
$$
       s\equiv1\pmod M,\qquad s\equiv1\pmod{3^{15}}.               \tag{4}
$$
Then $s\equiv1\bmod r$ for all $r\le N$ as $T>N$. The only periods
$r^j-1$ for which (4) might not suffice have $D\mid r^j-1$ or
$T\mid r^j-1$. We next account for every such degree.

## 4. Exhausting the exceptions

For $D$, omit $r=3$ and write $r=c\,3^v+\epsilon$, $\epsilon=\pm1$,
$v\ge1$, $3\nmid c$. Lifting the exponent gives
$$
 t=\operatorname{ord}_D(r)=\delta 3^{\max(0,16-v)},\qquad
 \delta=1\text{ for } \epsilon=1,\quad \delta=2\text{ otherwise}.
$$
If $t<b_r$ then $rt<N$ since $r\le N$. As
$r\ge(2/3)c3^v$ and $t\ge D/3^v$, we need only $c<16$ and
$v\le18$. The program checks all such pairs and both signs by trial
division and modular powers.

For $T$ use $T-1=384\cdot2,401,513$ with the second factor prime.
Since $b_r\le\sqrt N$ for $r\le N$, an order below $b_r$ must divide
384. The powers of $177,195,039$ exhaust the 384 roots of unity
modulo $T$, by direct order verification. The only candidates are
$Q$ of order 3 and $1,537,751$ of order 24.

| Prime $r$ | $b_r$ | Order below $b_r$ | Modulus | Number of degrees checked by (3) |
| ---: | ---: | ---: | :--- | ---: |
| 39,367 | 10,934 | 2,187 | $D$ | 4 |
| 52,489 | 8,201 | 6,561 | $D$ | 1 |
| 472,393 | 911 | 729 | $D$ | 1 |
| 1,062,881 | 405 | 162 | $D$ | 2 |
| 1,537,751 | 279 | 24 | $T$ | 11 |
| 19,131,877 | 22 | 9 | $D$ | 2 |
| 57,395,627 | 7 | 6 | $D$ | 1 |
| $Q=57,395,629$ | 7 | 3 | $D,T$ | see §5 |
| $P=86,093,443$ | 4 | 1 | $D$ | see §5 |

For each of the first seven rows, test all $j$ divisible by the displayed
order with $1\le j<b_r$. Use $i=j/2$ for orders 6 and 24 and $i=j/3$
for the rest. All 22 divisibilities (3) hold. For example at 39,367
all four gcds have degree 6 even though the largest tested $j$ is
8,748. To avoid constructing huge powers, compute $X^{r^j}\bmod f_r$
by modular composition of Frobenius iterates. Therefore for every
$r\le N$ except $P,Q$, (4) suffices to make $\operatorname{Res}(f_r,G_s)=1$.

## 5. Controlling two primes

Specify a class for $l_1$ by
$$
 l_1\equiv1\bmod M,\qquad l_1\equiv1+uD/3\bmod D,\qquad
 l_1\equiv w\bmod T,\qquad u=0,1,2.                                \tag{5}
$$
Require $l_i\equiv1\bmod MDT$ for $i>1$. The moduli in (5) are
pairwise coprime, and the chosen classes are units. When $f_1=1$,
every $s\mid n$ satisfies (4). Its residue modulo $MDT$ is that of
$l_1^e$ for $e=v_{l_1}(s)=0,1,2$.

In the following table each pair is the sign of $V_{l_1}$ followed
by that of $V_{l_1^2}$. The four numerical columns give $w$ for
the desired pair at $Q$.

| $u$ | Pair at $P$ | $Q$ gives $++$ | $Q$ gives $+-$ | $Q$ gives $-+$ | $Q$ gives $--$ |
| ---: | :---: | ---: | ---: | ---: | ---: |
| 0 | $++$ | 1 | 4 | 8 | 12 |
| 1 | $+-$ | 2 | 3 | 1 | 5 |
| 2 | $-+$ | 7 | 1 | 2 | 8 |

To verify the entries take $k=1$ at $P$ and $k=3$ at $Q$. Direct
modular powers verify $f_r\mid X^{r^k}-X$ and $f_r(1)\ne0$ in
both cases. Here $P-1=2D$ and $Q^3-1=DTC$ with $\gcd(C,DT)=1$.
Thus $C\mid M$. At each prime evaluate
$$
 \frac{\operatorname{Res}(f_r,X^{s}-1)}
      {\operatorname{Res}(f_r,X-1)}
$$
by reducing $s$ modulo $r^k-1$ and the polynomial modulo $f_r$.
Monicity makes this valid even if the remainder has lower degree.
At $u=1,w=2$ the two values at $P$ are $39,274,658$ and $11,279,191$.
Those at $Q$ are $9,791,530$ and $49,831,753$. The four signs are
$+,-,+,+$ respectively. The test also verifies nonvanishing in all
twelve choices. For $e=0$ the value is 1.

Write the two cumulative signs as $(a,b)$. At either exceptional prime
the signs on $R_{l_1}$ and $R_{l_1^2}$ are then $(a,ab)$, with positive
sign everywhere else. Indeed these signs reproduce the prescribed
products for every $s\mid n$, since the cumulative sign depends only
on $e$. The signs are unique by induction over divisors in increasing
order. The sign pairs at $Q$ can therefore be assigned freely without
changing the pair at $P$. The claimed isolation uses $u=1,w=2$.
Taking $u=1,w=1$ instead gives the same isolation of the full product
and **both** negative conductor signs at $Q$.

For the general exponent claim, arrange for $m$ itself to have the
residues (5) with $u=w=1$. To do this choose $i$ with $3^{15}\nmid f_i$.
The unit 4 has order $3^{15}$ modulo $D$ and
$4^{3^{14}}\equiv1+3^{15}\bmod D$ by the binomial theorem. The congruence
$f_i a\equiv3^{14}\bmod3^{15}$ is solvable. Take $l_i\equiv4^a\bmod D$,
$l_i\equiv1\bmod MT$, and every other prime $1\bmod MDT$. Thus $s=n=m^2$
has exactly the residues used for the second entry at both primes.
Condition (4) for $s=n$ suffices at all the other primes. We have made
no requirement that (4) hold for every proper divisor in this version.

## 6. Size of the constructed sets

For fixed $Y$ and exponents, the classes of the individual primes are
fixed and coprime to the fixed modulus $MDT$. All restrictions on size
apart from $l_i>Y$ are now imposed by (2). We prove the claimed
**positive lower proportion** to make the quantifiers explicit.

Let $a=\min f_i$, let $v$ be its multiplicity, and relabel the primes
within this counting argument, retaining their prescribed classes.
Write $X$ for the upper bound on $m$. By bounded gaps in §2 we can
choose an admissible (2) whose root interval has upper endpoint at
most $X$ and lower endpoint at least $c_Y X$ for a constant $c_Y>0$.
Its endpoint ratio is a fixed number larger than one. For all
$f_i>a$, fix distinct primes in their assigned classes above $Y$.
Write $R$ for their contribution to $m$. For the $v$ remaining primes
we now need the product in an interval with the same fixed relative
width after taking $a$-th roots, at scale $Z=X^{1/a}$ up to constants.

Choose $v-1$ of these primes, distinct and avoiding the fixed ones,
above $Y$ and below $Z^{1/(3v)}$. For their product $W$ the final
prime lies in a fixed-ratio interval of scale $Z/W\gg Z^{2/3}$.
The [prime number theorem in fixed arithmetic progressions, §5.4](https://kskedlaya.org/ant/chapter-5.html)
gives $\gg Z/(W\log Z)$ choices, uniformly since the lower endpoints
tend to infinity. The last prime automatically avoids the preceding
ones for large $X$. By partial summation, the reciprocal prime sum
in each prescribed progression up to $Z^{1/(3v)}$ is
$\gg\log\log Z$. Excluding any bounded number of earlier choices
costs $O(1)$ in each sum. Allowing for bounded multiplicity of the
labelling, we obtain
$$
 \gg_{Y,\mathbf f} X^{1/a}
 \frac{(\log\log X)^{v-1}}{\log X}                                  \tag{6}
$$
distinct roots. For $v=1$ the empty product is 1.

For the matching upper bound over all roots of this type, the number
of products of $v$ primes up to $U$ is
$O_v(U(\log\log U)^{v-1}/\log U)$ for large $U$. Indeed products up
to $\sqrt U$ cost $O_v(\sqrt U)$, and otherwise a largest prime is
at least $U^{1/(2v)}$. Count that prime last using the ordinary prime
number theorem and sum the other reciprocals. For the contribution
$R$ from the larger exponents, $\sum_R R^{-1/a}$ converges even with
ordered multiplicity. On $R\le\sqrt X$ apply the bound with
$U=(X/R)^{1/a}$. On $R>\sqrt X$ use $O_v(U)$ and
$\sum_R R^{-(1/a-\delta)}<\infty$ for sufficiently small fixed
$\delta>0$ to save $X^{-\delta/2}$. This proves the matching bound.
The constants need not be uniform in $Y$. In particular (6) cannot
be used to pass to an infinite set of simultaneous tests.

## 7. Evidence and next obstruction

From the repository root with Lean/Mathlib 4.36.0, CPython 3.12.16 and
python-flint 0.9.0:

~~~sh
lake exe cache get
lake build Yamamura.Research.IsolatedFourth
python3 Yamamura/Research/check_isolated_fourth.py --factor
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/isolated.json
~~~

The main check uses modular composition and gcds. The optional
`--factor` also factors each of the seven polynomials, reconstructs
it and tests the factor degrees directly. The complete run took 155.16 s and 58,744 KiB peak RSS. The proof of the skipped
degrees uses only (3). The Lean module built in 2.47 s at 1,224,120 KiB
peak RSS with four direct and 3,764 transitive imports.
The three formal graph nodes are `isolated-skip`, `isolated-period`
and `isolated-resultant`. The specific arithmetic checks
(`isolated-checks`) and the isolation and counting argument
(`isolated-fourth`) remain outside Lean.

A root in the constructed family can have a second-band witness above
$Y$. Conversely a prescribed residual root has no reason to satisfy
(5). The individual non-square assertion on that remaining set is
still open.
