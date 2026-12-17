# Effective second-band detection on geometric progressions of odd roots

Paper candidate for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871),
`effective-odd-towers`. Logarithms are natural. Write
$D_n=\operatorname{disc}(1+\sum_{j=1}^n X^j/j)$.

## 1. Claim and scope

Fix any odd integer $b>1$. For every positive odd $c$ and every interval
$u<t\le u+H$ of integers with $u\ge0$, put $m_t=cb^t$. Then

$$
 \#\{t:D_{m_t^2}\text{ is a square in }\mathbb Q\}
   \ll_b H/\log\log\log H.                                           \tag{1}
$$

The implied constant and the starting point are effectively computable.
The same bound holds for failure of the symmetric-group conclusion by
[`galois_iff`](../../Yamamura/Research/OddSquareGalois.lean).
If $c=1$ or $c$ is a prime power, **the number of**
[`Residual`](../../Yamamura/Research/OddSquareReduction.lean) **roots**
in this interval satisfies the same bound, uniformly in the prime and
exponent. For general $c$, a valuation argument outside the definition
of `Detects` is sometimes needed, so only (1) is asserted.

[The qualitative argument in #702](https://github.com/porarrirr/yamamura-conjecture/blob/213ce6f1c9b418bfcd0dec3cc670595412f10bf4/research/strategies/exponent-density-six-exponentials.md)
treats many additional sequences but gives no effective length bound.
We use its reciprocal sign and singular fibre. The new steps are a
finite separation estimate for the logarithmic frequencies, composite
orders to increase the mass at each level, and a cubic weight keeping
the needed periods small. A separate single-frequency estimate handles
the exceptional singular digits. The count [#962](https://github.com/porarrirr/yamamura-conjecture/pull/962)
in terms of the largest root can exceed $H$ on this sparse sequence.
The condition on prime divisors of $m^2-1$ in
[#946](https://github.com/porarrirr/yamamura-conjecture/pull/946) is
not used. We do not assume GRH.

## 2. Parameters and orders

Write $b=a^{2^j}$ with odd $a$ not a perfect square, and
$g=b^2$. Set
$$
 R=\lfloor\exp(\sqrt{\log\log H})\rfloor,\quad
 L=\log\log R,\quad v_0=j+2,\quad V=\lfloor\log_2 L\rfloor.
$$
Take $H$ sufficiently large in terms of $b$, so $L\sim(\log\log\log H)/2$
and $V\ge v_0$. For $v_0\le v\le V$ take the primes
$$
 (\log R)^4<r\le\sqrt R,\qquad v_2(r-1)=v,\qquad (a/r)=-1 .
$$
Their reciprocal sum is $\gg L/2^v$, uniformly in $v$.

Here are effective details for this last estimate. For
$\sigma_1=1+(\log R)^{-1/2}$, $\sigma_2=1+(\log R)^{-1/4}$ use the
nonnegative weights $r^{-\sigma_1}-r^{-\sigma_2}$. Express the indicator
by characters modulo $q=2^{v+1}a$ using $r\equiv1+2^v\pmod{2^{v+1}}$
and $(1-(r/a))/2$ by reciprocity. The coefficients have absolute
sum at most one and the principal coefficient is $2^{-v-1}$,
since $(\cdot/a)$ is nonprincipal. The principal weighted sum over
primes is $L/4+O_b(1)$ by the Euler product and the pole of zeta.
Each nonprincipal weighted prime sum is $o_b(1)$ uniformly. Indeed
partial summation gives $|L(s,\chi)|+|L'(s,\chi)|\ll q$ for real
$1\le s\le2$. For a nonreal character use
$$
 \zeta(s)^3 |L(s,\chi)|^4 |L(s,\chi^2)|\ge1\quad(s>1),
$$
by $3+4\cos x+\cos(2x)\ge0$ in the logarithms. At $s=1+q^{-12}$
this gives $|L(s,\chi)|\gg q^{-37/4}$, so the same lower bound
up to a constant holds on $[1,1+q^{-12}]$ for large $q$.
The real characters come from a fixed finite list modulo $8a$
since units congruent to 1 modulo 8 are squares modulo $2^{v+1}$.
For them and bounded $q$ use Dirichlet's nonvanishing at 1
([lecture notes, §19](https://www.mit.edu/~anser/files/18_785.pdf)).
Bounds for this finite list can be computed by summing the series
with tail $O(q/N)$ until separated from zero. Thus integrating
$L'/L$ from $\sigma_1$ to $\sigma_2$ costs $O_b(q^{11}(\log R)^{-1/4})$,
which tends to zero since $q\le 2aL$. Prime powers of exponent at
least two in the difference cost $O((\log R)^{-1/4})$ by absolute
convergence of the differentiated series. Discarding $r\le(\log R)^4$
costs $O((\log R)^{-1/4} L^2)$ by summing $(\sigma_2-\sigma_1)\log r/r$,
and $r>\sqrt R$ costs $o(1)$ by comparison with the integral of
$x^{-\sigma_1}$. This proves the claim even at the last level.

Form the orders $d=rs$ with $r<s$ from this level and $r\nmid s-1$.
Write $\mathcal D_v$ for this set and
$$
 M_v=\sum_{d\in\mathcal D_v}1/d\gg (L/2^v)^2.                           \tag{2}
$$
Indeed the diagonal costs $o(1)$ and for fixed $s$ the reciprocal sum
of excluded divisors $r$ is at most $\log_2 R/(\log R)^4$, times
at most $1+\log R$ after summing $1/s$.

For each $d$ choose any prime $p=p_d\equiv3\pmod4$ dividing
$$
 \Phi_{rs}(-2)=\frac{3(2^{rs}+1)}{(2^r+1)(2^s+1)}\equiv3\pmod4 .
$$
Then $-2$ has order exactly $d$ modulo $p$. In fact its order
divides $d$. Order 1 would give $p=3$, excluded by LTE since $3\nmid d$.
For order $r$, LTE in the displayed ratio forces $p=s$, which would
give $r\mid s-1$. For order $s$ it would force $p=r<s$.
Consequently all chosen $p$ are distinct, $d<p\le\exp(R)$, and they
are coprime to $b$ for large $H$.

## 3. The two local conclusions

Let $n=m_t^2=c^2g^t$, $e=\lfloor\log_p n\rfloor$, $y=n/p^e$.
We test $2\le y<3$. Discard $t\le4R$ once for all tests, ensuring
$e\ge v_p(n)+2$ since $\log p\le R$ and $p\nmid g$.
Define an arithmetic indicator on all $t$ by
$$
 I_d(t)=
 \begin{cases}
  1_{\chi_p(3(1-x))=-1},\quad x=(-2)^{c^2g^t}\bmod p,&d\nmid c,\\
  1,& d\mid c.
 \end{cases}
$$
In the regular case $d\nmid c$, $x\ne1$ since $d$ is squarefree
and coprime to $g$. As $n$ is odd, a phase hit with $I_d=1$
is a [second-band detection](../../Yamamura/Research/OddSquareCriterion.lean).
In particular every test is regular for $c=1$ or a prime power.

In the singular case $d\mid c$, we give the digit calculation for
completeness. Write $n=p^h n'$ with $p\nmid n'$ and
$G_n=1+X+\cdots+X^{n-1}$. The identity
$p^{e(n-1)}D_n=n\operatorname{Res}(G_n,p^e F_n)$ follows from
the derivative and $n\equiv1\pmod4$. At the nonidentity $n$-th roots
the reduction of $p^e F_n$ is $(X+X^2/2)^{p^e}$, vanishing only in
the fibre above $-2$. This fibre consists of $z\xi$ with $z$ the
Teichmüller lift of $-2$ and $\xi^{p^h}=1$, because $d\mid n'$.
At all these roots $p^e F_n$ is congruent modulo $p^2$ in the
valuation ring to
$$
 U_k=\sum_{i=1}^{2p+k} p z^i/i,\qquad k=\lfloor p(y-2)\rfloor .
$$
Only indices divisible by $p^{e-1}$ survive, and
$\xi^{p^{e-1}}=1$, $z^p=z$. All $U_k$ vanish modulo $p$.
If $U_k\not\equiv0\pmod{p^2}$, the resultant has valuation exactly
$p^h$, hence $D_n$ has odd valuation since $h$ and $n-1$ are even.

There are $O(p^{2/3})$ bad digits $0\le k<p$ where
$U_k\equiv0\pmod{p^2}$. For two such digits $k,k+u$ the difference
divided by $p z^{2p+k}$ gives
$\sum_{i=1}^u(-2)^i/(k+i)=0\pmod p$. On clearing denominators the
polynomial has degree at most $u-1$ and is nonzero by evaluation at
$-1$, so there are at most $u-1$ such pairs for each $1\le u<p$.
Among consecutive bad digits there are at most $p/J$ gaps above
$J=\lfloor p^{1/3}\rfloor$. Summing the other bounds proves the count.

## 4. Effective separation for three phases

We give the quantitative substitute for the use of six exponentials
in #702. Put
$$
 Q=(2R)^{1000(V+1)},\qquad \theta_p=\log g/\log p.
$$
Join two distinct chosen primes if for nonzero integers $h,k$ and
an integer $l$ all of absolute value at most $Q$,
$$
 |h\theta_p+k\theta_{p'}+l|<\exp(-Q^{500}).                            \tag{3}
$$
**Every vertex has degree at most one.** Here and below we take
$H$ sufficiently large in terms of $b$.

Suppose $p_1$ has neighbours $p_2,p_3$. Write $x=\theta_{p_1}$
and $y_i=\log p_i$. Multiplying the two relations by $y_2,y_3$
respectively and clearing the two nonzero coefficients of $x$
gives a common integer $1\le D\le Q^2$ and integers $A_i,B_i$ of
absolute value $\le Q^2$ with
$$
 |D x y_i-A_i\log g-B_i y_i|\le Q^2\exp(-Q^{500}).
$$
Take $A_1=D$, $B_1=0$. Set $N=Q^{30}$, $K=N^2$, $T=Q^{20}$.
Form the two lists of length $K$,
$$
 X_{a',h'}=a'+h'Dx\quad(0\le a',h'<N),\qquad
 Y_{\mathbf n}=\sum_{i=1}^3 n_i y_i\quad(0\le n_i<T).
$$
Each is distinct by unique factorization. Sort each increasingly.
Entries are nonnegative, $X\le Q^{34}$, $Y\le Q^{22}$.
Any two distinct $X$ are separated by $\exp(-Q^{36})$ or more:
after multiplying their difference by $y_1$ it is the logarithm
of a positive rational different from 1 with numerator and denominator
at most $\exp(O_b(Q^{32}R))$. The same bound holds for the
$Y$ by applying this argument directly to the products of $p_i$.

For the matrix $E=(\exp(XY))$,
$$
 \exp(-Q^{160})\le\det E\le\exp(-K^2).
$$
For the lower bound expand the exponential in its power series and
apply Cauchy–Binet to the finite truncations. All terms are nonnegative:
a generalized Vandermonde on increasing positive points and increasing
nonnegative powers has positive sign. Indeed its determinant cannot
vanish by Descartes' rule of signs, and at points $1,t,\ldots,t^{K-1}$
with $t>1$ the transpose is an ordinary Vandermonde. Allow zero by
continuity. The term of powers $0,\ldots,K-1$ is the product of the
two Vandermondes divided by $\prod_{i<K}i!$. The gaps above give
the stated bound. For the upper bound truncate at powers below $K/2$.
This part has rank at most $K/2$ and entries at most $\exp(Q^{56})$.
The remaining entries are at most $\exp(-K\log Q)$ by the factorial
bound since $XY\le Q^{56}=K/Q^4$. Expanding multilinearly in the
columns forces at least $K/2$ tails, giving the bound after allowing
$2^K K!$.

Now replace $Dxy_i$ in every entry's exponent by $A_i\log g+B_i y_i$.
The determinant changes by less than $\exp(-Q^{500}/2)$ by expansion
over permutations, since each exponent changes by
$O(Q^{52}\exp(-Q^{500}))$. The new matrix is rational, with entries
$$
 \prod_i p_i^{(a'+h' B_i)n_i}\ g^{h'\sum_i A_i n_i}.
$$
In each column a common denominator is at most $\exp(Q^{57})$,
by taking the largest necessary negative exponent at each base.
The determinant remains nonzero and is at least
$\exp(-K Q^{57})$ in magnitude. This contradicts its upper bound
$2\exp(-K^2)$. This proves the assertion.

## 5. Averaging the phases on progressions

Use $\mathbb E$ for the mean on the given interval of $H$ integers,
without the initial deletion. Define
$$
 u_p(t)=\{\log_p(c^2)+t\theta_p\},\qquad
 J_p=[\log_p2,\log_p3),\qquad
 Z_p(t)=1_{J_p}(u_p(t))/|J_p|.
$$
Thus $0\le Z_p\ll R$ and the circle mean of this function is 1.
Uniformly on each residue class modulo any $m\le R^{3V+3}$ in the
interval, we have
$$
 \mathbb E_m Z_p=1+O_b(R^{-12}),\qquad
 \mathbb E_m Z_pZ_{p'}=1+O_b(R^{-12})                                  \tag{4}
$$
for distinct **nonadjacent** primes in §4. Here $\mathbb E_m$ is
normalized by the length of that class. The choice of class is arbitrary.

To see this, for frequencies of absolute value $\le R^{80}$ in each
coordinate, not both zero, use the geometric sum in the class. For two
nonzero frequencies the distance of $m(h\theta_p+k\theta_{p'})$
from the nearest integer is at least $\exp(-Q^{500})$, by (3)
with the coefficients multiplied by $m$ and the nearest integer
subtracted. For one nonzero frequency, clear $\log p$ and use that
the rational $g^{mh}p^{-l}\ne 1$ has logarithm bounded away from
zero by $\exp(-O_b(QR))$ for $|mh|,|l|\le Q$. In either case the
normalized sum is $O(m\exp(Q^{500})/H)=o(R^{-300})$ since
$\log H\ge\exp((\log R)^2)$.

For clarity the passage to intervals follows by convolution with the
Fejér kernel of order $\lfloor R^{80}\rfloor$. Enlarge or shrink
each circle interval by $R^{-20}$ at each endpoint, using the empty
set on contraction if necessary. Convolve the resulting boxes with
the product kernel. Adding or subtracting $O(R^{-60})$ gives bounds
on the original indicator, since the mass beyond distance $\eta$
is $O(1/(R^{80}\eta))$ by the sine formula. The coefficients have
absolute value at most one before the constant correction. The
constant-term errors are $O(R^{-20})$, and summing all nonzero
frequencies and dividing by the lengths of $J_p,J_{p'}$ gives (4).
For coincident or adjacent primes positivity and the one-dimensional
bound give
$$
 \mathbb E_m |(Z_p-1)(Z_{p'}-1)|\ll \min(\log p,\log p').               \tag{5}
$$

In the singular case let $B_p$ be the indicator of the union of the
bad digit intervals in $J_p$ in §3, and put $B_p=0$ in the regular case.
We need only the **unconditional one-dimensional** estimate
$$
 \mathbb E\big(B_p/|J_p|\big)\ll_b p^{-1/3}.                           \tag{6}
$$
Each digit interval has length $\le1/(2p\log p)$. To average each one
with error $O_b(\exp(-5R))$, take Fejér order $\lfloor\exp(30R)\rfloor$
and endpoint width $\exp(-6R)$ in the same argument. For
$1\le |h|\le\exp(30R)$ and $l$ the nearest integer to $h\theta_p$,
[Matveev's bound in Bugeaud–Mignotte–Siksek, Theorem 9.4](https://arxiv.org/pdf/math/0403046#page=16)
gives $|g^h p^{-l}-1|\ge\exp(-O_b(R^2))$: the degree is 1,
the heights are $\log g,\log p$, the logarithm of the largest exponent
is $O_b(R)$, and $p\nmid g$. If $l=0$ the bound is immediate.
Taking logs near 1 gives $\|h\theta_p\|\ge\exp(-O_b(R^2))$.
The geometric sum error is therefore more than sufficient. Summing
over the $O(p^{2/3})$ bad digits proves (6).

## 6. Combining the levels

For each level put
$$
 A_v=\frac1{M_v}\sum_{d\in\mathcal D_v}\frac{I_d}{d},\qquad
 E_v=\frac1{M_v}\sum_{d\in\mathcal D_v}\frac{I_d(Z_{p_d}-1)}{d},
 \qquad C_v=\frac1{M_v}\sum_{d\in\mathcal D_v}
          \frac{B_{p_d}}{d|J_{p_d}|}.
$$
All are functions of $t$. Write $w(x)=1-3x^2+2x^3$ and
$W_v=\prod_{v_0\le i<v}w(A_i)$. On $[0,1]$ the cubic is decreasing,
has values in $[0,1]$ and satisfies $w(x)+w(1-x)=1$.

Use $\mathbb E_*$ for an average of arithmetic functions over a
common period. Each $I_d$ has period dividing
$\operatorname{lcm}(r-1,s-1)/2^{j+1}$, since $g=a^{2^{j+1}}$.
Translate $t$ by $2^{v-j-2}$ times the lcm of all the odd parts of
$r-1$ used at levels up to $v$. At either prime of each order at
level $v$, $g$ raised to this translation equals $-1$ by Euler's
criterion, and at the lower levels it equals 1. Thus at level $v$
every regular $x$ is inverted. Since $x$ has odd order, $\chi_p(x)=1$,
and $\chi_p(-1)=-1$ reverses the sign of $1-x$ upon inversion.
Every regular $I_d$ is complemented. A singular $I_d$ stays 1.
The translate of $A_v$ is consequently at least $1-A_v$, and $W_v$
is unchanged. Averaging the two translates proves
$$
 \mathbb E_* W_{v+1}\le\tfrac12\mathbb E_* W_v,\qquad
 \mathbb E_* W_v\le2^{v_0-v}.                                          \tag{7}
$$

For an ordinary interval we have
$$
 \mathbb E W_v=\mathbb E_* W_v+O_b(R^{-9}),\qquad
 \mathbb E(W_v E_v^2)\ll_b 2^{v_0-v}/M_v+R^{-9}.                        \tag{8}
$$
Indeed expand $W_v$ into products of indicators. Its coefficient
absolute sum is at most $6^V=R^{o(1)}$ by the normalization of $A_i$.
Each product, even with two extra indicators at level $v$, has period
at most $R^{3V+2}$ since each factor has a period at most $d\le R$.
Replacing the average of such a product by its period mean costs
$O(R^{3V+2}/H)$. For a nonadjacent distinct pair in the expansion
of $E_v^2$, multiply (4) on the period classes by the product of
indicators. The centered pair contributes $O_b(6^V R^{-12})$ after
summing the terms of $W_v$.

For a coincident or adjacent pair, use
$|(Z_p-1)(Z_{p'}-1)|\le (Z_p+1)(Z_{p'}+1)$, or more directly
$|(Z_p-1)(Z_{p'}-1)|\ll \min(\log p,\log p')(Z_p+Z_{p'}+2)$.
Since $W_v$ is nonnegative, drop $I_d I_{d'}$ and average the latter
bound multiplied by $W_v$. Expanding $W_v$ only **after** this step
and using the first part of (4) gives a bound
$O_b(\min(d,d')(2^{v_0-v}+R^{-9}))$ by (7). Every order has at most
one distinct neighbour, so
$\sum_{d,d'}\min(d,d')/(dd')\le2M_v$ over these ordered pairs.
This proves (8). In particular the coefficient absolute sum never
multiplies the main diagonal term.

Let $F$ be the event in (1) with the initial $t\le4R$ omitted.
If all tests are regular one may instead take the event `Residual`.
By §3, on $F$ one has $A_v+E_v\le C_v$ at every level.
Then $A_v\le |E_v|+\min(1,C_v)$, and
$1-w(A_v)\le3A_v^2\le6 E_v^2+6 C_v$. Telescoping $W_v$ gives
$$
 1_F\le W_{V+1}+6\sum_{v=v_0}^V (W_v E_v^2+C_v).
$$
By (6), $\mathbb E C_v\ll_b(\log R)^{-4/3}$ since every $p>(\log R)^4$.
Using (2), (7), and (8) bounds the mean by
$$
 \ll_b 2^{-V}+\sum_{v=v_0}^V 2^{-v}(2^v/L)^2
             +V((\log R)^{-4/3}+R^{-9})\ll_b 1/L.
$$
Restoring $O(R)$ initial terms proves (1). The dependence on $c$ is
uniform because its phase appears only as a translation and all
period and digit estimates are independent of its size.

## 7. Scope of verification

This argument is on paper. Its estimates are effective but no practical
numerical threshold is claimed. It still permits isolated failures on
every fixed tower and does not supply a witness at a prescribed
residual root. The next mathematical problem is to eliminate those
failures, including cases where only valuation tests apply.

For a finite control, run
`python3 Yamamura/Research/check_effective_towers.py` (CPython 3.12.16,
standard library). With $b=7$ the script checks the four triples
$(r,s,p)=(5,13,131),(13,181,155299),(41,73,5987),(17,433,14723)$
at levels $2,2,3,4$. Over the full $p$ digits for each prime the
bad sets are respectively $\{88,101,113\}$, $\{97030,145290\}$,
$\{4974\}$ and the empty set. It checks the fixed-gap bound for
all bad pairs. Over the entire arithmetic period of 1080, the
final weights have means $1/8,1/8,3425/12869712,3425/12869712,0$
for $c=1,5,65,131^2\cdot65,41\cdot73$, respectively. These checks
exercise the local and arithmetic identities outside the asymptotic
size regime. They give no numerical validation of the analytic bounds.
