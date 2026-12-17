# Long Cauchy rows by finite translation

Mathematical research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871#issuecomment-7795715320).
[Lean lemmas](../../Yamamura/Research/LongCauchyRows.lean) ·
[Integer checks](../../Yamamura/Research/check_long_cauchy_rows.py).
This is a paper argument. Section 7 specifies the checked parts.

## 1. Statement

Let $1\le b<p$, with $p$ prime. Over $\overline{\mathbb F}_p$ take arbitrary
$c$, $y\ne0$ and put
$$
 f(X)=c+H_b(X)=c+\sum_{j=1}^b X^j/j.
$$
Let $t\ge2$ be prime to $p$. If $f$ is zero at **every** root of
$X^t=y$, then
$$
 t \ll b^{1/3}\log(2b).                                                   \tag{1}
$$
For $2\le t\le b$, if exactly $r$ roots of $X^t=y$ have nonzero values, then
$$
 t \le 768^{1/3}\,b^{1/3}(r+1)
       \left\lceil4\log_2\big(8(r+1)(1+b/t^2)\big)\right\rceil .          \tag{2}
$$
No condition on the order of $y$ is needed. The proof works for each individual
prime and for clipped final rows. For $t>b$ complete vanishing is impossible
by degree.

At degree $n=m^2$, use $b=n,c=1$ for primes above $n$ and
$b=\lfloor n/p^{\lfloor\log_p n\rfloor}\rfloor< m,c=0$ for primes up to $n$.
Section 5 applies (1) to every conductor. For example, at **every residual**
$m=3q$ with $q$ prime, **all** prime factors of
$R_{q^2}R_{3q^2}R_{9q^2}$ satisfy $p^{q-1}\equiv1\bmod q^2$.
This includes primes occurring to even depth. Section 6 gives explicit
prime-power bounds.

The Cauchy arguments in [#811](https://github.com/porarrirr/yamamura-conjecture/pull/811)
and [#619](https://github.com/porarrirr/yamamura-conjecture/pull/619)
give square-root scale exclusions. The exact multiplicities in
[#625](https://github.com/porarrirr/yamamura-conjecture/pull/625) also
exploit the degree of $y$. The determinant in
[#911](https://github.com/porarrirr/yamamura-conjecture/pull/911) bounds
total depth and gives exact exclusions by gcd for specific pairs.
Here a difference equation removes the need to bound or factor that
integer in the long-row range. The method uses translation of the
**denominator parameter**, in contrast to differentiating in the root of
unity. There is no zero hypothesis.

## 2. A rectangle of zeros

Write $b=tv+s$, $0\le s<t$. Among $1,\ldots,s$ and $s+1,\ldots,t-1$
choose a longer interval $I$ of length $J$. Write $u=v+1$ for the first
and $u=v$ for the second. Assume $2\le t\le b$, so $u\ge1$ and
$J\ge(t-1)/2$. Put
$$
 H(X)=\sum_{j=0}^{u-1}\frac{y^j}{X+tj}.
$$
On $I$ the remainder of $f$ modulo $X^t-y$ has coefficient $H(a)$ at
$X^a$. Fourier inversion gives
$$
 H(a)=t^{-1}\sum_{x^t=y} f(x)x^{-a}.
$$
The constant is absent from these coefficients. If at most $r$ values are
nonzero, take $\sum_{i=0}^r c_i Z^i$ to be the product of $Z-x^{-1}$
over their locations, padding by zero coefficients as needed. Then
$\sum_{i=0}^r c_i H(a+i)=0$ whenever $[a,a+r]\subset I$.

Choose a positive integer $h$, put $w=h(r+1)$ and form disjoint blocks
$$
 G_\nu(X)=\sum_{i=0}^r c_i H(X+\nu(r+1)+i),\qquad 0\le\nu<h.
$$
All $G_\nu$ vanish on the interval $I_0$ of starts $a$ with
$[a,a+w-1]\subset I$. Its length is $L=J+1-w$ when $w\le J$.
Every nonzero constant linear combination of the $G_\nu$ has at
least $u$ genuine poles. Indeed the $wu$ potential poles $-i-tj$,
$0\le i<w,0\le j<u$, are distinct since $w\le t$ and
$w+t(u-1)\le b<p$. A nonzero row has all its $u$ residues nonzero.

**Finite criterion.** Let $K,M$ be positive integers and $A\ge0$ an integer.
It is impossible to have at most $r$ nonzero values if
$$
\begin{aligned}
 &w\le J,\quad (w+1)u\le p,\quad 1\le K\le u,\quad M\le 2^h,\\
 &M(A+1)>K(A+1)+wK(K-1),\\
 &MA+wM(M-1)<u,\qquad K(J+1-w)>A+wu.                              \tag{3}
\end{aligned}
$$

To prove this, the backward shift of a row gives exactly
$$
 H(X-t)=yH(X)+\frac1{X-t}-\frac{y^u}{X+(u-1)t}.
$$
Write $G_\nu(X-t)=yG_\nu(X)+B_\nu(X)$, and iterate to
$G_\nu(X-kt)=y^kG_\nu(X)+B_{\nu,k}(X)$, starting at $B_{\nu,0}=0$.
The denominators of $B_{\nu,k}$ divide the product of the $2k(r+1)$
linear boundary factors from that block, repetitions allowed.
After clearing that product the numerator degree is at most $2k(r+1)$.
For $a\in I_0$ and $0\le k<K$, all these evaluations and those of
$G_\nu(a-kt)$ are defined. Each denominator is
$a+i+jt$ with $1\le a+i<t$, $-(u-1)\le j\le u-1$ and
$-p<a+i+jt\le b$.

Use the first $M$ squarefree monomials $Z_S=\prod_{\nu\in S} Z_\nu$
in increasing total degree, breaking ties in any fixed order.
All subsets of each selected set are selected. Take
$$
 P(X,Z)=\sum_{S} P_S(X) Z_S,\qquad \deg P_S\le A.
$$
At shift $k=0,\ldots,K-1$ impose identically in $X$
$$
 P(X-kt,(B_{\nu,k}(X))_\nu)=0 .
$$
There are at most $A+2wk+1$ homogeneous equations, by clearing the
product of the boundary factors over the blocks once. Summation and (3)
give a nonzero $P$. Thus $P(X,G(X))$ vanishes at all $a-kt$ with
$a\in I_0$, $0\le k<K$. These $KL$ grid points are distinct since
$L\le t$ and $L+t(K-1)\le b<p$. Clearing all $wu$ pole factors once
gives a polynomial of degree at most $A+wu$. By (3) it vanishes
identically. The next step rules this out.

## 3. Independence of the products

Suppose $P\ne0$ satisfies $P(X,G(X))=0$ identically. Over the rational
function field in $X$ define the semilinear operator
$$
 \sigma Q=Q(X-t,(yZ_\nu+B_\nu(X))_\nu).
$$
It preserves the selected monomial space and the kernel of evaluation
at $G$. Its action on the coefficient field is translation by $-t$.
The span $V$ of $P,\sigma P,\ldots$ has a basis of the first $d$ iterates,
$d\le M$, starting at exponent zero. Indeed, the first dependence makes
their span stable under $\sigma$.

Take the least possible leading monomial $Z_S$ in $V\setminus\{0\}$
and choose a vector $Q$ with that leading coefficient one. It is unique,
since subtraction would give an earlier leading monomial. Its degree
$e=|S|$ is positive since no nonzero rational function is in the kernel.
All coefficients of $Q$ can be written with a common denominator and
numerators of degrees at most
$$
 d A+w d(d-1)\le M A+w M(M-1)<u.                                      \tag{4}
$$
Indeed the row for $\sigma^k P$, after clearing the same boundary
product as in §2, has polynomial entries of degree at most $A+2wk$.
Choose a nonsingular $d$-column minor. The restriction of $Q$ to those
columns is known if the columns are chosen by scanning from the largest
monomial down and keeping rank increases. The last pivot is $S$:
a row-space vector zero on earlier pivots vanishes on all columns
before that last pivot in the scan, and zero on all pivots forces zero.
Hence the restriction is the last standard basis vector. Cramer's rule
gives (4), including the degree bound on the denominator.

Triangularity and uniqueness give $\sigma Q=y^e Q$. Every coefficient
of degree $e$ in $Z$ is therefore fixed under $X\mapsto X-t$.
It must be constant. In reduced form a finite pole would generate $p$
poles, impossible by (4). A polynomial of positive degree less than $p$
cannot be translation invariant, by its first difference.

Choose $i\in S$, set $T=S\setminus\{i\}$ and let $R(X)$ be the
coefficient of $Z_T$. Comparing this coefficient gives
$$
 R(X-t)+\sum_{\nu\notin T} \lambda_\nu B_\nu(X)=yR(X),
 \qquad \lambda_\nu=[Z_{T\cup\{\nu\}}]Q,\qquad \lambda_i=1.
$$
Use zero for absent coefficients. Consequently
$$
 E(X)=R(X)+\sum_{\nu\notin T}\lambda_\nu G_\nu(X)
 \quad\text{satisfies}\quad E(X-t)=yE(X).
$$
At least one of the $u$ or more poles of the sum survives because
the denominator degree of $R$ is less than $u$. Yet $E$ has a denominator
of degree less than $(w+1)u\le p$. A surviving pole forces $p$ distinct
poles, a contradiction. This argument includes $y=1$. It proves (3).

## 4. Uniform constants and the square case

For (2) set $B=8(r+1)(1+b/t^2)$, $h=\lceil4\log_2 B\rceil$ and
$w=h(r+1)$. Suppose $t^3>768 w^3 b$. Since $b\ge t$ and $u\le2b/t$,
this implies $t>8w$ and $t^2>384 w^3 u$.
In particular $w\le J$ and $(w+1)u\le b<p$, the latter by
$b\ge (u-1)t+J$.

If $4wu<t$, the first block alone has numerator degree at most
$(r+1)u-1$, yet has $J-r\ge (r+1)u$ zeros. This is impossible
by its nonzero residues. Otherwise take
$$
 K=\left\lceil\frac{wu}{J+1-2w}\right\rceil,\qquad M=2K,\qquad A=w(K-1).
                                                                    \tag{5}
$$
Here $K\le 8wu/t\le u$. We have
$2K\le32h(r+1)b/t^2\le4hB\le B^4\le2^h$ since $B\ge8$.
The dimension surplus in (3) is $K$, the last inequality follows from
$K(J+1-2w)\ge wu$, and the determinant cost is
$w(6K^2-4K)\le384w^3u^2/t^2<u$. This proves (2).
For complete vanishing use $r=0$. More generally $r\le t\le b$, so
the number of nonzero values plus one is $\gg t/(b^{1/3}\log(2b))$.

At length $b=(Bt)^2$ with positive integer $B$, take $u=B^2t$ and $J=t-1$.
For any $h,r$ write $w=h(r+1)$, $K=w B^2+1$. The following is sufficient
for **more than** $r$ nonzero values:
$$
 2K\le2^h,\qquad
 t>\max\{2wK,\,w(6K^2-4K)/B^2\}.                                    \tag{6}
$$
Indeed the ceiling in (5) then equals $K$, and (3) follows with the same
$A,M$. The first six rows below give complete exclusions. The rest allow
arbitrary exceptional roots. The last column is the integer part of the
threshold, with strict inequality required.

| $B$ | $r$ | $h$ | $t$ above |
|---:|---:|---:|---:|
| 3 | 0 | 7 | 18,915 |
| 5 | 0 | 9 | 109,998 |
| 7 | 0 | 10 | 294,800 |
| 11 | 0 | 12 | 1,255,680 |
| 17 | 0 | 13 | 3,810,950 |
| 101 | 0 | 19 | 419,814,842 |
| 1 | 1 | 5 | 6,820 |
| 1 | 9 | 8 | 3,123,360 |
| 1 | 99 | 12 | 10,379,522,400 |
| 1 | 999 | 15 | 20,251,800,030,000 |
| 1 | 9,999 | 19 | 41,154,288,800,380,000 |

## 5. Support at all conductors

Write $n=m^2$, $m\ge3$ odd, $L_n=\operatorname{lcm}(1,\ldots,n)$,
$A_n=L_n(1+H_n)$, $R_d=\operatorname{Res}(\Phi_d,A_n)$ for $1<d\mid n$.
Suppose $p\mid R_d$ and put $d'=d/p^{v_p(d)}$. In characteristic $p$,
$A_n$ vanishes at some root $x$ of order $d'$ (strip the $p$-part
in the cyclotomic polynomial). For $p>n$ use $f=1+H_n$. For $p\le n$
let $p^j$ be the largest such power up to $n$. Exactly the denominators
divisible by $p^j$ survive, giving a nonzero scalar times
$H_b(X)^{p^j}$, with $b=\lfloor n/p^j\rfloor<p$. In this case $b<m$:
use $b<p$ if $p\le m$ and $b\le n/p$ otherwise.

For any $t\mid d'$ with
$$
 \operatorname{ord}_{d'}(p)/\operatorname{ord}_{d'/t}(p)=t,
$$
the orbit of $x$ over the field generated by $x^t$ fills $X^t=x^t$
(with the right side fixed). Orders at modulus one are one. In particular
for $g=\operatorname{ord}_{\operatorname{rad}(d')}(p)$ use
$$
 D=\gcd(d',p^g-1),\qquad T=d'/D.
$$
Then $\operatorname{ord}_D(p)=g$ and the order quotient is $T$.
For each odd prime $\ell\mid d'$,
$v_\ell(p^{gk}-1)=v_\ell(p^g-1)+v_\ell(k)$ by the binomial theorem
(first for $k$ prime to $\ell$, then iteratively for $k=\ell$).
Thus $d'\mid p^{gk}-1$ exactly when $T\mid k$. Applying (1) gives
$$
 T \ll
 \begin{cases}
 n^{1/3}\log(2n)&p>n,\\
 m^{1/3}\log(2m)&p\le n .
 \end{cases}                                                        \tag{7}
$$
This includes even valuations and allows $p\mid n$ after stripping $d$.
The estimate concerns the relative part $T$, not the entire order $gT$.
In particular $D\gg d'/(n^{1/3}\log(2n))$ above degree.
For $d'=1$ or $T=1$ the bound is automatic.

### An exact cut in a conductor product

Write $m=Bt$, $t=q^a$ with $q$ an odd prime not dividing $B$, and
$z=\max(\{0\}\cup\{v_q(\ell-1):\ell\mid B,\ \ell\ \text{prime}\})<a$.
Set
$$
 U=\prod_{e\mid B^2}R_{t^2e},\qquad V=\prod_{1<d\mid n/q} R_d .
$$
Assume (6) for $r=0$. Then
$$
 p\mid U,\quad p\ne q\qquad\Longrightarrow\qquad
 p^{q-1}\equiv1\bmod q^{a-z+1}.                                      \tag{8}
$$
Indeed if $v=v_q(p^{q-1}-1)\le a-z$, then
$\operatorname{ord}_{q^i}(p)=\operatorname{ord}_q(p)q^{\max(i-v,0)}$.
For $e'=e/p^{v_p(e)}$ the $q$-part of the order at $e'$ divides $q^z$.
Taking the lcm in both orders gives the quotient $t$ for
$t^2e'$ over $te'$. This forces a complete fibre. Above degree (6)
excludes it. Below degree, $b<Bt$, so $u\le B$ when $t\le b$.
But $J\ge(t-1)/2\ge B$ by (6), and $H(X)$ has nonzero numerator of
degree at most $u-1$. The case $t>b$ follows by degree.

If $UV$ is a square, **every** prime $p\ne q$ of odd valuation in $V$
must therefore satisfy (8). This removes the exceptional compressed
determinant factor of [#911](https://github.com/porarrirr/yamamura-conjecture/pull/911)
in this range. For instance (6) holds for all sufficiently large $t$
with $B\le t^{1/2-\epsilon}$ for any fixed $0<\epsilon<1/2$, by
choosing $h=\lceil4\log_2(8(1+B^2))\rceil$.

### The residual family $m=3q$

For prime $q$, the residual lower bound $3q\ge1,284,239$ implies
$q>18,915$, so (8) applies with $a=1$, $z=0$. The exceptional prime
$q$ itself is absent. Indeed $q>9$ implies the leading length at $q$
is 9. All possible reduced roots have order dividing 9. Multiplication
by $2520 H_9$ on $\mathbb Z[X]/(X^9-1)$ has absolute determinant
$$
 37\cdot229\cdot367\cdot7129\cdot98481394090065580021 .
$$
Only the last factor can be $q$. It is prime, but for that value
$(3q)^2$ starts in binary with `100`, whereas a residual degree must
start with `110`. The script checks the determinant by permutations,
the large prime by recursive Lucas certificates, and this binary test.

Consequently every $p\mid U$ satisfies $p^{q-1}\equiv1\bmod q^2$.
If also $p\equiv1\bmod q$ then $p\equiv1\bmod q^2$ and $p>n$.
Indeed for $p=kq^2+1\le9q^2$ only $k=2,4,6,8$ can occur. The first
gives a multiple of 3, the last two have leading length 1, and for
$k=4$ the only nonzero root of $H_2$ is $-2$, a nonsquare at
$p\equiv5\bmod8$, hence of even order. This last small-prime argument
is the one used for the three finite cases in #911.

The square assumption forces exactly the same restrictions on primes
of odd valuation in $V=R_3R_9R_qR_{3q}R_{9q}$. No estimate here excludes
a square $V$ or all coincidences at these remaining primes.

## 6. Two explicit prime powers

For a uniform version with $r=0$ and odd $t$, bound $b\le b_0$ and
put $U_0=\lceil b_0/t\rceil$, $d_0=(t+1)/2-2h$. It suffices that
$$
 2h\le d_0,\qquad 4hU_0\le 2^h d_0,\qquad 24h^3 U_0<d_0^2.
$$
If $t>b$ use degree. Otherwise $u\le U_0$ and the one-row argument
excludes $u\le J$. For $u>J$ we have $h u/d_0\ge1$ and (5) gives
$K\le2hu/d_0\le u$, $2K\le 2^h$ and $6hK^2<u$. Also $(h+1)u\le b$
as in §4. Thus (3) applies.

For $n=q^{2a}$ and $p\ne q$ dividing $R_{q^j}$, $1\le j\le 2a$,
exclusion of a $q^s$-fibre implies
$$
 v_q(p^{q-1}-1)\ge j-s+1.
$$
If this failed, the order quotient from $q^j$ to $q^{j-s}$ would
be $q^s$ by the same lifting formula. For $j\le s$ the inequality is
automatic. The following are exact integer substitutions in the uniform
test with $t=q^s$. The final column specializes to $j=2a$.

| $q$ | $a$ | primes | $b_0$ | $s$ | $h$ | lower bound |
|---:|---:|:---|:---|---:|---:|---:|
| 3 | 1216 | $p\le n$ | $3^{1216}$ | 413 | 631 | 2020 |
| 3 | 1216 | $p>n$ | $3^{2432}$ | 819 | 1272 | 1614 |
| 5 | 1222 | $p\le n$ | $5^{1222}$ | 413 | 933 | 2032 |
| 5 | 1222 | $p>n$ | $5^{2444}$ | 821 | 1877 | 1624 |

These are necessary conditions across conductors. Some cases of them
are vacuous. For example at the top of the 3-power tower a prime
$p\le n$, $p\ne3$ cannot occur at all. Writing
$v=\min(2a,v_3(p^2-1))$, the leading polynomial would require
$3^{2a-v}\le b-1<n/p$. Hence $p<3^v$, while $p\equiv\pm1\bmod 3^v$.
This leaves only $p=2$, whose leading length is 1. At $p=q$ the
leading length for a pure power is also 1.

## 7. Verification boundary

In `Yamamura.Research.LongCauchyRows`, `backward` checks the shift
identity. `pole_orbit`, `no_short_correction`, `grid_injective`
and `row_obstruction` check the denominator obstruction including
the geometric residues of actual rows. `auxiliary`, `grid_bound`
and `shifted_bound` give the linear system and zero count for
polynomial columns under explicit degree, independence and evaluation
hypotheses. In `shifted_bound` use the global columns obtained by
clearing $X^j Z_S(G(X))$ for $0\le j\le A$, the local columns
obtained by clearing $(X-kt)^j Z_S(B_{\bullet,k}(X))$, and take the
last point of $I_0$ as offset. The common factor in its matching
condition is the ratio of the two clearing products at the respective
points.

Construction of those columns, the minor argument in §3 linking these
lemmas, Fourier inversion, the numerical choices and the applications
to resultants are paper steps. The script checks only the parameter
inequalities in the tables, the indicated binary prefixes and the
nine-row determinant with its primality certificate. No listed root is
claimed to be a new residual exclusion. The first remaining parity
problem in §5 is to force an odd valuation in the lower product outside
the allowed support, or exhibit an odd valuation of the upper product
with even valuation in the lower one.

Lean and Mathlib 4.36.0, Python 3.12.16:

```sh
lake build Yamamura.Research.LongCauchyRows
lake env leanchecker --verbose Yamamura.Research.LongCauchyRows
python3 Yamamura/Research/check_long_cauchy_rows.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/rows.json
```
