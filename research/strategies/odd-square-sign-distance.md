# Distance from all lower conductors in each unit class

For [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871)
and [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870).
This is an elementary proof candidate about auxiliary integers. It does
not use a prime distribution estimate or a primitive divisor theorem.

Take **any** odd $m\ge3$, and put
$$
 n=m^2,\qquad R=\operatorname{rad}(m),\quad s=n/R,\quad
 k=\omega(m),\quad B=2^k,\quad M_b=2^b-1.
$$
Let $A_e=\Phi_e(-2)$ for $1<e\mid n$. Let $D$ be the product of $A_n$
and **any subset** of the other $A_e$. This includes
$D=(2^n+1)/3$ on taking all of them.

* In **every** unit class modulo $2s$, among the $R$ odd exponents
  $3\le b\le 2n+1$ in that class, **each sign** of the Jacobi symbol
  $(D/M_b)$ occurs at least $R/(8B)$ times. In fact the bound allows
  any sum of bits with proper divisor periods in place of all the
  lower terms. For a prime power $m=q^j$ the exact smaller count is
  $(q-1)/2$.
* Let $\mathcal P(D)$ consist of primes $\ell$ with $(D/\ell)=-1$
  such that $t_\ell=\operatorname{ord}_\ell(2)$ is odd, coprime to $n$
  and at most $2n+1$. Then
  $$
  \sum_{\ell\in\mathcal P(D)}\frac1{t_\ell}
  \ \ge\ \frac{\varphi(n)}{8 B(2n+1)} .
  $$
  For prime powers replace the numerator divided by $8B$ with
  $\varphi(s)(q-1)/2$.

[PR #976, §§1–3](https://github.com/porarrirr/yamamura-conjecture/blob/d034a288b1a6fbe37be8c3dd37c9220d0c8393ad/research/strategies/odd-cyclotomic-period.md)
separates the signs over a whole period. Here the new point is a
lower bound on the number of disagreements inside **each** unit class
even after the best possible correction by arbitrary lower periods.
The quantitative step is the interval lemma below.

## A cyclic interval and arbitrary sums of shorter periods

Let $R>1$ be odd and squarefree. Work in $\mathbb F_2$ on
$\mathbb Z/R\mathbb Z$. Let $F$ indicate any cyclic interval of length
$L=(R\pm1)/2$, and let $G$ be any sum of functions each having a period
a proper divisor of $R$. With $B=2^{\omega(R)}$, we claim
$$
 \operatorname{wt}(F+G)\ \ge\ R/(8B). \tag{1}
$$
Weight counts ones. For prime $R$ the possible corrections are precisely
the constants, giving minimum $(R-1)/2$.

First permute the input by $t\mapsto Lt$, preserving all period bounds
since $(L,R)=1$. Write $f(t)=F(Lt)$ and $g(t)=G(Lt)$.
Then $f(t)+f(t+1)$ is the constant one plus a single point mass.
Indeed the interval and its translate by $L$ either leave one point
uncovered or overlap in one point.

For each $p\mid R$ choose $a_p$ uniformly and independently from
$1,\ldots,p-1$. Put $h_p=a_p R/p$ and let $T_h$ be translation by $h$.
Define
$$
 \Delta=\prod_{p\mid R}(1+T_{h_p}).
$$
Every proper divisor period divides some $R/p$, so $\Delta g=0$.
Also $\Delta$ kills constants. Thus the jumps of $\Delta f$ are exactly
$B$ distinct points: a translate of the negatives of the subset
sums of the $h_p$, distinct by the Chinese remainder theorem. Between
successive jumps the bits are constant, with exactly $B/2$ gaps of ones.
A jump indexed by $t$ is the change from $t$ to $t+1$, so each gap
length is precisely the number of bits in the run.

Fix one labelled jump. For any nonempty set of coordinates on which
another label differs, let $M$ be the product of those primes.
The forward distance divided by $R$ is uniform on the reduced fractions
$j/M$ in $(0,1)$, by independence and the Chinese remainder theorem.
For $0<x<1$, the expected number of other jumps at forward distance
strictly below $xR$ is
$$
 \sum_{M\mid R}\frac{1}{\varphi(M)}
       \sum_{\substack{1\le j<xM\\(j,M)=1}}1
 =\sum_{H\mid R}\frac{\#\{1\le i<xH\}}{\varphi(H)}
          \prod_{p\mid R/H}\left(1-\frac1{p-1}\right)
 \le x B . \tag{2}
$$
The $M=1$ term is zero. Insert $\sum_{d\mid(j,M)}\mu(d)$ and set
$H=M/d$, $i=j/d$ for the equality. Squarefreeness gives
$\varphi(Hd)=\varphi(H)\varphi(d)$ in this sum.
All resulting coefficients are nonnegative. Bounding the count by
$xH$ gives the local factor $p/(p-1)+1-1/(p-1)=2$ at each prime.
This summation avoids paying a factor $R/\varphi(R)$.

Each short gap accounts for an ordered pair counted in (2). Thus the
expected number of one-gaps of length at least $xR$ is at least
$B/2-x B^2$. Integrating the tail gives
$$
 \mathbb E\operatorname{wt}(\Delta f)
 \ge R\int_0^{1/(2B)}(B/2-xB^2)\,dx=R/8 .
$$
But $\Delta f=\Delta(f+g)$ is a sum of $B$ translates, with weight
at most $B\operatorname{wt}(f+g)$. This proves (1).

## Passage to odd squares

We include the symbol calculation for completeness. For coprime
positive $a,b$, $b\ge2$, the bit of $(M_a/M_b)$ is $[2u>b]$ for
$u$ the least positive inverse of $a\bmod b$. Reduce $a$ modulo $b$
using $M_a\equiv M_{a\bmod b}\pmod{M_b}$. The case $a=1$ is immediate.
For $1<a<b$ quadratic reciprocity changes the sign on swapping indices,
since both numbers are $3\bmod4$. The inverses $u,v$ satisfy
$au+bv=ab+1$ by their congruences and ranges. Exactly one exceeds its
half: if neither did the sum would be at most $ab$, and if both did
it would be at least $ab+(a+b)/2$. This proves the bit formula by
Euclidean descent.

For the specified $b$, $\gcd(b,n)=1$ since $R\mid s$.
Writing $v$ for the odd inverse of $b$ in $[1,2n)$, we get
$$
 \operatorname{bit}\left(\frac{2^n+1}{M_b}\right)
 = [v>n]+[2(v\bmod n)>n]
 = [n/2<v<3n/2]\quad\text{in }\mathbb F_2 .
$$
Indeed use $2^n+1=M_{2n}/M_n$ and swap both symbols by reciprocity.
All symbols are units since a common odd prime divisor of $2^n+1$
and $M_b$ would give 2 even order dividing an odd exponent.

As $b$ ranges over the class, $v$ runs through
$v_0+2st$ for $0\le t<R$ and fixed $1\le v_0<2s$.
The displayed condition is a cyclic interval of length $(R\pm1)/2$.
For every proper divisor $e\mid n$, the bit of $(A_e/M_b)$, when
$e>1$, depends only on $b\bmod 2e$: use reciprocity, $M_b\equiv3\bmod4$
and $A_e\mid 2^{2e}-1$. The same applies to the factor $3$ at $e=1$.
If $e\mid n/p$ then replacing $t$ by $t+R/p$ preserves $v\bmod 2e$,
hence also $b\bmod 2e$ by inversion. Thus the bit of $(D/M_b)$
differs from the displayed interval by a sum of proper periods, using
$2^n+1=3\prod_{1<e\mid n}A_e$. Adding a constant is also allowed, so
(1) applies to both signs.

In particular the primitive part of $2^n+1$ itself has this property:
remove every prime factor, with multiplicity, whose order of 2 is a
proper divisor of $2n$. Such an order is $2e$ with $e\mid n$, $e<n$;
its bit has period dividing $R/p$ in the same coordinates. This gives
a direct proof of the existence of an odd-valuation primitive divisor
at these indices, without using the distance bound at other indices.

## Negative tests by order

There are $\varphi(s)$ classes and $R\varphi(s)=\varphi(n)$.
Each negative test requires some prime $\ell\mid M_b$ with
$(D/\ell)=-1$. Its order divides $b$, so it belongs to $\mathcal P(D)$.
A given order $t$ can cover at most $(2n+1)/t$ exponents, even counting
all multiples. This proves the claimed lower bound. It remains valid
when summing only once over **distinct orders** occurring in
$\mathcal P(D)$. In particular one may delete all orders of reciprocal
sum strictly below the bound and still detect every such product.

For a residual root and the full $D=(2^n+1)/3$, **all** these negative
tests lie outside the second band at every positive exponent. Indeed
$3(2^n+1)=9D$ and the prime 3 has even order of 2. The result therefore
forces a supply outside the band, but gives no placement inside it.
The $A_e$ are auxiliary integers. Transferring a negative sign to the
actual conductor product still needs a suitable prime, or a different
argument for its odd valuation.

## Reproduction

Use CPython 3.12.16, standard library only.

~~~sh
python3 Yamamura/Research/check_sign_distance.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/distance.json
~~~

For all odd $3\le m\le49$ the program compares 17,122 literal Jacobi
symbols in 1,046 unit classes with the inverse formula. It uses the
representative $b=1$ instead of $2n+1$ for the top interval, where
the symbol is the same. It checks the period maps and the single
exception in the first difference. Enumerating all lower-period sums
for $R=3,5,15,21,33,35$ gives respective minimum distances
$1,2,3,4,7,8$. Finally it enumerates all mixed shifts for
$R=3,15,35,105,1155,15015$ and checks the jump count and mean bound.
For $15015$ there are 5,760 choices and total weight 43,248,384.
These finite computations are independent checks, with no inference
to other indices from the sample.
