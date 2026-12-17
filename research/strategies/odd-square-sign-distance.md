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

## Restricting the exponents to primes near the second band

There is a stronger supply theorem for products with a short expansion.
Here we use published estimates for prime sums. Put $U_e=(2^e+1)/3$
for $1<e\mid n$, and write the square class of $D$ as a product of $h$
distinct $U_e$. This is a triangular change since
$U_e=\prod_{1<f\mid e}A_f$. The top term $U_n$ occurs. For example,
$D=U_n$ always has $h=1$.

There is an absolute $c>0$ such that for all sufficiently large $n$ and
$
 h\le c\sqrt{\log n}/\log\log n
$
each sign occurs on at least a fraction $1/(16\cdot 2^{\max(1,h-1)})$
of the **primes** $n/6<b<n/4$. In particular, there are $n^{1-o(1)}$
different primes $\ell$ with $(D/\ell)=-1$ whose orders of 2 are
distinct primes in that interval. For $D=U_n$, the fraction of negative
orders supplied is $1/2+o(1)$. This last fraction also holds for every
$D$ above at $n=q^2$ with $q$ prime. The order restriction is on
$b$, not on the size of $\ell$.

### The prime inverse estimate needed here

Write $e(z)=\exp(2\pi i z)$ in this paragraph. Sample $b$ uniformly
from the indicated primes, and put $V=b^{-1}\bmod 2n$. These primes
are all coprime to $2n$ for large $n$ since every prime divisor of
$n$ divides $m=\sqrt n$. Let $V'=V+2sT\bmod 2n$ with $T$ independent
and uniform modulo $R$. We claim, uniformly in integers $a$,
$
 \left|\mathbb E e(aV/(2n))-\mathbb E e(aV'/(2n))\right|
 \ll \exp(-c_1\sqrt{\log n}) . \tag{3}
$
Reduce $a/(2n)$ to $u/Q$ in lowest terms. If $Q\mid 2s$ the two
characters agree. Otherwise the second mean vanishes by the geometric
sum. There is an odd prime $p$ with $v_p(Q)=v_p(n)\ge2$.
The first mean now only involves inverses modulo $Q$.

For $Q\ge\exp(\sqrt{\log n})$ apply
[Fouvry–Shparlinski, §3, Theorems 3.1 and 3.2](https://www.impan.pl/shop/publication/transaction/download/product/82801#page=13)
to the two endpoints $x\asymp n$ and subtract. Section 3.1 permits the
initial interval version of the sum. For $x^{3/4}\le Q\le 2n\le x^{4/3}$
the upper bound is
$(x^{15/16}+Q^{1/4}x^{2/3})Q^\epsilon$ for arbitrarily small fixed
$\epsilon>0$, up to a constant. Below $x^{3/4}$ use the bound in
§3.3 following (3.10), allowing extra logarithms,
$
 \ll (\log x)^4
 \bigl(x\tau(Q)^{1/2}Q^{-1/2}+x^{4/5}\tau(Q)Q^{1/4}\bigr).
$
Since $\tau(Q)=Q^{o(1)}$ and $4/5+3/16<1$, division by the prime count
$\asymp n/\log n$ proves (3) in this range.

For smaller $Q$ use
[Thorner–Zaman, Theorem 1.1 and (1.7)](https://arxiv.org/pdf/2108.10878#page=2)
on $(y/2,y]$, uniformly for $n/6\le y\le n/2$ and every unit class
$r\bmod Q$. In their notation $\lambda\gg Q^{-1/2}$, so
$\lambda y/(2\varphi(Q))\ge y^{32/37+\epsilon}$ for a small fixed
$\epsilon>0$. The denominator in the error exponent is
$O(\sqrt{\log n})$. The logarithmically weighted prime count equals
$
 \frac{y}{2\varphi(Q)}(1-C_y\chi(r))
 + O\left(\frac{y}{\varphi(Q)}\exp(-c_2\sqrt{\log n})\right),
$
with $C_y=0$ unless there is an exceptional real character $\chi$,
and $|C_y|\le1$. Both main terms cancel on multiplying by
$e(u r^{-1}/Q)$ and summing over the units. Indeed $\chi$ is constant
on the lifts modulo $Q$ of each unit modulo $Q/p$: the kernel has odd
order $p$. Inversion permutes each group of lifts onto the lifts of
its inverse, and the phases sum to zero on them. This is why comparing
with $V'$ avoids needing an effective lower bound beyond (1.7).

To obtain arbitrary initial sums for partial summation, the same
dyadic estimate applies down to $y\ge\sqrt n$ by the same bounds
with adjusted constants. Sum over successive halvings and bound the
remaining tail trivially. Partial summation removes $\log b$, proving
(3) for the desired prime interval.

### Applying (3)

On the group modulo $2n$, extend the sign for $U_e$ by the function
which is $+1$ on $e/2<v\bmod 2e<3e/2$ and $-1$ elsewhere. It agrees
at $V$ by the inverse calculation and $(3/M_b)=-1$ for odd $b\ge3$
since $M_b\equiv7\bmod 12$. It also gives the correct sign at $V'$
when using the representative of its inverse between 3 and $2n+1$.
Each extended function has sum of absolute normalized Fourier
coefficients $O(\log(2n))$: a single interval modulo $2e$ has nonzero
frequency coefficients bounded by $O(1/\min(j,2e-j))$ for
$1\le j<2e$, by summing a geometric progression, and periodic lifting
does not change this norm. Hence the product has norm at most
$(C\log(2n))^h$ by convolution. By (3) its averages at $V$ and $V'$
differ by $O((C\log(2n))^h\exp(-c_1\sqrt{\log n}))$.

For each lower $e$ in this product choose one $p\mid n/e$, and let
$R_0$ be the product of the distinct chosen primes. When there is no
lower term choose any one prime of $R$. Conditional on $V'\bmod 2n/R_0$,
the lift $V'$ is uniform over the $R_0$ possibilities, since $R_0\mid R$.
The top interval has length $(R_0\pm1)/2$ in that coordinate, and each
lower bit has period $R_0/p$ for its chosen prime. Equation (1) with
$R_0$ gives each sign proportion at least $1/(8\cdot2^{\max(1,h-1)})$.
Taking $c$ small enough absorbs the Fourier error above. Each negative
$b$ supplies a prime $\ell\mid M_b$ with negative character, and its
order must be the prime $b$ since no prime has order one for 2.

For $U_n$ alone the large-modulus estimate already shows that $V/(2n)$
is equidistributed by Weyl's criterion: each fixed nonzero frequency
has reduced denominator $\asymp n$. For $n=q^2$ use instead the exact
smaller count $(q-1)/2$ at each class and $h\le2$ in (3).
In either case the number of negative prime exponents is
$(1/24+o(1))n/\log n$ by the prime number theorem.

If the root is residual and $D=U_n$, then every negative $\ell$ so
obtained satisfies $\ell\ge4b+1>2n/3$, apart from at most one exponent
with $b\ge n/4-1/2$, which we can discard. Indeed $\ell\equiv1\bmod 2b$
and the alternative $2b+1$ would be strictly between $n/3$ and $n/2$.
No argument here forces the smaller alternative.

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

The order-placement check uses two third-quarter roots. For $m=631,645$
there are respectively 2,933 and 3,051 primes $b$ in $(n/6,n/4)$.
The inverse formula gives 1,509 and 1,506 negative tests for $U_n$.
Of these, 81 and 78 have $p=2b+1$ prime in the second band with
$2^b=1\bmod p$. Direct Euler tests of $3(2^n+1)$ at these $p$ leave
40 and 33 negative signs. Both roots are outside the residual set.
Even among eligible factors the sign of the whole Mersenne number
does not determine the sign at the individual factor.
