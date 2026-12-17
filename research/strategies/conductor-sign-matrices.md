# Prescribing the entire conductor sign matrix

[Prime roots](https://github.com/porarrirr/yamamura-conjecture/issues/870) and
[composite roots](https://github.com/porarrirr/yamamura-conjecture/issues/871).
This is a paper proof candidate. The inputs are unconditional.
The rows are quadratic characters of units. They detect a nonsquare
product, but the odd valuation occurs at a different prime.

The starting point is the common test primes and prime-factor boxes of
[#958 §§4–6](https://github.com/porarrirr/yamamura-conjecture/blob/406d079d6908e03396559239941efed55493c618/research/strategies/moving-band-cutoff.md).
There one bit per test describes the entire product. Here **every
individual conductor** has a free bit at each test. We also allow the
same conductor to occur at many degrees and separate its occurrences
by varying the boundary between the first and second bands. Compare
[#951](https://github.com/porarrirr/yamamura-conjecture/pull/951)
on proper products, [#979](https://github.com/porarrirr/yamamura-conjecture/pull/979)
on changes of band, and [#1025](https://github.com/porarrirr/yamamura-conjecture/pull/1025)
on prescribing valuations of the whole product.

## 1. Statements

Fix positive integers $a_1,\ldots,a_r$, $E=\sum a_i$, and put
$$
 \mathcal D=\left(\prod_i\{0,\ldots,2a_i\}\right)\setminus\{\mathbf 0\},
 \qquad D=|\mathcal D|=\prod_i(2a_i+1)-1 .
$$
Here the zero vector is removed from the Cartesian product. Use
$m=\prod_i q_i^{a_i}$ with distinct odd primes $q_i$, $n=m^2$,
$d_j=\prod_i q_i^{j_i}$, and
$$
 R_j(n)=\operatorname{Res}(\Phi_{d_j},A_n),\qquad
 A_n=\operatorname{lcm}(1,\ldots,n) F_n,
 \qquad F_n(Z)=1+\sum_{h=1}^n Z^h/h .
$$
Here $X$ is the size parameter for the roots.
At an odd prime $p$ write a zero bit for a square unit and a one
for a nonsquare unit. Let $L=\log X$ and $I=[X,1.01X]$.
Fix $\epsilon>0$, a constant $C\ge0$ and an integer $B\ge2$.
For sufficiently small $c,\alpha>0$ and sufficiently large $X$ put
$K=\lfloor cL/\log L\rfloor$.

**Free matrix.** Given an even integer $2\le U\le X^\alpha$, reduced
classes $b_i\bmod U$ and an interval $J\subset I$ of length at least
$0.001X/L^{C}$, choose $K$ distinct primes $p_s\asymp L^A$ for a fixed
sufficiently large $A$, all with the same positive exponent $e$ and
$2p_s^e\le m^2<3p_s^e$ throughout $I$. They can be chosen **before**
the matrix. For each of the $2^{KD}$ binary matrices there are
$\gg X^{r/E-\epsilon}$ different $m\in J$ with $q_i\asymp X^{1/E}$,
$q_i\equiv b_i\bmod U$ and exactly these bits on $R_j(n)$ at $p_s$.
For $r=a_1=1$ the two columns are $R_q$ and $R_{q^2}$.

**Repeated conductors.** There is a second choice of primes with
a different band arrangement. Put $H=\lfloor K/D\rfloor$.
There are $H$ ordered, disjoint subintervals $J_h\subset J$, and
$D$ primes per cut $h$, $1\le h\le H$. Every test at cut $h$ sees
the first band on $J_k$ for $k<h$ and the second for $k\ge h$.
At each cut prescribe any $D\times D$ binary matrix on all its
second-band intervals, the same matrix throughout that suffix.
Choose $q_1,\ldots,q_{r-1}$ **once**. For each $k$ there are
$\gg X^{1/E-\epsilon}$ choices of $q_{r,k}$ giving $m_k\in J_k$
and all the requested signs. The first-band bits are automatically
zero. All choices obey the same congruences and sizes as above.

Taking every matrix equal to the identity gives, for **every**
selection of one last prime per interval, $HD$ independent rational
square classes $R_j(m_k^2)$, including the repeated indices with
$j_r=0$. In fact the matrix is block upper triangular with identity
blocks on and above the diagonal. In either construction any full
column rank obtained in this way persists on odd valuations after
deleting any rational primes of total logarithm at most $\eta\log X$
for some absolute $\eta>0$. See §6.

**Small tests.** In either result, instead of arbitrary prescribed
classes one can require every $R_j$ to equal 1 modulo every odd prime
$p\le c_1\sqrt L$, and modulo every odd prime $p\le c_1 L$ whose
leading base-$p$ digit of $n$ is at most $B$. We can take any sufficiently small fixed
$c_1>0$ depending on the fixed data. We may choose $J$ inside a
strict third dyadic quarter if that interval is available. In
particular each sufficiently large such quarter contains an $I$.

## 2. A fixed progression that permits every row

For each of the $2^D$ possible row vectors $w$ allocate $r$ auxiliary
primes $s_i(w)\ge5$, all distinct across all choices. Define
$$
 t_j(w)=\prod_i s_i(w)^{j_i},\qquad
 B_j(w)=\Phi_{t_j(w)}(-2).
$$
All the indices are distinct odd integers greater than three.
The $B_j(w)$ are positive odd integers coprime to 3. Indeed a factor
3 would require $\Phi_{t_j(w)}(1)\equiv0\bmod3$, which occurs only
at powers of three among nontrivial indices.

Their square classes are independent. For the largest index $t$
in any nonempty product, [Granville, Theorem 1](https://arxiv.org/pdf/1212.6306#page=2)
applied to $2^{2t}-1$ gives a prime $\ell$ of order $2t$ for 2
with odd valuation. Then $-2$ has order $t$ and $\ell$ divides
$\Phi_t(-2)$ to odd order, since $2^t-1$ and all the lower factors
of $2^t+1$ are units there. No smaller index contributes.
See also [#994](https://github.com/porarrirr/yamamura-conjecture/pull/994).

There is a **single fixed** reduced residue class $a\bmod M$,
$M=24\operatorname{rad}(\prod_{w,j}B_j(w))$, such that
$$
 p\equiv a\bmod M\quad\Longrightarrow\quad
 p\equiv23\bmod24,\qquad (B_j(w)/p)=(-1)^{w_j}
 \quad\text{for every }w,j                                      \tag{1}
$$
for primes $p$. Moreover $a\not\equiv1\bmod\ell$ at every odd
$\ell\mid M$. To see this, reciprocity with the fixed class modulo
24 reduces (1) to prescribing products of $(p/\ell)$, with a fixed
sign correction per row entry. The matrix of valuation parities
has full row rank, so this linear system is solvable. At every
$\ell\ge5$ either Legendre symbol has a nonzero representative
different from 1. Apply CRT. The constants may be very large.
This step is why the number and exponents of the prime factors are
fixed in advance.

## 3. Transfer to the actual polynomial

Let $b=\lfloor n/p^e\rfloor=1$ or 2 with $p\ge5$. For either band
$e$ is the largest exponent with $p^e\le n$. Modulo $p$ the
cleared polynomial is a nonzero scalar times $Z^{p^e}$ or
$Z^{p^e}(2+Z^{p^e})$, respectively. At a nontrivial odd conductor
the degree of $\Phi_d$ is even and its roots have product 1.
Frobenius preserves the multiset of these roots. Thus the first
band gives a square unit and the second gives the symbol of
$\Phi_d(-2)$, whenever nonzero.

For (1), $-2$ is nonsquare modulo $p$, hence of even order. For
every odd positive $s$, $2^s+1$ is a unit at $p$. Now suppose
$q_i\equiv s_i(w)\bmod (p-1)$ for all $i$. For each nonzero $j$,
$$
 \prod_{0<k\le j}\Phi_{d_k}(-2)=\frac{2^{d_j}+1}3
 \equiv\frac{2^{t_j(w)}+1}3
 =\prod_{0<k\le j} B_k(w)\pmod p .
$$
Inequalities on indices are coordinatewise, with $0<k$ excluding
the zero vector. Induction on $\sum_i j_i$ cancels the proper
factors, which are units. The signs of the individual $R_j$ are
therefore exactly $w$ at this prime. Only one auxiliary tuple is
used per test, regardless of the number of columns.

## 4. Choosing the tests before the signs

Here are the distribution details, including the change needed
for multiple cuts. Take
$$
 e=\left\lfloor 2L/(A\log L)\right\rfloor,\qquad
 P=(T^2/2)^{1/e},\qquad \Delta=P^{9/10}.
$$
For the free matrix take $T=0.95X$. For the cuts, divide $J$ into
$H$ equal cells, use their middle thirds for $J_h$, and take $T$
equal to the left endpoint of the corresponding cell. Uniformly
$P\sim L^A$. For $P<p\le P+\Delta$ the threshold
$\sqrt{2p^e}$ equals $T(1+O(eP^{-1/10}))$. Choose $A$ so large
that this displacement is $o(X/L^{C+1})$. In the first construction
every root is above the threshold. In the second construction all
earlier intervals are below it, and every interval starting with
$J_h$ is above it. The ratios between the endpoints of $I$ and
$T$ ensure $p^e\le m^2<3p^e$ throughout $I$ in both constructions.

In each window we have $\gg \Delta/(\log P)^2$ primes in (1)
such that $v=(p-1)/2$ has no prime factor at most $z=L^4$.
Indeed $v$ is odd and coprime to $M$. For each prime $\ell\le z$
outside $M$, exclude $p\equiv1\bmod\ell$. For squarefree products
$d$ of these primes the simultaneous condition inside (1) is one
reduced class modulo $Md$, with relative density $1/\varphi(d)$.

For clarity, a fixed level $z^{C_0}$ suffices for the lower bound.
Group the primes into $(z^{2^{-i-1}},z^{2^{-i}}]$ for $i\ge0$,
omitting empty groups. Truncate inclusion-exclusion at the even order
$2(i+b)$ and one order lower, giving upper and lower functions
$U_i,V_i$. A lower bound is
$\prod_i U_i-\sum_i(U_i-V_i)\prod_{j\ne i}U_j$, by telescoping
against the true zero-one functions. In the independent density
model the sum of $1/(\ell-1)$ in each group is bounded by an
absolute constant $C'$ by Mertens' theorem, and the probability
of avoiding the group is bounded below. The expected gap is at
most $(C')^{2(i+b)}/(2(i+b))!$. Thus for $b$ fixed sufficiently
large the main term of the lower bound is at least half the
independent product, of order $1/\log z$. Every modulus in the
expansion has $d\le z^{C_0}$ with
$C_0=\sum_{i\ge0}2(i+b)2^{-i}$. Each coefficient costs at most
$O(1+\log\log z)$ by unique factorization into groups.

Use [Perelli–Pintz–Salerno, equation (2) and the theorem on pp. 529–530](https://www.numdam.org/article/ASNSP_1984_4_11_4_529_0.pdf)
with interval exponent $9/10$ and distribution exponent $1/5$.
Taking $A>100(C_0+C+2)$ ensures $Mz^{C_0}<P^{1/10}$. For the
von Mangoldt weights the sum of absolute errors over these moduli
is $O_N(\Delta/(\log P)^N)$ for each fixed $N$. Removing higher
prime powers costs $O(P^{1/10+1/2}(\log P)^2)$ even after summing
over the moduli. With the density calculation this gives the
claimed prime count on dividing by $\log(P+\Delta)$. The fixed
factor $1/\varphi(M)$ is absorbed in the constant.

Select at most $K$ primes in all. Require each $v$ coprime to $U$
and to all previously selected $v$'s. Their product with $U$ has
logarithm $O(L)$, so at each choice at most
$O(L(1+\Delta/L^4))=o(\Delta/(\log P)^2)$ candidates are lost.
Since all auxiliary primes are fixed, each $s_i(w)$ is a unit
modulo every selected $v$ once $X$ is large. Also $s_i(w)$ is odd.
CRT therefore gives a reduced class for each $q_i$ satisfying all
the desired congruences of §3 along with $q_i\equiv b_i\bmod U$.
The common modulus is
$$
 Q=U\prod_s v_s,\qquad \log Q\le(\alpha+Ac+o(1))L .
$$
In the cut construction we use the same classes for every degree.

## 5. Prime factors and safe small moduli

Choose distinct positive constants $t_i$ with $\prod_i t_i^{a_i}=1$
(use $t_1=1$ if $r=1$). Take the first $r-1$ prime factors in
disjoint intervals centered at $t_iX^{1/E}$ of relative radius
$\delta L^{-(C+2)}$, for fixed small $\delta>0$. Then the last
factor must lie near $(m_*/\prod_{i<r}q_i^{a_i})^{1/a_r}$ with
$m_*$ the midpoint of the desired interval. Choose the $t_i$
sufficiently separated so these last intervals stay disjoint from
all the first ones for every $m_*\in I$. A relative radius
$\delta L^{-(C+2)}$ around the last center keeps the product in
that interval, including for the cuts. All endpoints are
$\asymp X^{1/E}$.

For such an interval $(x-h,x]$ apply [Thorner–Zaman, Theorem 1.1
and (1.2)](https://arxiv.org/pdf/2108.10878#page=1) in the reduced
class modulo $Q$. The possible exceptional zero must be retained.
The coefficient $\lambda$ of that theorem is $\gg Q^{-1/2}$,
since in the adverse case the integrand is
$1-t^{\beta_1-1}\gg\min(1,(1-\beta_1)\log x)$ on this interval.
Take $Q\le x^\gamma$ by first choosing $\gamma$ small and then
$\alpha,c$ small. Then $\lambda h/\varphi(Q)\gg
x^{1-3\gamma/2} L^{-(C+2)}$ exceeds $x^{32/37+1/50}$.
The denominator in the exponential error is at most
$\gamma\log x+o(\log x)$, so the relative error is less than
$1/2$ for sufficiently small fixed $\gamma$. This gives at least
$X^{1/E-\epsilon/r}$ primes in every box, decreasing $\gamma$
again if necessary. These bounds hold for each reduced class
separately, with no need to sum remainder terms over matrices.
Disjoint boxes and unique factorization give the counts in §1.

To arrange the small-prime option, set $Y_0=c_1\sqrt L$ and
$Z_0=c_1 L$. First pass to a subinterval of $J$ on which the
leading digits $b_p$ of $m^2$ at odd primes $p\le Y_0$ are fixed.
There are $O(\sum_{p\le Y_0}p)=O(L)$ endpoints, since $m^2$
changes by a factor less than two. Thus an open interval of length
$\gg |J|/L$ works, and we use the argument with $C+2$ from the outset.
For each such $p$ factor $\sum_{k=1}^{b_p}Z^k/k$ over $\mathbb F_p$
and include in $U$ the factor $p$ and all $p^f-1$ for irreducible
degrees $f$ of its factors. Also include $2$ and for all odd primes
$p\le Z_0$ include $p$ and $p^f-1$ for $1\le f\le B$.
The logarithm of the resulting lcm is
$\ll Y_0^2+B^2 Z_0$ by $\sum_{p\le y}\log p\ll y$. Choose $c_1$
small and every $b_i$ equal to 1.

Indeed the reduction of $A_n$ at a covered prime is a nonzero
scalar times the indicated polynomial at $Z^{p^{\lfloor\log_p n\rfloor}}$
with the actual leading digit. The scalar disappears in $R_j$
since $p-1\mid\varphi(d_j)$. Frobenius permutes the primitive roots.
At a root $z$ of the short polynomial, $\Phi_{d_j}(z)=1$.
For $z=0$ this is the constant term, and for $z=1$ use
$q_i\equiv1\bmod p$. Otherwise $z^{q_i}=z$ for all $i$, and the
divisor formula for $\Phi_{d_j}(z)$ has equal nonzero terms
$z-1$ with total exponent zero. Leading coefficients disappear by
the same scalar argument, proving $R_j\equiv1\bmod p$.

## 6. Consequences for cancellation

For one degree choose the first $K-1$ rows by cycling through all
even-weight vectors of length $D$, and take any odd row last.
Each nonempty proper subproduct is detected at least
$(K-1)/2-O_D(1)$ times among the first rows. Indeed only the
zero vector and the all-ones vector annihilate the even subspace.
The full product has positive symbol on all those tests and on
the covered small tests. The last test detects it. Thus even
extensive evidence for every proper product can leave the one
required direction untested. The last test gives the symmetric
group via the existing [second-band result](../../Yamamura/Research/OddSquareReduction.lean).
In the repeated construction with identity blocks the product at
each degree is also detected.

For either full-rank matrix let $w$ be the positive squarefree
representative of any nonempty product of the indicated $R_j(n)$.
Each resultant is positive by conjugate pairing and nonvanishing.
The tests give $w>1$. All primes in $(0.7X^2,0.8X^2)$ are
simultaneously in the first band, so $w$ has symbol $+1$ there.
If $w\le X^\eta$, apply the same progression estimate of §5 in
this interval to a reduced class modulo $4w$ with $(w/p)=-1$.
Such a class exists by the nontrivial quadratic character of
$\mathbb Q(\sqrt w)$. For sufficiently small absolute $\eta$ this
gives a contradiction. Thus every such product has $w>X^\eta$,
which proves the deletion assertion by taking the support of $w$.
In particular the matrices have full rank on valuations above
$\kappa\log X$ for a sufficiently small absolute $\kappa>0$.

## 7. Two exact semiprime examples

Run `python3 Yamamura/Research/check_conductor_sign_matrices.py`
with CPython 3.12.16, assertions enabled. The
[standard library script](../../Yamamura/Research/check_conductor_sign_matrices.py)
uses $X=\lfloor\sqrt{(8/5)2^{3072}}\rfloor+1$ and
$Y=\lfloor1.01X\rfloor$. It checks two 463-digit roots $ua,ub$
with $u<a<b$ all 769-bit primes. For each proposed factor $q$
it verifies $2^{386}\mid q-1$, $q<2^{772}$ and
$t^{(q-1)/2}=-1\bmod q$ for a displayed witness in the code.
At every prime factor of $q$ the order of $t$ contains the full
2-part of $q-1$, proving primality. Smaller test primes are checked
by trial division.

The eight columns have indices $u^i v^j$ ordered by $3j+i=1,\ldots,8$
with $0\le i,j\le2$ and $v=a$ or $b$. The script uses both binary
differences of prefix symbols and modular division by proper
divisor values to obtain the individual symbols.

* Both degrees are strictly in the third dyadic quarter. All 33
  primes from 5 through 3000 whose second band intersects
  $[X^2,Y^2]$ give zero bits in the second-band formula at both
  roots. Some bands need only meet the interval.
* Nine common primes from 24888503 to 24897359 have exponent 125.
  At each of them all 256 sign rows occur already on the grid of
  odd factor residues $5\le u'\le39$, $5\le v'\le599$.
  These grid coordinates are only residues. Primality certificates
  are supplied for the two actual roots.
* The first seven common rows are $e_i+e_8$ for $1\le i\le7$
  in both degrees. Exactly the full product is missed among the
  255 nonempty products at each degree. The final two rows are
  $0,e_8$ at the first degree and $e_8,0$ at the second.
  Thus both degrees have a witness for the symmetric group.
* The nine common rows have joint rank nine in sixteen columns.
  Eight further primes between 10067 and 78059 are in the first
  band for the smaller degree and the second band for the larger.
  The script checks that all 65535 nonempty products now have a
  negative test, even with $u$ and $u^2$ each occurring twice.

These are finite consequences of the congruence in §3. The constants
or thresholds of the asymptotic results are not inferred from them.
No part of the analytic proof or the numerical example is declared
formal. The first open step is still to exclude the full product
relation at a **prescribed** residual root. The ability to choose
the prime factors in §5 is essential. Neither computed root is
residual, and a square sign on a finite list cannot establish
membership in the residual set.

## 8. Allowing the conductor count to grow

There is a tradeoff between the size of a test prime and the number
of columns. Put $V=\sqrt L$. For an absolute sufficiently small
$c_0>0$ allow the prime-factor exponents and their number to depend
on $X$, subject to
$$
              E D\le c_0\log L .
$$
For example one may use a prime power with exponent up to a small
constant times $\sqrt{\log\log X}$. For squarefree roots of $r$
prime factors the bound is $r(3^r-1)\le c_0\log\log X$.

Fix $0<\epsilon<1$, $B$ and $C$ as in §1. The free-matrix and
repeated-conductor conclusions still hold, with the following
parameters and uniform counts.

* Use $K=\lfloor cV/E\rfloor$, $\log p_s\sim V$ and $U\le X^{\alpha/E}$
  with $c,\alpha>0$ sufficiently small depending on the fixed data.
* There are at least $X^{(1-\epsilon)r/E}$ roots for each matrix,
  and at least $X^{(1-\epsilon)/E}$ choices of the last prime in
  each of the $\lfloor K/D\rfloor$ intervals in the repeated case.
* In the small-prime option replace the two bounds by
  $c_1\sqrt{L/E}$ and $c_1L/E$ respectively. The deletion assertion
  in §6 is unchanged.

We prove the uniform estimates here. Choose the first $r2^D$ primes
at least five as the auxiliary primes. The largest is at most
$\exp(O(D))$ by the prime number theorem. Each index is at most
$\exp(O(ED))$, and $\log B_j(w)\le t_j(w)\log 3$. Hence
$\log M\le \exp(O(ED))\le V^{1/6}$ by reducing $c_0$. In particular
the auxiliary primes are below $L^4$. Section 2 gives the same
residue class construction for each $X$.

Use the thresholds of §4, now with $e=\lfloor2V\rfloor$,
$P=(T^2/2)^{1/e}$ and $\Delta=P/L^{C+6}$. Then
$\log P=V+O(1)$ and the boundary displacement is negligible even
after increasing $C$ by two for the small-prime option. We need to
sieve the primes in this window with a growing initial modulus.
We give the details because using an absolute error term for a
single class in a very biased progression could lose the main term.

**Keeping the exceptional term common.** Write $z=L^4$ and
$D_0=z^{C_0}$ for the level from §4. Ask whether for some
$d\le D_0$ the modulus $Md$ has a nonprincipal real character with
a real zero $\beta>1-V^{-1/2}$. If so, choose one such character
and its primitive conductor $f$. Replace $M$ by
$M'=\operatorname{lcm}(M,f)$, so that
$\log M'\le V^{1/6}+O(\log L)$. Extend the class in (1) to a
reduced class modulo $M'$ different from 1 at every new odd prime.
This is possible by CRT. At primes already dividing $M$ take any
unit lift. The extension preserves every sign. If there is no such
zero keep $M'=M$ and the original class.

In the first case the induced character with conductor $f$ has
the same zero at **every** multiple $Q$ of $M'$ up to
$M'\exp(V^{1/3})$. The added Euler factors are nonzero at $\beta$.
Since $13\log Q<V^{1/2}$ for large $V$, the uniqueness region in
[Thorner–Zaman §1.1](https://arxiv.org/pdf/2108.10878#page=1)
makes this the exceptional zero for each such modulus.
Consequently the factor $\lambda$ of their Theorem 1.1 is identical
on all classes extending the chosen class, within each window.
It is $\gg (M')^{-1/2}$ by (1.2) at modulus $M'$. In the second
case set $\lambda=1$. For each modulus $M'd$, $d\le D_0$, the
true factor in this case differs from 1 by $O(\exp(-\sqrt V/2))$,
directly by integration.

For all $Q=M'd$ in the sieve the weighted count for the simultaneous
class is therefore
$$
 \frac{\lambda\Delta}{\varphi(Q)}
       \left(1+O(\exp(-c_2\sqrt V))\right)
$$
with an absolute $c_2>0$. Indeed $\lambda\Delta/\varphi(Q)$ is
$P^{1-o(1)}$ and $\log((P+\Delta)/\Delta)=O_C(\log L)$.
The denominator in the exponent of Theorem 1.1 is
$O(V^{2/5}(\log V)^{1/5})$. This gives the stated relative error
even in the first case. The level and all sieve coefficient losses
are at most polynomial in $V$. Apply §4 omitting the primes of
$M'$ to retain at least
$$
           \gg \frac{\lambda\Delta}{\varphi(M')\log z}
$$
in logarithmic prime weight. Omitting more primes from the sieve
only increases its independent density lower bound.

**Avoiding prior factors.** There are $O(L)$ primes dividing $U$
or any earlier $v_s$. For a prime $z<\ell\le\exp(V^{1/3})$ from
this list, no removal is needed if $\ell\mid M'$. Otherwise apply
the same theorem modulo $M'\ell$ with the added condition
$p\equiv1\bmod\ell$. In the first case the common exceptional
factor persists. In the second case the actual factor is at most
2 and at least a constant times $(M'\ell)^{-1/2}$ by (1.2),
sufficient for the size hypothesis. Thus the cost is
$O(\lambda\Delta/(\varphi(M')(\ell-1)))$ in both cases.
This totals $O(L/z)$ times the unsifted main term. For larger
$\ell$ even the trivial total
$O(LV(1+\Delta\exp(-V^{1/3})))$ is negligible by the bound on
$\log M'$ and the lower bound for $\lambda$. This proves the
greedy choice of all tests with pairwise coprime $v_s$.

**Uniform boxes.** We have
$\log(U\prod_s v_s)\le(\alpha+c+o(1))L/E$.
To make the boxes in §5 uniform take $r-1$ equally spaced numbers
in $[1,2]$ and one last number 4, then divide all by their weighted
geometric mean with weights $a_i/E$. For $r=1$ use 1. All resulting
centers in units of $X^{1/E}$ are bounded above and away from zero.
The gap between distinct initial centers is $\gg 1/r$.
Their relative radii in §5 change any powered product by
$O(E L^{-(C+2)})$, smaller than the available relative length in
each cell. The last center remains separated since $m_*/X\le1.01$.
Now $\log x=L/E+O(1)$, $E=O(\log L)$ and $\log(x/h)=O_C(\log L)$
in the prime progression estimate of §5. Choosing $\gamma$ small
in terms of $\epsilon$ gives at least $X^{(1-\epsilon)/E}$ choices
in each box. This proves both counts. The same proof with the
smaller local cutoffs costs $O((c_1^2+B^2c_1)L/E)$ in $\log U$,
which fits the new budget. The common first band used to delete
small supports is independent of the number of columns.
