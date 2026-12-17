# Many independent tests of divisors at the zero shift

For [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
[ZeroShiftDetector.lean](../../Yamamura/Research/ZeroShiftDetector.lean)
proves the finite test in §2 and a tower. The supply and rank
arguments are **paper candidates**. We specify the analytic input from
[#946, (4) and (8)](https://github.com/porarrirr/yamamura-conjecture/blob/ac4dedfc412cf2f0e7ab9a6edeb11e136e190166/research/strategies/one-shift-rigidity.md)
in §3. That input is itself a paper argument. The rank step from a
given set of tests in §§4–5 is independent of that input. Sections 1–5 use no GRH
hypothesis or growing Kummer field. Section 6 labels the additional
zero hypotheses used there.

## 1. What is separated

Let $X$ be sufficiently large, $X\le m\le1.01X$ odd, $n=m^2$,
$P=(\log X)^{1/3}$, $L=\log P$. Use the same integer polynomial
$A_n=\operatorname{lcm}(1,\ldots,n)F_n$ at every length, and put
$$
 R_a=\operatorname{Res}(\Phi_a,A_n),\qquad
 V_s=\prod_{a\mid s,\ a>1}R_a\qquad(1<s\mid n).
$$
There exist fixed positive $\theta,\kappa,\delta$ and an integer $C$
such that the following holds. Set
$$
 \mathcal Q=\{q\ \text{prime}: P^\theta<q\le P^{1-\theta}\}.
 \qquad \text{Assume}\quad
 \sum_{\substack{q\in\mathcal Q\\q\nmid m}}\frac1q<\kappa .       \tag{1}
$$

* There are $\gg P/L^3$ second-band primes $p\in(P,2P]$ with
  $(V_n/p)=-1$. Each gives the symmetric group for $m^2$ and all
  $(mp^j)^2$ with $j\ge0$. There is no condition at 3 on $m$.
* Use **only those negative tests** as rows. Use as columns just
  $V_s$ for $1<s\mid n$ where $n/s$ is supported on at most $C$
  distinct primes of $\mathcal Q$. The matrix of negative-symbol
  bits has binary rank $\gg P^{1/2+\delta}$. One can include $V_n$
  among that many independent columns. If $m$ is squarefree at
  $\mathcal Q$, the columns used even satisfy $n/s\le P^C$ after
  enlarging $C$.
* More precisely, there are that many rows such that for **each**
  chosen row a product of at most $2^C$ allowed columns has a
  negative sign on that row alone. Thus all sign vectors on those
  rows can be produced by products of the allowed columns. Independence
  implies the same rank lower bound on rational squareclasses, hence
  on the full conductor matrix of valuation parities.

These conclusions address a prescribed composite root with many
prime divisors in an interval. For example the odd multiples of
$\prod_{q\in\mathcal Q}q$ supply $X^{1-o(1)}$ such roots in every
large interval in the statement, also if we require $3\nmid m$.
The product has logarithm $O(P^{1-\theta})$. Taking
$X=\sqrt{(8/5)2^k}$ puts the entire interval inside the binary third
quarter. Condition (1) cannot hold for all large prime roots, and
there are many composite roots outside its scope.

[PR #961](https://github.com/porarrirr/yamamura-conjecture/blob/598b7d68e9e8a08f4b8302d7f82bd30b40784c9b/research/strategies/scaled-divisor-signs.md)
bounds the rank over **all** divisors pointwise and treats top
groups with an exceptional set. Its unrestricted rank bound can
exceed ours. Our claim restricts both rows and columns and includes
the full product without exceptions under (1).
[PR #965](https://github.com/porarrirr/yamamura-conjecture/blob/e7f1e1d627efb0a89d13e3149bcea52631d15f3e/research/strategies/large-integer-shifts.md)
uses nonzero small exponents on the auxiliary primes. Here every
usable prime divides the root itself. We adapt the box average from
[#962, §5](https://github.com/porarrirr/yamamura-conjecture/blob/28a05b48cb36bd474bb80b34159f32a9d5979a16/research/strategies/sparse-band-decoding.md).
The new step is to realize all its needed corners **by actual divisors
of the same square**, with all other rows cancelling in pairs.

## 2. A fourth root at the full length

Require
$$
 p=8v+1,\quad v\ \text{odd},\quad p\equiv2\bmod3,\quad
 2^{2v}=-1\bmod p,\qquad v\mid n .                        \tag{2}
$$
If $s$ is any odd multiple of $v$, then $z=2^s$ satisfies $z^2=-1$.
The sign of $1+z$ follows from
$$
 (1+z)^{4v}=(2z)^{2v}=(-1)(-1)^v=1.
$$
Since $(3/p)=-1$ by reciprocity, $3(1+2^s)$ is a nonsquare unit.
These are the Lean statements `fourth` and `negative`. At $s=n$ and
$2p^e\le n<3p^e$, $e\ge1$, `detects` applies. The existing
[Detects.tower](../../Yamamura/Research/OddSquareCriterion.lean)
then gives both group and discriminant conclusions. The Lean example
uses $m=1284605$, $p=953$, $v=119$, $e=4$.

For any $1<s\mid n$, in the second band $A_n$ reduces to
$c(Z+Z^2/2)^{p^e}$ with $c=\operatorname{lcm}(1,\ldots,n)/p^e$
a unit, by keeping just the two maximal-denominator terms.
Taking the resultant with $G_s=1+Z+\cdots+Z^{s-1}$ and using
$G_s(-2)=(2^s+1)/3$ gives
$$
 V_s\equiv c^{s-1}\big(2^{1-s}(2^s+1)/3\big)^{p^e}\bmod p .
$$
The monic first argument allows reduction even when $p\mid s$.
Consequently the symbol is that of $3(1+2^s)$. By (2) the order of
2 is $4d$ with $d\mid v$ odd. In particular $2^s=-1$ is impossible
for **every odd** $s$, since it requires $2d\mid s$. All entries
are units. The sign maps are thus homomorphisms on the group of
products modulo squares generated by the indicated columns.

## 3. Obtaining many different orders

For clarity, the exact prime input used from #946 is as follows.
Use its weight $W(y)=\sum_j\psi(L(T/\log y-j))$, where
$T=\log(X^2/(5/2))$, $\psi$ is a fixed smooth nonzero function
between 0 and 1 supported in $(-1/20,1/20)$, and
$\beta=L^{-1}\int\psi$. Its positive support in $(P,2P]$ is
in the common second band. Let
$$
 \mathcal A=\{p\text{ prime}: P<p\le2P,\ p\equiv41\bmod48,\
                      2^{(p-1)/4}=-1\bmod p\}.
$$
For some fixed $\nu>0$ we use, for every fixed $B>0$,
$$
 \sum_{\substack{h\le P^\nu\\(h,6)=1}}
 \left|\sum_{\substack{p\in\mathcal A\\p\equiv1\bmod h}}
  W(p)\log p-\frac{\beta P}{2\varphi(48)\varphi(h)}\right|
 \ll_B P/L^B .                                             \tag{3}
$$
This is the **fixed** modulus case of the distribution argument
of #946 §§3–5. It uses $K=\mathbb Q(\zeta_8)$,
$H=K(2^{1/4})$, $M=48$, the class $41$ and the nonidentity element
of $\operatorname{Gal}(H/K)$. The earlier root application was for
a larger 2-part. Its distribution proof only needs $M$ divisible by
the conductor of $K$ and a reduced class acting trivially on $K$.
Indeed $H\cap\mathbb Q^{\rm ab}=K$ since $[H:K]=2$ and
$\mathbb Q(2^{1/4})$ is not Galois. Every such $p$ splits completely
in $K$ and all four primes over it have the same relative Frobenius.
It is nontrivial exactly when $(2^{1/4})^{p-1}=-1\bmod p$.
Dividing the ideal count by four gives (3). In addition we use the
integer estimate (8) there, for fixed $\lambda>0$ and $h\le P^{1-\lambda}$,
$$
 \sum_{P<y\le2P,\ y\equiv a\bmod h}W(y)
       =\beta P/h + O_\lambda(P^{1-\nu_\lambda}/h),\qquad \nu_\lambda>0.
 \tag{4}
$$

Here are the sieving details and the extra deletion needed for rank.
Write $z=P^\theta$. The elementary upper and lower polynomials
of [#945, §2](https://github.com/porarrirr/yamamura-conjecture/blob/e8db6763b0f1adc659a99559a061c175aec15cbc/research/strategies/signed-band-concentration.md)
use squarefree moduli up to $z^{C_0}$ with coefficients
$O(1+\log\log P)$ for an absolute $C_0$. For local forbidden
densities at most $2/r$ at primes $r\ge5$ they give absolute
multiples of the independent survival product. Briefly, group
$r$ in $(z^{2^{-i-1}},z^{2^{-i}}]$. Each density sum is bounded
by Mertens. Use the even truncation $2(i+c)$ of inclusion-exclusion
for the upper and the preceding odd one for the lower. From the
product of uppers subtract the sum of each gap times the other
uppers. The relative gaps in expectation are summable, arbitrarily
small for large fixed $c$, by the factorial denominators. The level
exponent $\sum_i2(i+c)2^{-i}$ is fixed.

For $p\in\mathcal A$, $v=(p-1)/8$ is coprime to 6. Sieve away
$r\mid v$ for $5\le r\le z$ with density $1/(r-1)$ in (3).
Choose $\theta C_0<\nu$. The total weight $W$ remaining is
$\gg\beta P/(\theta L^2)$, with an absolute lower constant, by
Mertens and division by $\log(2P)$. We remove the following.

1. Repeated prime factors of $v$ cost $O(P/z+\sqrt P)$ by counting
   multiples of squares. If a prime exceeds $P^{1-\theta}$ then
   roughness forces $v$ itself to be prime. For this case use (4)
   with $p\equiv1\bmod8$, forbidding $0,1\bmod r$ up to a small
   **fixed** power of $P$, independent of $\theta$. This costs
   $O(\beta P/L^2)$ since both $p$ and $v$ are prime. Choose
   $\theta<1/20$ sufficiently small to absorb the loss.
2. For $q\in\mathcal Q$ with $q\nmid m$, sieve the integers
   $p\equiv1\bmod 8q$, again forbidding $0,1\bmod r$ but now only
   up to $P^\xi$ with $0<\xi<\theta/(3C_0)$. Every remaining $p$
   with $q\mid v$ passes, since all factors of $v$ exceed $z$.
   The weight is $\ll_\theta\beta P/(qL^2)$. In both upper sieves
   (4) applies with $\lambda=\theta/2$ or larger, and summing the
   error costs at most a polylogarithmic factor times
   $P^{1-\nu_\lambda}/q$ (take $q=1$ above), by
   $\sum_{a\le P}2^{\omega(a)}/a\ll L^2$. Choose $\kappa$ small.
3. Remove $v$ with any divisor $w$ in
   $[P^{1/2-\eta},P^{1/2+\eta}]$ for a sufficiently small
   $0<\eta<1/10$. For fixed $w$ the same upper bound applies
   with $w$ in place of $q$ because $w$ is rough. On a dyadic
   interval $[D,2D]$ here there are $O_\theta(D/L)$ rough choices
   by the one-class upper sieve on integers, decreasing $\xi$ if
   needed. Their reciprocal sum over this range is therefore
   $O_\theta(\eta+1/L)$. Choose $\eta$ after $\theta$.
4. If $d=\operatorname{ord}_p(2)/4<P^{1/2-\eta}$, then $p$ divides
   $\prod_{1\le j\le4P^{1/2-\eta}}(2^j-1)$. Its logarithm is
   $O(P^{1-2\eta})$, a negligible loss.

We retain $\gg P/L^3$ primes satisfying (2), with $v$ squarefree
supported on $\mathcal Q\cap\{q:q\mid m\}$, and
$d>P^{1/2+\eta}$. This already proves the full-product assertion.
We will make one more negligible deletion **before** choosing distinct
$d$ in §4.

## 4. Realizing residues by deleting a bounded number of primes

Take $\kappa<\tfrac14\log(3/2)$. The reciprocal sum over primes
dividing $m$ between $P^{2\theta}$ and $P^{3\theta}$ is bounded
below by a constant, by (1) and Mertens. Pigeonhole among $O(L)$
dyadic intervals and then the two classes modulo 4. This gives a set
$\mathcal R$ of $\gg Y/L$ prime divisors of $m$, all in one class
modulo 4 and all in $[Y,2Y]\cap\mathcal Q$, with
$Y\ge P^{2\theta}/2$ and $Y\le P^{3\theta}$.

Put $k=\lceil2/\theta\rceil$, $\gamma=\theta/(8k)$, and take an
even integer $h>3/\gamma$. Split $\mathcal R$ into $h$ disjoint
parts $\mathcal R_i$ of sizes $M_i\gg_\theta Y/L$. For each part
the multiplicative large sieve gives
$$
 \sum_{a\le P}\sum_{\chi\bmod a}^{*}
 \left|\sum_{r\in\mathcal R_i}\chi(r)\right|^{2k}
 \ll ((2Y)^k+P^2) k! M_i^k .                              \tag{5}
$$
Here the star means primitive characters. Indeed apply the
[large sieve for characters](https://personal.science.psu.edu/rcv4/LargeSieve.pdf)
to the coefficients counting ordered products of $k$ primes from
this part. They sum to $M_i^k$ and each is at most $k!$ by unique
factorization. A logarithm on the $P^2$ term is also harmless.

Mark any conductor $a>1$ with a primitive character whose sum exceeds
$M_i P^{-\gamma}$ in absolute value in at least one part. Since
$Y^k\gg P^4$, there are at most
$O_\theta(P^{2k\gamma} L^k)<P^{\theta/2}$ marked conductors.
Whenever one divides $d$ it exceeds $P^\theta$ by roughness, and
$p\equiv1\bmod a$. Hence we discard at most $O(P^{1-\theta/2})$
test primes to avoid all such divisors. This step counts primes
with multiplicity and is done before thinning by order.

On each remaining $d$ the following holds:
$$
 \left\{\prod_{i=1}^h r_i\bmod d:
    r_i\in\mathcal R_i,\ r_i\nmid d\right\}
       =(\mathbb Z/d)^\times .                              \tag{6}
$$
For each nonprincipal character of this group the inducing primitive
character has unmarked conductor $a\mid d$. Removing the primes
dividing $d$ costs $O_\theta(1)$ terms per part. Its normalized
mean on each remaining part is at most $2P^{-\gamma}$ in absolute
value. For independent draws, character orthogonality gives the
probability of each prescribed unit as
$$
 \frac{1+O(\varphi(d)(2P^{-\gamma})^h)}{\varphi(d)}>0 .
$$
This proves (6). Every product $u$ in it is squarefree, divides $m$
and is $1\bmod4$. Disjoint parts ensure that a prime cannot be used
twice. The ability to use a bounded number of factors comes from
taking a power saving, rather than just constant cancellation,
in the definition of marked conductors.

We have $\gg P/L^3$ primes left. A single $d>P^{1/2+\eta}$ occurs
at most $O(P^{1/2-\eta})$ times since $4d\mid p-1$. Keep one prime
per distinct $d$, then keep a most frequent value $j=\omega(d)$.
We have $1\le j\le 1/\theta$, with all these $d$ squarefree. This
leaves $\gg P^{1/2+\eta}/L^3$ rows, more than required with
$\delta=\eta/2$. Their sets of prime factors are pairwise
incomparable under inclusion.

## 5. Isolating a row over the binary field

Fix a retained row $p$ with its $d$. Write
$$
 B_d=\prod_{q\mid d,\ q\ \mathrm{prime}} q^{v_q(n)},\qquad
 s=\frac{n}{B_d u},                                      \tag{7}
$$
with $u$ chosen by (6). These are divisors of $n$ larger than 1
since $u\mid m$ and $(u,d)=1$. The quotient $n/s$ uses at most
$j+h$ distinct primes and is at most $P^{2+h}$ if $m$ is squarefree
at $\mathcal Q$. We can take $C=h+\lceil1/\theta\rceil+2$.
All $s$ have the same residue modulo 4, and their residues modulo
$d$ run over **all units**, since $n/B_d$ is a unit there.

For each other row with odd order part $d'$ and each prime
$q\mid d'$ outside $d$, the residue $s\bmod q$ is fixed at zero.
This uses $q\mid m$, so even when $u$ takes away a factor $q$ there
is another copy left in $n=m^2$. Thus the other row's sign depends
only on the coordinates of $s$ indexed by primes of $\gcd(d,d')$,
a proper subset of those of $d$. This holds independently of which
representative $u$ was used for a given unit vector.

It remains to find a box, two residues per coordinate, on which
the product of the signs for $p$ over all $2^j$ corners equals
$-1$. Initially draw the two residues at each prime $q\mid d$
independently and uniformly **including zero**, with the fixed
residue modulo 4. Write $\chi$ for the Legendre symbol at $p$.
By CRT the values of $2^s$ at the corners are
$$
 a Z\prod_{i\in I} b_i,\qquad I\subseteq\{1,\dots,j\}.
$$
Here $a$ is fixed and nonzero, $Z$ is uniform in the subgroup of
order $d$, and the ratios $b_i$ are independent uniform elements
of the subgroups of the distinct prime orders $q_i\mid d$,
independent of $Z$. Indeed the CRT directions act with exactly
these orders since $\operatorname{ord}_p(2)=4d$, and first coordinates
and differences are independent. The probability that some $b_i=1$
is at most $jP^{-\theta}$. Otherwise the subset products are distinct
by coprimality.

Conditional on such ratios, substitute $Z=x^{(p-1)/d}$ with
$x$ uniform on $\mathbb F_p^\times$. The constant 3 occurs an even
number of times. The product of the symbols at the corners is
the character of the polynomial
$$
 \prod_{I\subseteq\{1,\dots,j\}}
 \left(1+a x^{(p-1)/d}\prod_{i\in I}b_i\right).
$$
It has simple roots, since each binomial is separable and two
different binomials share no root. By the
[Weil character-sum bound, Theorem 3.7](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14),
its normalized character sum has magnitude
$O(2^j\sqrt p/d)=O_\theta(P^{-\eta})$, including the correction at
$x=0$. Thus the absolute value of the mean over all boxes is $o(1)$.
Each sign is nonzero at our odd exponents. The probability that
**any** of the $2j$ original coordinates was zero is at most
$2jP^{-\theta}=o(1)$. Consequently there is a box with all
coordinates units and product $-1$.

Realize every corner by (7). In every other row the signs in this
box occur in identical pairs along a missing coordinate. Their
product is $+1$. The product column therefore has a single 1 in
the desired row. Repeating gives the identity matrix by binary
column additions. This proves the assertion, including the choice
of $V_n$ as a basis member since its column consists of ones.
All $R_a$ are positive by nonvanishing and conjugate pairing, so
independence of these signs forces independence of valuation parity
columns over $\mathbb F_2$. The testing primes themselves have
valuation **zero**.

## 6. Restricting to conductors divisible by a large prime square

Here is a further application of the same construction, using the
support estimates in [#966, §§2–4](https://github.com/porarrirr/yamamura-conjecture/blob/2f315afb73873f83237e7e792b9e85cd86d7923a/research/strategies/large-conductor-support.md).
In addition to (1), suppose $R$ is a prime with $R^a\parallel m$,
$R>P$, and
$$
 R\equiv 2\bmod q\qquad(q\in\mathcal Q,\ q\mid m).
 \tag{8}
$$
Then the same selected rows have full row rank on just the products
$$
 U_s=V_s/V_{s/R}
     =\prod_{b\mid s,\ R^{2a}\mid b} R_b ,
$$
using lengths (7). All such lengths retain $R^{2a}$.
If $R^a\ge m^{1/2+\epsilon}$ for a fixed $\epsilon>0$, **under RH
and GRH for primitive real quadratic characters** the rank
$\gg P^{1/2+\delta}$ of these products also survives in the actual
valuation parities restricted to primes **above $n$**. This is a
rank statement about the upper conductors. The full product $V_n$
includes lower conductors, so the same prime threshold for its odd
valuation does not follow.

For the sign assertion use $x=s/R$. Its coordinates again run over
all units modulo $d$, with a fixed class modulo 4. In another
row the missing-coordinate argument still holds, since $R$ divides
none of the odd orders. Write $2^x=a_0Z$ in the target row as
in §5. Then $2^s=a_0^R Z^2$ by (8). At a corner with multiplier
$b_I=\prod_{i\in I}b_i$ the two factors in the symbol are
$$
 1+a_0 b_I Z,\qquad 1+a_0^R b_I^2 Z^2 .
$$
For distinct $b_I$ the quadratic binomials have disjoint simple
roots since squaring permutes the group of odd order $d$. After
$Z=y^{(p-1)/d}$ they have $2^{j+1}(p-1)/d$ distinct simple roots
in total. The linear binomials cover at most half of these. Therefore
the complete product is not a square even over the algebraic closure.
The Weil estimate with three times the degree bound of §5 proves the
same cancellation, and hence the same row isolation.

For the large-prime conclusion, take $N=n$ and $B=R^{2a}$ in #966.
The unit group is cyclic, and $B\ge n^{1/2+\epsilon}$. To see the
support bound directly, any prime $\ell\le n$ outside $B$ dividing
one of these upper resultants has
$f=\operatorname{ord}_{B}(\ell)<\min(\ell,n/\ell)$.
Indeed the reduction of $A_n$ is a scalar times a Frobenius power
of $\sum_{i=1}^b Z^i/i$, $b=\lfloor n/\ell^e\rfloor$,
$\ell^e\le n<\ell^{e+1}$. A common nonzero root with a cyclotomic
factor yields a primitive $B$th root by taking a power, so $f\le b-1$.
For fixed $f\mid\varphi(B)$ there are at most $f$ possible residues
both for these primes and for all their pairwise products. If $H_f$
counts the primes, unique factorization gives
$$
 H_f\le n/B+f,\qquad H_f^2\le2(n^2/(Bf)+f).
$$
Use the first through $f=(n^2/B)^{1/3}$ and the second thereafter,
with $f<\sqrt n$. Summing over $n^{o(1)}$ possible $f$ and adding
$R$ shows that the log weight below or at $n$ is
$O(n^{1/2-\epsilon/3+o(1)})$.

For any nonsquare product of these upper factors, let $D>1$ be
its positive squarefree part. Every prime $p\in(.6n,.9n)$ is a
square-unit test, by the reduction of $A_n$ to a unit times $Z^p$.
Thus $(D/p)=1$ throughout. With fixed nonnegative smooth nonzero
weight supported there after scaling by $n$, the GRH explicit
formula bounds the character sum with $\log p$ weights by
$O(\sqrt n\log(4Dn))$ while the prime number theorem gives a
main term $\asymp n$. This is the fixed-weight argument of
[#965, §7](https://github.com/porarrirr/yamamura-conjecture/blob/e7f1e1d627efb0a89d13e3149bcea52631d15f3e/research/strategies/large-integer-shifts.md).
Hence $\log D\gg\sqrt n$. The support bound below $n$ shows that
$\gg\sqrt n$ of this log weight is above $n$, proving injectivity
on the upper squareclasses.

For example take $M=\prod_{q\in\mathcal Q}q$ and $m=MR$, with
$R\equiv2\bmod M$ prime in $[X/M,1.01X/M]$. Such primes exist
under Dirichlet GRH (here for **all** characters) by the prime
number theorem in progressions since $M=X^{o(1)}$. This gives
$R=m^{1-o(1)}$ and realizes (1) and (8) at every large scale.

## 7. Reproduction and remaining question

Run with Python 3.12.16 (standard library only) and Lean 4.36.0:

~~~sh
python3 Yamamura/Research/check_zero_shift_rank.py
lake build Yamamura.Research.ZeroShiftDetector
python3 scripts/verify.py --report .lake/zero-shift.json
~~~

Let $M$ be the product of all 137 primes from 5 through 799.
Use $R=1+2^{1507}k$ with $k$ odd, $R=2\bmod M$, taking eight
steps in this progression beyond the first $k$ giving
$m=MR\ge319\cdot2^{4096}$. The script proves that this 3,012-bit $R$
is prime by a Proth certificate with base 3. The root is prime to 3 and
$n=m^2$ has 8,209 bits, starting with 110. Search all distinct pairs
$q<r$ of these primes at $p=8qr+1$, requiring primality, the second
band, (2), and order exactly $4qr$. The 12 primes in increasing order
are
$$
 136889,\ 388937,\ 693257,\ 869273,\ 869369,\ 1061849,
 1501673,\ 1502057,\ 1555817,\ 2084009,\ 2421593,\ 2822297 .
$$
All 12 detect the full product. For each target pair the program
uses lengths $n/((qr)^2u)$ with $u=1\bmod4$ a product of two other
primes, searching rectangles via the residues of $u$ at $q,r$.
The exponents of $q,r$ in $m$ are checked to be exactly one for each
selected pair by a gcd test.
The program obtains a $12\times12$ identity both for $V_s$
and separately for the upper products $U_s$, in each case using 48
lengths and multiplying four columns per rectangle. The checks use actual modular
powers and the finite resultant formula. No asymptotic distribution
estimate enters the computation. It certifies the two sign matrices
only, without asserting the large-prime cutoff at this finite degree.

The argument does not apply if (1) fails. In particular no bound
on the size of a list of exceptions in a different test implies
that its individual entries must have this prime support. The
problem for arbitrary residual composite roots is still to produce
a nonsquare $V_n$ despite possible cancellation among its factors.
