# Separating conductor products across odd square degrees

Mathematical research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871)
and [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870).
[Lean statements](../../Yamamura/Research/OddAtomTransfer.lean) and
[finite certificate](../../Yamamura/Research/check_odd_atom_transfer.py).

Write $F_n=1+\sum_{j=1}^n X^j/j$, $L_n=\mathrm{lcm}(1,\ldots,n)$, and
$$
 R_{n,d}=\mathrm{Res}(\Phi_d,L_nF_n),\qquad
 A_d=\Phi_d(-2),\qquad C_d=(2^d+1)/3,\qquad
 V_{n,s}=\prod_{1<d\mid s}R_{n,d}.
$$
Unless stated otherwise, $n$ is an odd square and $d,s>1$ divide $n$.
The squareclass of $V_{n,n}$ is that of the actual discriminant.
For a positive integer $B$ let $b(B)=\prod_{v_r(B)\ \mathrm{odd}}r$.
This is the positive squarefree representative of its rational squareclass.

## Results and scope

1. **One common set of primes.** With $X$ large, take **all** odd squares
   $n\in[X,1.1X]$. In a fixed common second band almost every prime is
   simultaneously nonsingular at every conductor of every one of these degrees.
   This part uses Ford's shifted-prime bound, without a zero hypothesis.
   It makes it possible to work with squarefree representatives even for
   products with arbitrarily many repeated indices.
2. **A restriction on every relation.** Take any set of pairs $(n,d)$ from
   that window, write $R$ and $A$ for the corresponding products of $R_{n,d}$
   and $A_d$, and suppose some $d$ occurs an odd number of times. Then
   $$
       \max(\log b(R),\log b(A))>c X^\delta.                         \tag{1}
   $$
   Here $\delta=1/32$ with the external zero-free theorem below, or $1/2$
   under RH and quadratic Dirichlet GRH. In particular if the product of the
   discriminants of **any nonempty subset** of the degrees is a rational
   square then the product of the corresponding $C_n$ has squarefree part
   $>\exp(cX^\delta)$. The latter constraint on the $C_n$ also holds for
   any nonempty subset of the residual degrees, even without assuming their
   discriminants square. We give a common set of $O(X^\delta)$ tests.
3. **Separating repeated indices.** Under RH and quadratic Dirichlet GRH,
   for every fixed $\epsilon>0$ all but $O_\epsilon(M^\epsilon)$ odd roots
   $m\in[M,1.04M]$ have the following property. At $n=m^2$, every nonempty
   product on indices of sum $\le c_\epsilon(\log M)^2$ is independent of
   the span of **all** packets at **all earlier roots in this interval**.
   It stays outside that span after deleting primes $\le c'M$. The same
   argument gives a different bound for larger, sparse sets of indices.
4. **Finite result.** For 32 consecutive odd roots starting at
   $45\,185\,110\,396\,297\,924\,513$ the valuation parity matrix of all
   4,306 packets, counting occurrences separately and keeping only primes
   above 10,000, has rank 4,306. This includes 66 repeated occurrences.
   Section 6 uses only integer arithmetic and the two leading digits.

The external literature and asymptotic applications are paper arguments.
The Lean theorems include a conditional transfer to the product of actual
discriminants and an unconditional last-degree implication for a given
transition prime. The finite matrix is checked in Python.

[PR #419](https://github.com/porarrirr/yamamura-conjecture/blob/7e3a32057e37fe687680eb20e481d9e9090e0b89/research/strategies/height-free-band-two-selection.md)
counts all singular primes at one degree. Summing its bound over the roots
in the present interval does not give a negligible proportion.
[PR #968](https://github.com/porarrirr/yamamura-conjecture/blob/0e843d166117c7636e464504de569a66a5f903f1/research/strategies/squarefree-cyclotomic-reciprocity.md)
uses two bands at one degree. [PR #973](https://github.com/porarrirr/yamamura-conjecture/pull/973)
also uses Granville for mixed conductors. Here the degree can differ in every
factor. Common tests see a repeated index only modulo two, so the last two
results need primes at which different degrees have different leading digits.

## 1. Characteristic primes and the two reductions

For odd $d>1$ we have $C_d=\prod_{1<e\mid d}A_e$ by evaluating the
geometric sum at $-2$. Apply
[Granville, Acta Arith. 155 (2012), Theorem 1](https://arxiv.org/pdf/1212.6306#page=2)
with $r=2,s=-1$. They are coprime and $2\parallel rs$.
The two possible exceptional indices, 2 and 6, are even.
Thus $C_d$ has an odd valuation at a prime absent from every earlier
odd quotient. This includes $d=3$, where $C_3=3$.
For an alternative using only positive bases, apply the same theorem
to $2^{2d}-1$ for $d>3$. The prime has order $2d$, hence does not
divide $2^d-1$ or 3, and has the required valuation in $C_d$.

The characteristic prime survives in $A_d$ and divides no earlier odd
atom. Taking the largest index proves independence of either family over
$\mathbb F_2$. In particular the product $A$ in (1) is nonsquare after
even repetitions are removed. For products of full degrees one can also
use the largest $n$ directly in the $C_n$ family.

All $R_{n,d}$ are nonzero by the binary monomial argument in
[ActualBinaryResultant.lean](../../Yamamura/Research/ActualBinaryResultant.lean).
Their positivity follows by pairing complex conjugate roots.
If $p\ge5$ and $jp^e\le n<(j+1)p^e$ with $e\ge1$ and $j=1,2$, reduction
of $L_n F_n$ modulo $p$ gives a nonzero scalar times $X^{p^e}$ for $j=1$
and times $(X(X+2))^{p^e}$ for $j=2$. The only surviving denominators
are the multiples of $p^e$. The cyclotomic polynomial is monic of even
degree and constant term one. Its resultant with $X$ equals one and
with $X+2$ equals $A_d$ modulo $p$. A drop in the right degree contributes
only a power of the monic leading coefficient. Frobenius fixes the result.
Consequently, up to a nonzero square, $R_{n,d}$ reduces to $1$ in the
first band and $A_d$ in the second, including the possibility of zero
there. This works also at $p\mid n$. For $V_{n,s}$ the corresponding
second-band test is $C_s$, or equivalently $3(1+2^s)$.

## 2. Simultaneously avoiding all singular primes

Take $I_2=(2X/5,9X/20)$, $I_1=(3X/4,9X/10)$. Each lies strictly inside
the indicated band for every $n\in[X,1.1X]$. We show that the number of
primes in $I_2$ dividing **any** of the $C_{m^2}$, even allowing
$1\le m\le\sqrt{1.1X}$ odd, is
$$
 \ll \frac{X}{(\log X)^{1+\eta}\sqrt{\log\log X}},
 \qquad \eta=1-\frac{1+\log\log 2}{\log 2}>0.                           \tag{2}
$$
Put $L=\log X$. A singular prime has $d=\mathrm{ord}_p(-2)$
dividing both $m^2$ and $p-1$. Split according to $d$.

* For $d\le\sqrt X/L^3$ count the prime divisors of
  $\prod_{j\le\sqrt X/L^3}|(-2)^j-1|$ by taking its logarithm.
  This gives $O(X/L^7)$ primes in $I_2$.
* Write $d=u v^2$ with $u$ squarefree. Then $uv\mid m$ by prime
  exponents, without requiring $\gcd(u,v)=1$. If $d>2\sqrt X L^3$
  then $v>L^3$ and $v^2\mid p-1$. Counting all multiples of those
  squares up to $X$ costs $O(X/L^3)$.
* In the middle range, the smaller of $d,(p-1)/d$ is a divisor of
  $p-1$ in $(\sqrt X/(10L^3),\sqrt X]$ for large $X$.
  Cover this range by $O(\log L)$ intervals $(y,2y]$, with
  $y\le\sqrt X$ and $\log y\asymp L$. By
  [Ford, Ann. of Math. 168 (2008), Theorem 6 and Corollary 2](https://ford126.web.illinois.edu/wwwpapers/hxyz.pdf#page=12),
  with shift $-1$, each costs
  $O(X/(L^{1+\eta}(\log L)^{3/2}))$. This proves (2).

This counts primes once for the whole window. The total weight lost with
logarithmic prime weights is $o(X)$, regardless of how the pairs in (1)
are chosen.

## 3. Uniform detection and the two heights

We use a common zero input for $\zeta$ and all primitive real quadratic
$L$-functions. Assume their nontrivial zeros are in
$\delta\le\Re s\le 1-\delta$. For $\delta=1/32$ this follows from
[Cureton–Thorner, Theorem 1.1](https://hexagonmath.org/2610.00200v2)
and the functional equation, using the factorization of the Dedekind zeta
function of a quadratic field. The $\delta=1/2$ version uses RH and
quadratic Dirichlet GRH. There is no Lean import of these results here.

For fixed smooth nonnegative $w$ of positive integral supported strictly
in either scaled interval $I_j/X$, the smoothed sum
$\sum_k \Lambda(k)\chi(k)w(k/X)$ is
$$
 {\bf1}_{q=1}X\int w + O_w(X^{1-\delta}\log(2q))                    \tag{3}
$$
for the primitive character of conductor $q$, including the zeta case.
For details, start on $\Re s=2$ with the Mellin transform of $w$
and the negative logarithmic derivative. Shift to $\Re s=\delta/2$.
Each unit interval of zero ordinates near $t$ contains
$O(\log(2q(2+|t|)))$ zeros with multiplicities. This follows from the
real part of the completed logarithmic derivative at $2+it$, using
Stirling, the absolutely convergent Euler product there and positivity
of the zero terms. Subtracting the Hadamard logarithmic derivatives at
$2+it$ and $\delta/2+it$ gives the same bound on the new line, with
constant depending on $\delta$. The distant terms are summable with
weight $O((1+|t-\gamma|)^{-2})$ and nearby zeros have horizontal
distance at least $\delta/2$. The pole terms for zeta are bounded there.
Choose horizontal heights in successive unit intervals at distance
$\gg1/\log(2q(2+|t|))$ from ordinates, giving at worst a squared
logarithm. Rapid vertical decay removes these integrals and bounds the
sum of residues at nontrivial zeros by the error in (3).

For any positive nonsquare $x\le\exp(cX^\delta)$ use the primitive
character attached to $b(x)$, of conductor $\le4x$. Choose $c$ sufficiently
small for both weights. Subtract (3) for this character from the zeta
sum. Prime powers of exponent at least two cost $O(\sqrt X\log^2 X)$.
Primes dividing $2x$ cost $O(1+\log x)$. In $I_2$ also discard the
primes of (2). The remaining negative-symbol primes have total logarithmic
weight $\gg X$ in **each** interval. The estimates are uniform in $x$.

In fact one can fix $O(X^\delta)$ primes in each band in advance.
Choose independently and uniformly from all allowed primes. Each $x$
has a fixed positive probability of a negative symbol by the preceding
bound and the prime number theorem. With $C X^\delta$ trials the
probability of missing any $x$ is at most
$\exp(cX^\delta)(1-c_0)^{\lfloor C X^\delta\rfloor}<1$ for large $C$.
Remove duplicates. This is an existence statement for a common test set.

If $b(R)$ is small and exceeds one, a first-band negative symbol for it
contradicts the square-unit reduction of $R$. Thus $b(R)=1$.
If $b(A)$ is also small, it exceeds one by §1, and we have a second-band
negative symbol for it at a prime not dividing $A$. This contradicts
$R$ square and proves (1). For any nonempty set of residual degrees,
every allowed second-band prime sees **each** $C_n$ as a square unit.
So the argument for $b(A)$ applies to their product directly. In particular
after deleting any set of prime coordinates of total logarithmic weight
at most $cX^\delta$, these auxiliary squareclasses are still independent.
This does not assert that such residual degrees exist.

## 4. A prime at the last degree

Now restrict odd roots to $[M,1.04M]$. Put $n=m^2$ and
$$
 J_m=((m-2)^2/2,m^2/2].
$$
For $M$ sufficiently large every prime $p$ here is in the first band for
every earlier root of the interval, and in the second band at $m$.
If $S$ is a nonempty set of indices at $m$ and
$(\prod_{d\in S}A_d/p)=-1$ (Legendre symbol of the product), then
$\prod_{d\in S} R_{m^2,d}$ cannot equal a square times any product
of earlier packets in rational squareclasses. This is the content of
the finite last-degree test, using positivity and the fact that an
integer square in $\mathbb Q$ is an integer square. It allows the same
$d$ on both sides. In contrast, its column is identical at every
degree on nonsingular common second-band rows.

Here is the short-interval estimate used for a simultaneous application.
Assume RH and GRH for primitive real quadratic characters. For one
positive nonsquare integer $B$ with $\log(4B)\le M^{1/3}$, at most
$$
 O(\log^2(4BM))                                                       \tag{4}
$$
of the odd $m$ in the root interval lack a prime $p\in J_m$ with
$(B/p)=-1$. Constants are absolute. The bound is for a fixed $B$,
so we specify the cost of varying it in §5.

**Proof of (4).** Fix a nonnegative smooth function $w$ supported in
$(-1/4,1/4)$ with positive integral. Set $y_m=(m-1)^2/2$, so
$w(M\log(k/y_m))$ is supported inside $J_m$. For either the zeta
character or the primitive character of $b(B)$ write
$$
 W(s)=\int_\mathbb R w(u)e^{su}\,du,\quad
 G(v)=\sum_{\rho=1/2+i\gamma}W(\rho/M)e^{i\gamma v}.
$$
Perform the same Mellin shift as in §3, now to real part $1/16$
with transform $y_m^s W(s/M)/M$. We get
$$
 \sum_k\Lambda(k)\chi(k)w(M\log(k/y_m))
 = {\bf1}_{q=1}\frac{y_m}M W(1/M)
   -\frac{\sqrt{y_m}}M G(\log y_m)
   +O(M^{1/8}\log(2qM)).                                             \tag{5}
$$
Indeed $W((\sigma+it)/M)\ll_A(1+|t|/M)^{-A}$ for $1/16\le\sigma\le2$
by integration by parts. The integral of this majorant over $t$ costs
$O(M)$ for $A>1$. The error is $o(M)$ in the stated range.

On any interval $I$ of length two,
$$
 \int_I |G|^2 \ll M\log^2(2qM),\qquad
 \int_I |G'|^2 \ll M^3\log^2(2qM).                                   \tag{6}
$$
To see this, majorize the integral by a translate of a fixed smooth
compactly supported nonnegative weight at least one on $I$ after
translation. For ordinates in $[j,j+1)$ the sum of absolute coefficients
is $\ll_A\log(2q(2+|j|))(1+|j|/M)^{-A}$. The Fourier transform of
the weight bounds the contribution of two bins by the product of these
bounds times $O((1+|j-k|)^{-2})$. The inequality $2ab\le a^2+b^2$
and summation give the first bound. A derivative costs at most
$1+|j|$ per coefficient and gives the second.

The points $\log y_m$ are separated by $\gg1/M$ and lie in one interval
of length less than one. On disjoint intervals of length $c_1/M$
centered at the points, bound the central value of $|G|^2$ by its
average plus $2\int |G G'|$. By (6) and Cauchy–Schwarz,
$$
 \sum_m |G(\log y_m)|^2\ll M^2\log^2(2qM).
$$
If the prime in (4) is missing, the difference of the two prime sums
in (5) is $O(\log(4B)+\log^2 M)$. The first term covers primes
dividing $2B$. For each exponent $\ge2$ there are $O(1)$ powers in the
support since their spacing there is $\gg M$, and there are $O(\log M)$
exponents. The zeta main term is $\gg M$, so one of the two $G$ values
is $\gg M$ in absolute value. The sum of squares proves (4).

## 5. What passes from one root to many roots

For a given set $S$ of distinct odd indices above one, §1 makes
$B=\prod_{d\in S}A_d$ nonsquare. Since $A_d\le3^{\varphi(d)}$
by the complex root product, $\log B\le(\log 3)\sum_{d\in S}d$.
Take $0<\epsilon\le1$ and $Y=(\epsilon\log M/4)^2$.
The number of sets of distinct positive integers of sum at most $Y$ is at most
$$
 e^{\sqrt Y}\prod_{j\ge1}(1+e^{-j/\sqrt Y})
 \le e^{2\sqrt Y}.
$$
Use $\log(1+u)\le u$ and sum the geometric series. The union bound in
(4) therefore costs $O_\epsilon(M^{\epsilon/2}\log^4 M)=O_\epsilon(M^\epsilon)$
roots. At every other root, **every** such nonempty subset of the actual
conductors is separated from the entire span of earlier packets by §4.
No restriction on earlier indices or the number of earlier degrees is
needed. An alternative is to allow at most $r$ indices, each at most
$M^\theta$, with $r\ge1$ fixed and $0<\theta<1/(r+2)$. There are then
$O_r(M^{r\theta})$ sets, and (4) gives a total exceptional count
$O_{r,\theta}(M^{(r+2)\theta})=o(M)$.

Both conclusions hold after removing valuation coordinates at all primes
$\le c'M$ for a sufficiently small absolute $c'$. Indeed a dependence
after deletion would make the integer product a square times a squarefree
$b$ supported on the removed primes. By the prime number theorem
$\log b\le 2c'M$. All packets are square units throughout the common
first band, so §3 with $X=M^2$ and $\delta=1/2$ forces $b=1$.
Section 4 then gives the contradiction.

For example, at each nonexceptional root choose any family of conductors
of total index at most $Y$. All chosen families **together** are independent
after deletion, by taking the largest root in a putative relation. If a
collection of these roots has square discriminants, each retained prime
with an odd valuation in a selected packet must also have an odd valuation
in another packet **at that same degree**. Thus at least as many distinct
primes above $c'M$ are required for such collisions as there are chosen
packets across the collection. This follows from row rank and does not
assume disjoint support across roots. The argument permits collisions
between the chosen packets and their large-index complements.

## 6. An exact test with repeated conductors

The script uses the first 32 odd roots with $m^2\ge6\cdot2^{128}$.
All satisfy $m^2<7\cdot2^{128}$. The last is
$45\,185\,110\,396\,297\,924\,575$. For each degree, use columns $V_{n,s}$
instead of $R_{n,d}$. The divisibility matrix is unitriangular in increasing
order, separately within each degree. Thus it suffices to rule out any
nonempty product of the $V_{n,s}$ equal to a square times a squarefree
integer supported on primes $\le10\,000$. All assertions about rank are
over $\mathbb F_2$ with a negative symbol represented by 1.

| Tests | Columns | Primes tried | Rows with zeros discarded | Rank |
|---|---:|---:|---:|---:|
| Common first band, $e=6$ | 1,229 small primes | 1,229 | 0 | 1,229 |
| Common second band, $e=6$ | 4,240 distinct lengths | 4,242 | 1 | 4,240 |
| 19 individual transitions, $e=1$ | 66 repeated lengths in total | 92 | 0 | 66 in total |

* For $j=1,2$ use consecutive primes from the first satisfying
  $7\cdot2^{128}<(j+1)p^6$ up to the rank certificate, always requiring
  $jp^6\le6\cdot2^{128}$. Last primes were 3,274,153 and 3,106,193.
  In the first band all packets are square units. Full rank on the
  small-prime symbols forces the twisting integer to be one.
* On nonsingular second-band rows every occurrence of length $s$ has the
  symbol of $3(1+2^s)$. Full rank on distinct lengths forces **even total
  multiplicity of each length** in the putative relation.
* Take the last degree occurring in the relation. Each of its selected
  lengths must have appeared earlier. For this degree $n_i$ use primes
  $p\equiv1\bmod 2^{50}$ with $n_{i-1}<2p\le n_i$, checked to put every
  earlier degree in the first band and $n_i$ in the second. Test all
  lengths at this degree that occurred earlier, not merely those in
  the hypothetical relation. The 19 ranks, in order, are
  $2,2,2,2,4,2,10,2,2,2,2,2,2,2,10,2,2,4,10$.
  The other 13 degrees have no earlier lengths. At the last degree a
  nonempty selection therefore has a negative symbol at some transition
  prime, whereas all earlier terms give square units. No later degree
  is used. This rules out the relation.

Every prime in the common tests is found by a sieve. For the larger
transition primes and root factors, the script checks factorizations
recursively with Lucas's primality criterion, with trial division at the
leaves. The probable-prime test only filters candidate transitions.
Binary elimination uses integer XOR. This proves independence of all
4,306 actual classes after deletion. In particular the 32 full
discriminants are independent since each is represented by a different
$V_{n,n}$. Each degree therefore gives the symmetric group by the
[odd-square Galois bridge](odd-square-galois-bridge.md). The degrees are
nonresidual controls. No analytic estimates enter the certificate.

## 7. Verification and remaining step

Run at the root with Lean 4.36.0, the pinned Mathlib, CPython 3.12.16 and SymPy 1.14.0.

~~~sh
lake exe cache get
lake build Yamamura.Research.OddAtomTransfer
lake env leanchecker --verbose Yamamura.Research.OddAtomTransfer
python3 Yamamura/Research/check_odd_atom_transfer.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/odd-atom.json
~~~

The checked algebra uses explicit hypotheses for Granville and the finite
prime supplies. The analytic inputs, simultaneous counting and integer
rank computations have no Lean verification here. The last-degree
implication itself uses only the given prime and its concrete tests.

At a single prescribed residual $m$, (1) allows $b(C_{m^2})$ to exceed
the threshold while the discriminant is square. The last-degree argument
does not control the full set of conductors at that root. Excluding that
case, or finding an effective finite reduction and completing it, remains
the open obligation in #870 and #871.
