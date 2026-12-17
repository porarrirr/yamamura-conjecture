# Three odd orders can force an odd valuation of the entire product

[Issue #871](https://github.com/porarrirr/yamamura-conjecture/issues/871) ·
[Lean reduction](../../Yamamura/Research/OddTripleDigits.lean) ·
[integer checks](../../Yamamura/Research/check_odd_triple_digits.py)

## 1. Statement

Let $m\ge3$ be odd, $n=m^2$, $A_n=L_nF_n$ with $L_n$ the lcm through $n$,
$R_d(n)=\operatorname{Res}(\Phi_d,A_n)$ and $W(n)=\prod_{1<d\mid n}R_d(n)$.
Use the leading two digits at an odd prime $p$,
$$
  (jp+c)p^{e-1}\le n<(jp+c+1)p^{e-1},\qquad
  e\ge2,\quad 1\le j<p,\quad 0\le c<p .
$$

Take one row group below. Call a row active when its order $d$ divides
$m$. Assume at least one active row and that $c$ avoids the exceptional
digits of the **active** rows. No restriction on $v_p(m)$ is needed.

| $p$ | $j$ | root $z$ | order $d$ | multiplicity | $B_z(0)$ | exceptional $c$ |
|---:|---:|---:|---:|---:|---:|---|
| 331 | 13 | 329 | 15 | 1 | 12 | none |
| 331 | 13 | 126 | 55 | 1 | 173 | 120 |
| 331 | 13 | 272 | 165 | 1 | 129 | 255, 322 |
| 439 | 144 | 267 | 3 | 2 | 142 | 291 |
| 439 | 144 | 415 | 73 | 1 | 40 | none |
| 439 | 144 | 246 | 219 | 1 | 394 | none |

**Claim.** With $w=v_p(n)$ the exact value is
$$
      v_p(W(n))=p^w \cdot \#\{\text{active rows}\}\in\{p^w,3p^w\}.       \tag{1}
$$
Thus the actual discriminant is nonsquare. In each group the last order
is the lcm of the first two, so simultaneous activation adds a third
odd contribution. The orders are squarefree, hence $d\mid n$ iff
$d\mid m$. This gives an inclusive OR of two divisibility tests.

The Lean reduction takes the local valuation table, including arbitrary
even remainders, as an explicit hypothesis. It computes the full
valuation and applies the existing discriminant theorem. The table, the
local argument below and the infinite families are paper results with
finite integer checks. None asserts that a residual root exists.

## 2. Certifying all odd-order roots

Put $H_j(X)=\sum_{i=1}^j X^i/i$ in characteristic $p$. Divide the monic
polynomial $jH_j(X)/X$ by every listed $X-z$ with the listed multiplicity,
calling the quotient $Q$. The checker verifies all divisions, the exact
orders and the following identities by binary powering in $\mathbb F_p[X]$.

| $p$ | $\deg Q$ | $r$ | $X^{(p^r-1)/2}\bmod Q$ |
|---:|---:|---:|---:|
| 331 | 9 | 9 | $-1$ |
| 439 | 139 | 387 | $-1$ |

An odd-order element cannot have a power equal to $-1$ in odd
characteristic. This excludes every other odd-order zero over the
algebraic closure, including $1$. There is no need to assume that the
remaining factors are irreducible or that $H_j$ is squarefree.

## 3. A uniform calculation including the ramified layers

Use a valuation extending $v_p$ with $v(p)=1$. The multiplier
$L_n/p^e$ is a unit. For any $n$-th root $\zeta$ write
$\zeta=\eta\xi$ with $\eta$ of order prime to $p$ and $\xi$ of order
$p^u$, $0\le u\le w\le e$. Reduction preserves the order of $\eta$,
and $\bar\xi=1$. Reduction of $p^e F_n(\zeta)$ is
$H_j(\bar\eta)^{p^e}$. Hence a nonunit requires one of the listed
orders and one specified residue $z$ of that order.

For this residue there is exactly one lift $\eta$ of order prime to $p$.
It is the Teichmüller lift in $\mathbb Z_p$ since $z\in\mathbb F_p^*$.
It satisfies $\eta^p=\eta$ and $\eta\equiv z^p\bmod p^2$ using the
displayed integer representative. Terms with indices divisible by $p^e$
give $H_j(\eta)$ **exactly**, as $\xi^{p^e}=1$. Indices with valuation
$e-1$ give the second term below. All other terms, including the constant
term for $e\ge2$, have valuation at least two. Thus
$$
 p^e F_n(\eta\xi)=H_j(\eta)
       +p\sum_{\substack{1\le i\le jp+c\\p\nmid i}}
                  \frac{(\eta\xi)^{i p^{e-1}}}{i}+\text{terms of valuation at least two}.
$$
The first term lies in $p\mathbb Z_p$. Divide by $p$ and reduce in
the residue field. Even for $u=e$ this gives
$$
 B_z(c)=\frac{H_j(z^p)\bmod p^2}{p}
              +\sum_{\substack{1\le i\le jp+c\\p\nmid i}}\frac{z^i}{i}
                 \pmod p .                                           \tag{2}
$$
Here use modular inverses in the first term. The checker computes
$B_z(0)$ by complete blocks and direct summation, then checks every
digit by adding $z^{jp+c}/c$ at steps $1\le c<p$. Exactly the exceptional
digits give zero. A nonzero value forces valuation one for every $\xi$.
The multiplicity two at $267$ counts once because the product runs over
distinct characteristic-zero roots of unity.

At a conductor $p^u d\mid n$ with $p\nmid d$, the contributions therefore
sum to $\varphi(p^u)$ if $d$ is active and zero otherwise. The conductors $p^u>1$ with tame order one are among the units. The equality uses the
product of values at primitive roots of a monic cyclotomic polynomial.
Summing over $0\le u\le w$ gives (1) since $\sum_{u=0}^w\varphi(p^u)=p^w$.
Each term for $u>0$ is even. In **LocalTable** take the extra function to
be half the contribution for $u>0$ and zero otherwise. The Lean theorems
**value** and **nonsquare** then apply. For an exceptional digit (2)
alone does not decide the parity.

For comparison, [#122](https://github.com/porarrirr/yamamura-conjecture/blob/7f699e5e12c24c3c3b17636b756ad00f09471327/research/strategies/nonidentity-ramified-staircase.md)
treats deeper ramified values under an extra nonvanishing condition.
[#145](https://github.com/porarrirr/yamamura-conjecture/blob/59af81cca650d43f7f83cb03f0aefba238978989/research/strategies/odd-orbit-harmonic-211-389.md)
studies odd exponents of a ramified prime. Here $w$ is even and only the
first nonzero coefficient is needed. Unlike the two contacts in
[#761](https://github.com/porarrirr/yamamura-conjecture/blob/da53cd68a0491c83afb2b2c65442699574d38e17/research/strategies/unbounded-actual-band-three-collisions.md),
the three orders give an odd contribution even when all occur.

## 4. An infinite family passing a growing list of second-band tests

Set $s=396825$, $m=s\,331^a$ for every integer $a\ge0$. Here $165\mid s$,
$331\nmid s$ and
$$
 C=s^2/331^4\in(13.1,13.2),\qquad \lfloor331C\rfloor=13\cdot331+39 .
$$
Thus $e=2a+4$, all three rows apply and
$$
                       v_{331}(W(m^2))=3\cdot331^{2a}.               \tag{3}
$$
This is an odd valuation proportional to the degree.

**Claim.** For every integer $P\ge7$ some $a$ with
$P\le a+2\le P\cdot128^{\pi(P)+1}$ puts $m^2$ strictly in the third
dyadic quarter and defeats every second-band detector of the
[residual criterion](../README.md) at primes $\le P$.
Consequently along an unbounded subsequence this holds through
$c_0\log\log m\cdot\log\log\log m$ for some absolute $c_0>0$.

For $7\le r\le P$ prime put $u_r=\lfloor\log r/\log 7\rfloor$ and also
put $u_2=1$. Apply the box principle to the vectors of fractional parts
of the multiples of
$$
 \left(2P u_r\log 331/\log r\right)_{r=2\ {\rm or}\ 7\le r\le P,\ r\ {\rm prime}} .
$$
Partition each coordinate into 128 equal intervals. Taking multiples
from zero through $128^{\pi(P)+1}$ gives a positive difference $h$
at most that bound such that $|2Ph u_r\log331/\log r-k_r|<1/128$
for some integers $k_r$. Take $a=Ph-2$. We have
$$
     n=C\,331^{2Ph}=D_r r^{k_r/u_r},\qquad 12<D_r<14 .
$$
Indeed $\log r/u_r\le2\log 7$ and $7^{1/64}<1.04$, so
$13.1/1.04<D_r<13.2\cdot1.04$. The $r=2$ relation puts $n$ in the
strict third quarter, with largest dyadic power $8\cdot 2^{k_2}$.
For $r\ge7$ the successive ratios in the grid $r^{\mathbb Z/u_r}$ are
at least seven. Thus for any integer $v$, $n/r^v$ is either at least
$D_r>3$ or at most $D_r/7<2$. At $r=5$ use $n\equiv1\bmod4$ so that
$3(2^n+1)\equiv9\bmod5$ is square. This proves the finite assertion.

Finally $L=\log\log m\ll\log P+\pi(P)\ll P/\log P$ by the elementary
Chebyshev upper bound. For example, each prime in $(\sqrt P,P]$
contributes at least $(\log P)/2$ to $\psi(P)=O(P)$. Hence $L\log L\ll P$.
The lower bound on $a$ ensures unboundedness. The division of each
logarithmic coordinate by a mesh of ratio at least seven lets the
number of boxes per prime stay constant as $P$ grows.

**Counting version.** For any fixed $0<\epsilon<1$, at least
$H^{1-\epsilon}$ distinct exponents $0\le a\le H$ give the strict
third quarter and evade every detector up to
$c_\epsilon\log H\log\log H$, for a sufficiently small positive
$c_\epsilon$ and all sufficiently large $H$. Every such term has (3).

Indeed use the same coordinates with $2\log331$ in place of
$2P\log331$ and take multiples from $0$ through $H$. A most populated
box contains at least $(H+1)/128^{\pi(P)+1}$ of them. Subtract the
first index in this box from all the others. Each difference $t\ge2$
works with $a=t-2$ by the same ratio calculation, giving at least
$(H+1)/128^{\pi(P)+1}-2$ distinct exponents. With
$P=\lfloor c_\epsilon\log H\log\log H\rfloor$ the denominator is at
most $H^{\epsilon/2}$ by the Chebyshev bound for small enough
$c_\epsilon$. This proves the claim. In particular a fixed finite prime
list misses a positive lower density of these exponents.

This is compatible with the upper bounds proposed in
[#1012](https://github.com/porarrirr/yamamura-conjecture/pull/1012)
and [#1013](https://github.com/porarrirr/yamamura-conjecture/pull/1013)
for exponents with no detector **of any size**. Here primes beyond
the displayed cutoff are unrestricted.

This argument concerns the **second-band** tests only. At the same
degree the fixed prime 331 already supplies (3). We have no conclusion
about the existence of a root avoiding the second-band tests at **all**
primes. For instance the check at $a=25$ is strict third quarter with
first successful second-band test $191^{60}$.

## 5. Two simultaneous odd valuations

Let $b=12045=3\cdot5\cdot11\cdot73$, $m=b^k$. At $k=1521$ the checker
verifies the strict inequalities
$$
 6\cdot2^{41237}<4n<7\cdot2^{41237},\qquad
 (jp+c)p^{e-1}<n<(jp+c+1)p^{e-1}
$$
for $(p,e,j,c)=(331,4926,13,282)$ and $(439,4697,144,12)$.
All six orders divide $m$ and $v_{331}(W)=v_{439}(W)=3$.
There is a second-band detector at $61^{6953}$, so this example is
outside the residual set.

The same strict quarter, two leading digit pairs and valuations hold
for a set of positive lower density among the exponents $k$. In fact
the strict tests are an open neighborhood of the displayed point in
the orbit of the vector $(2\log b/\log r)_{r=2,331,439}$ modulo one.
Returns to this neighborhood have bounded gaps. To see this, cover the
compact closure of the integer orbit by translates of a sufficiently
small ball about zero centered at orbit points, then take a finite
subcover. Every orbit index differs by a bounded integer from a return
to that ball. Adding 1521 gives the assertion. No independence of the
three logarithmic coordinates is used.

## 6. Intervals for roots with an arbitrary large prime factor

The same calculation gives a cut on which the opposite side is a unit.
Fix an odd $b$ satisfying one of the rows and take $m=bq$ with $q>b$
a large prime. Write $U=\prod_{1<d\mid b^2}R_d(n)$ and
$V=\prod_{q\mid d\mid n}R_d(n)$. Use an integer scale $t\ge1$ and the
open interval $n/p^{2t}\in I$.

| condition | $p$ | $I$ | $j,c$ | $v_p(U)$ |
|---|---:|---|---|---|
| $3\mid b$ | 13 | $(3.17,3.19)$ | $3,2$ | $13^{2v_{13}(b)}$ |
| $5\mid b$ | 11 | $(25,25.1)$ | $2,3$ | $11^{2v_{11}(b)}$ |
| $165\mid b$ | 331 | $(13.1,13.2)$ | $13,33\ldots66$ | $3\cdot331^{2v_{331}(b)}$ |

For the 11 row the exponent $e$ is $2t+1$, for the others $2t$.
In every row $v_p(V)=0$. For the 13 row the monic $3H_3/X$ equals
$(X-9)^2$ and $9$ has order three. Formula (2) gives $B_9(0)=3$ with
sole exceptional digit 5. For the 11 row the monic $2H_2/X$ equals
$X-9$, with order five, $B_9(0)=0$ and exceptional digits $0,2,9$.
The checker verifies the 24 additional root and digit pairs. In the
331 row use §1. In all cases the active orders divide $b$, and every
$p$-power dividing $n$ already divides $b^2$ since $q>p$ eventually.
Thus every nonunit conductor lies on the $U$ side. For a single order
one may use the Lean reduction with unused second order $n+1$.

For each row and fixed $0<\epsilon<1$, there are at least
$H^{1-\epsilon}$ scales $1\le t\le H$ at which **every** such $m$ in
the interval is strict third quarter and escapes every second-band test
through $P=\lfloor c_\epsilon\log H\log\log H\rfloor$, for some
$c_\epsilon>0$ and all sufficiently large $H$. At each sufficiently large
such scale there are $\gg_b p^t/t$ prime choices by the prime number
theorem applied to $(\sqrt{\inf I}\,p^t/b,\sqrt{\sup I}\,p^t/b)$.
One may discard any fixed number of small scales.

Indeed use the counting argument of §4 with $2\log p$ in the numerator,
512 intervals per coordinate and $u_r=\max(1,\lfloor\log r/\log 27\rfloor)$
for $r=2$ and the primes $7\le r\le P$. This places $n$ at
$D_r r^{k_r/u_r}$ with $D_r$ differing multiplicatively from $n/p^{2t}$
by at most $27^{1/256}<1.014$. In the three rows respectively $D_r$ lies
in $(3,3.5)$, $(24,26)$ and $(12,14)$, implying the dyadic condition.
For $r\ge27$ one grid step has ratio at least 27, excluding digit two.
For $7\le r<27$ the step is $r$ and only the middle row can have
digit two, at $r=11$. There $5\mid n$ and $n$ is odd, so $2^n=-1$
modulo 11. The detector sees zero, which is a square. The test at 5
always fails as in §4. This proves the assertion even for $b=3$ and
$b=5$, with no extraneous prime factors required.


## 7. Reproduction and remaining goal

Run `python3 Yamamura/Research/check_odd_triple_digits.py` with Python 3.12.16 (standard library, assertions enabled).
The script checks both quotient identities, all $3(331+439)=2310$
root and next-digit pairs of §1, the 24 additional pairs of §6 and both families' integer inequalities.
It checks each prime up to 191 for the $a=25$ control. It does not
construct a polynomial of degree $12045^{3042}$.
Run `lake build Yamamura.Research.OddTripleDigits` for the conditional full-product calculation.
The finite-field identities, the mixed-characteristic step (2) and the
box argument are still outside Lean. The first remaining arithmetic
problem is to find a surviving odd valuation when neither row group
applies. The finite-prime avoidance statement alone does not imply
anything about that complement.

### Direct controls without the second coefficient formula

Run `python3 Yamamura/Research/check_odd_triple_resultants.py`
with Python 3.12.16 and SymPy 1.14.0. At $(p,m)=(331,21945),(439,110595)$
and $(13,93)$ the script evaluates the individual resultants with second
argument $p^e F_n$ modulo $p^2$, reducing exponents modulo each conductor.
Its unit scaling from $A_n$ preserves valuations. The residues in increasing
order of conductor are respectively $(93011,85398,58918)$ for $15,55,165$,
$(17121,25462,104482)$ for $3,73,219$, and $156$ for $3$.
Each is divisible by $p$ exactly once. In each case the gcd of
$H_j/X$ and $X^n-1$ has degree equal to the number of these nonunit
conductors, and $p\nmid n$. Thus there are no further nonunit conductors.

For $m=55$, the script forms **every** coefficient of $A_{3025}$ and
checks $A_{3025}(X)\equiv P(X^{121})\pmod{121}$. It verifies
$P(1)\equiv3\bmod11$ and
$\operatorname{Res}(1+X+\cdots+X^{24},P)\equiv22\bmod121$.
The sum of the nonnegative valuations at the nonidentity 25th roots
is one. Each value therefore has valuation at most one, preserved
under the congruence modulo $11^2$ at all 121 preimages. The preimages
of 1 contribute only units. This independently gives $v_{11}(W)=121$.
These four checks do not assert residual membership.
