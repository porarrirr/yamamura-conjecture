# A short residue forced by a large harmonic orbit

[#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) and
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871) ·
[Lean proof](../../Yamamura/Research/HarmonicOrbitJets.lean) ·
[integer checks](../../Yamamura/Research/check_harmonic_orbit_jets.py)

Write $L_n=\operatorname{lcm}(1,\ldots,n)$, $F_n(X)=1+\sum_{i=1}^n X^i/i$ and
$R_d(n)=\operatorname{Res}(\Phi_d,L_nF_n)$.
The constant term of $F_n$ is 1 throughout.

* **Lean (§§1–2).** Suppose $p\le n$ is prime, $d>1$, $p\nmid d$ and
  $p\mid R_d(n)$. Write $p^a\le n<p^{a+1}$ and $j=\lfloor n/p^a\rfloor$.
  A sufficiently large order modulo $d$ forces a short relation between
  $j$ and $d$. If $n=sd$, the same relation puts a small multiple of
  $p^a$ close to a multiple of $s$. The finite statements include the
  construction of the nonzero auxiliary polynomial. For prime squares
  $n=q^2$, common divisibility in both layers forces the two orders
  to coincide at $f$ with $2<f$ and $2f<j$ for $p\ne q$.
* **Paper (§§3–4).** For an odd prime $q$ and fixed odd $b\ge1$ put
  $n=b^2q^2$. The primes $p\le n$ dividing some $R_{qe}(n)$, $e\mid b^2$,
  with $\operatorname{ord}_q(p)\ge q^{2/3+\epsilon}$ have total logarithmic
  weight $o(q)$, for every fixed $\epsilon>0$. This includes even valuations.
  For $b\ge3$, take the product over $d\mid b^2$, $d>1$, and its complement
  among the nontrivial divisors of $n$. Up to weight $o(q)$, all their
  common prime factors through $n$ have order between
  $q^{1/2-\epsilon}$ and $q^{2/3+\epsilon}$ modulo $q$.
* **Paper (§§5–6).** For every $1\le j<p$, if $G$ counts the distinct
  $d$-th roots of unity at which $H_j$ vanishes in characteristic $p$,
  then $G^4<2^{16}d^2j$. Thus for $p\le q^2$ dividing $R_q(q^2)$,
  $\operatorname{ord}_q(p)<16q^{3/4}$ with no exceptional set. This
  also gives a second proof of the $2/3$ threshold for fixed $b$.

No section assumes RH or GRH. All estimates are for a specified root, with
no averaging over roots. The problem of finding an odd valuation in the
full product remains open.

## 1. The finite estimate

Use $\mathbb F_p[X]$ and $H=H_j=\sum_{i=1}^j X^i/i$. Only indices
divisible by $p^a$ survive in the reduction of $L_n F_n$, so
$$
 L_n F_n \equiv (L_n/p^a) H^{p^a} \pmod p .
$$
Here $1\le j<p$ and the scalar is nonzero. The first polynomial of the
resultant is monic, so the drop in the second degree does not change
vanishing. Its constant coefficient is 1. There is an irreducible $Q$
dividing both $\Phi_d$ and $H/X$, of degree $g=\operatorname{ord}_d(p)$.
In particular $g<j$. The declarations **leading_reduction**,
**actual_factor** and **actual_order_lt** prove these steps for every
leading digit. The degree of the irreducible factor uses Mathlib's
factorization theorem for cyclotomic polynomials over finite fields.

For positive integers $A,B,L,E,D$ assume
$$
 A\le p,\qquad AL\le j,\qquad D\le p,\qquad
 D(A+D)(B+L)<A B L E.                                             \tag{1}
$$
Use all $BE$ shifts $t=b'j+ud$ with $0\le b'<B$, $0\le u<E$.
Require that any two different index pairs give shifts at distance
at least $AL$. Then **separated_order** proves
$$
                       Dg\le A+(B+L)j+Ed .                    \tag{2}
$$

Here is why the spacing matters. The ambient polynomials are linear
combinations of
$$
              X^t (1-X)^i H^k,\qquad 0\le i<A,\quad 0\le k<L.
$$
Within one block the $AL$ terms after removing $X^t$ are independent
modulo $X^{AL}$. More generally take polynomials $P_i$, and give each
nonzero $P_i$ weight $1+\deg P_i$ and each zero polynomial weight 0.
If the weights sum to at most $N\le j$, and
$\sum_i(1-X)^i P_i(H)$ vanishes to order at least $N$ at zero,
then every $P_i=0$.

Indeed, choose $r$ with $P_r\ne0$ and apply $(1-X)\partial_X+r$.
Modulo $X^{N-1}$ this replaces $P_i$ by $P_i'+(r-i)P_i$ since
$(1-X)H'=1-X^j$. The weight at $r$ strictly decreases and all others
are nonincreasing. Induction from $N=0$ makes the new polynomials zero.
For $i\ne r$, the nonzero scalar $r-i$ forces $P_i=0$ by the leading
coefficient. Then $P_r'=0$, $\deg P_r<p$ and $P_r(0)=0$, a contradiction.
Apply this argument to the least shift with a nonzero coefficient block,
using the spacing to remove all later blocks. This proves injectivity.

Put $\Theta=X(1-X)\partial_X$. On each term it can increase $i$ by at most
one. It can increase $b'$ by one only by decreasing $k$ by one, from
$X(1-X)H'=X(1-X^j)$. In particular **$b'+k$ never increases**. Modulo $Q$,
$X^d=1$ and $H=0$. For each $0\le r<D$ the value of $\Theta^r$ applied
to our combination thus has a representative supported at exponents
$$
       i'+b''j,\qquad 0\le i'<A+D,\qquad 0\le b''<B+L.
$$
This is the source of $B+L$ in (1), independent of $D$. Even if there are
repeated exponents, the displayed rectangle bounds the number of
coefficients. By (1) two different coefficient arrays give identical
representatives for all $D$ iterates. Their difference gives a nonzero
$\Psi$ with $Q\mid\Theta^r\Psi$ for $0\le r<D$.

The factor $Q$ is separable and coprime to $X(1-X)$. Induction gives
$Q^D\mid\Psi$. For the step, if $Q^r$ divides both $\Psi$ and
$\Theta\Psi$ with $1\le r<p$, write $\Psi=Q^r U$. The product rule gives
$Q\mid r X(1-X)Q'U$, whence $Q\mid U$. The degree of $\Psi$ now gives (2).

## 2. From shifts to short residues

Let $8\le F\le g$, take positive $M,U$ with $d\le MF,\ j\le UF$ and
suppose $896 M^2 U\le j$. Then **actual_gap** gives integers
$$
 1\le u<16U,\qquad 0\le v<16M,\qquad
                     |ud-vj|<896M^2U .                        \tag{3}
$$
In fact take $A=D=56MU$, $L=B=16M$, $E=16U$. The inequality (1)
holds but (2) would imply $56 F\le56+48 F$. Two shifts must be
closer than $AL$. Their $u$ indices differ since $AL\le j$.
Subtract in the direction of increasing $u$. The index of $j$ cannot
strictly increase, yielding (3).

If $n=sd$, then **actual_residue** proves
$$
           d|up^a-vs|<(896M^2U+16M)p^a .                      \tag{4}
$$
Multiply (3) by $p^a$ and use $0\le n-jp^a<p^a$. The estimate (4) is
valid with an arbitrary lower bound $F$ on the actual order. This
matters when the order modulo a smaller divisor is known.

### Two layers at a prime square

For $n=q^2$ with $q$ prime, suppose $p\ne q$ divides both $R_q(q^2)$
and $R_{q^2}(q^2)$, with $p^a\le q^2<p^{a+1}$ and $a\ge1$.
The Lean declaration **common_orders** proves, for either parity of
the two valuations,
$$
 f=\operatorname{ord}_q(p)=\operatorname{ord}_{q^2}(p),\qquad
 f\mid q-1,\qquad 2<f,\qquad 2f<j .
$$
Indeed $j<q$ by considering $p\le q$ and $p>q$ separately. Let
$t=\operatorname{ord}_{q^2}(p)$. We have $f\mid t$ and $t<j<q$.
The geometric sum of $t$ powers of $p^f$ is $t\bmod q$, hence a
unit modulo $q^2$. Multiplying the sum by $p^f-1$ gives zero modulo
$q^2$, proving $t\mid f$. The two irreducible factors given by
**actual_factor** are coprime since their product divides the
separable $X^{q^2}-1$. Both divide $H_j/X$, giving $2f<j$.
Thus $j\ge3$ and $p+1<q^2$. Order 1 is impossible. At order 2,
$p-1$ would be a unit modulo $q^2$ and $q^2$ would divide $p+1$.

For instance, if $q-1=2r$ with $r$ prime, a common prime through
the degree would give $f\ge r$ and $q-1\le2f<j<q$, impossible.
Here $p=q$ is excluded by monomial reduction. The argument for
a general $q-1$ does not require odd valuations or a choice of
a squarefree part.

## 3. The large orders through the degree

This section and the rest of the note are paper arguments. Use an odd
prime $q$, an odd $1\le b<q$, $n=b^2q^2$, $e\mid b^2$, $d=qe$.
Set $f=\operatorname{ord}_q(p)$ for $p\ne q$. We count primes
$p\le n$ dividing $R_d(n)$ with $f\ge Y$. For
$$
                    Y\ge 100 b^{4/3} q^{2/3}
$$
the count is at most
$$
 \ll \tau(q-1) \log(2n)
    \left( \frac{b^4 e q^3}{Y^3}
          +\frac{b^2 q^{3/2}\log(2q)}{Y} \right) .              \tag{5}
$$
Here and below $\tau$ counts positive divisors. In a nonempty range
$Y\le q-1$, thus $b\le q^{1/4}/100^{3/4}$. Primes dividing $b$ need
a qualification if counted before testing the order in (1). In fact
none can contribute. If $p\mid b$ then $j<p\le b$ and any common root
of $H_j/X$ and $\Phi_{qe}$ has order divisible by $q$.
Indeed $\Phi_{qe}(X)\mid\Phi_q(X^e)$ over the integers, and the latter
forces its $e$-th power to have order $q$ in characteristic $p\ne q$.
Its degree is at least $f$, giving $f<j$, impossible here.

For all other primes $f\mid g$, so $f<j<p$. If $a\ge2$, then
$j^3<jp^a\le n$, contradicting the lower bound on $f$. Thus $a=1$,
$p>bq$ and $j<bq$. For a fixed $f\mid q-1$ put
$F=f$, $M=\lceil d/f\rceil$, $U=\lceil j/f\rceil$. Since
$896M^2U\le7168d^2j/f^3\le j$, (4) applies with $s=(b^2/e)q$ and gives
$$
       1\le u<32j/f,\qquad
       |up-vs|<7200\,nd/f^3.                                   \tag{6}
$$
Here $16M\le32d/f\le32d^2j/f^3$ and $p\le n/j$.
In particular $u<q$ by the lower bound on $f$. Modulo $q$ the residue
of $up$ must be close to zero, regardless of $v$.

We recall the elementary interval estimate. For a multiplicative coset
$zG$ of size $f$ modulo $q$ and an interval of $H$ consecutive integers
with $H\le q$, the number of residues in their intersection is
$$
                 Hf/q+O(\sqrt q\log(2q)).
$$
For any nonzero frequency the exponential sum over $zG$ is constant
on the $f$ multiples of that frequency by $G$. Orthogonality gives
the sum of squares of the absolute values over all frequencies as $qf$,
so each nonzero frequency costs at most $\sqrt q$. The interval
coefficient at a frequency of least absolute representative $r\ne0$
is bounded by $\min(H,q/(2|r|))$ by the geometric sum. Summing after
division by $q$ proves the estimate. If a longer interval is allowed,
the same upper bound follows from the trivial count $f$.

Partition $j$ into dyadic intervals $J\le j<2J$. The order-$f$ residues
are contained in the subgroup of size $f$ of $\mathbb F_q^\times$.
For each of the at most $64J/f$ possible $u$, apply the interval bound
to its coset and (6). Each allowed residue for $p$ occurs at most
$1+n/(Jq)\le 2b^2q/J$ times, since $J\le bq$. This gives
$$
 \ll \frac{b^2 q}f
       \left(1+\frac{f}{q}\frac{nd}{f^3}+\sqrt q\log(2q)\right)
$$
primes per dyadic interval and order. Summing proves (5). For fixed $b$,
$Y=q^{2/3+\epsilon}$, the logarithmic weight after summing over $e$
is at most
$$
                 q^{\max(1-3\epsilon,\,5/6-\epsilon)+o(1)}
$$
for $0<\epsilon<1/3$. We used only the elementary $\tau(k)=k^{o(1)}$,
which follows by bounding $a+1\le r^{\eta a}$ for large primes $r$ and
absorbing the finitely many small primes into a constant for each $\eta>0$.

## 4. What can cancel across a product of conductors?

Take $b\ge3$. Let $U_0$ be the product of $R_d(n)$ for $d>1$ dividing
$b^2$, and $V_0$ the product over the remaining $d>1$ dividing $n$.
Consider prime divisors of $\gcd(U_0,V_0)$ up to $n$, counted once
with weight $\log p$. We allow either valuation to be even. For
$0<\epsilon<1/5$ and $b\le q^{1/5-\epsilon}$, discard weight $o(bq)$.
Every remaining prime satisfies
$$
 \frac{q^{1/2-\epsilon}}{b^{3/2}}
       < f < b^{5/3}q^{2/3+\epsilon}.                            \tag{7}
$$
The statement concerns the weight outside this interval. For fixed $b$ the
factors depending on $b$ can be absorbed by reducing $\epsilon$.
In particular, if $q-1$ has no divisor in (7), then the entire
intersection through $n$ has weight $o(bq)$. For common **odd** valuations
one need only consider odd divisors. This follows from residue degrees
as in [#980, §3](https://github.com/porarrirr/yamamura-conjecture/blob/b09c40e6a302397c0f37b53483b5ba50bac5db0f/research/strategies/mixed-cofactor-cut.md).
The interval in the fixed-$b$ case improves the upper endpoint $5/6$
from [#983, §6](https://github.com/porarrirr/yamamura-conjecture/blob/19c88f0e54a67a2dcc6f8869df04c2bb3720cc4f/research/strategies/dilated-harmonic-roots.md)
and $3/4$ from [#985, §6](https://github.com/porarrirr/yamamura-conjecture/blob/05f597e6a32f16b5d1526d9909542dac9613aade/research/strategies/weighted-harmonic-orbits.md).
The latter also gives a pointwise $4/5$ exponent for the prime-root lower
layer. Here (5) allows exceptions and bounds their number. Its proof
uses just one logarithm, together with the separated powers of $X^d$.
The different upper bounds can be applied together.

Here is a derivation including the costs of the other ranges. We use
the two counts in [#980, §§3–4](https://github.com/porarrirr/yamamura-conjecture/blob/b09c40e6a302397c0f37b53483b5ba50bac5db0f/research/strategies/mixed-cofactor-cut.md)
in a form allowing logarithmic losses. Primes dividing $bq$ cost at
most $\log(bq)$.

1. For $f\le Z=q^{1/2-\epsilon}/b^{3/2}$, at most $Z\tau(q-1)$ residue
   classes modulo $q$ occur. Set $J=(qZ)^{1/3}$. Up to $n/J$, the number
   of integers in these classes is at most $Z\tau(q-1)(1+b^2q/J)$.
   Above $n/J$, we have $1\le j<J$. A prime divisor of $U_0$ here
   divides the nonzero integer
   $\operatorname{Res}(1+X+\cdots+X^{b^2-1},L_j H_j)$.
   Indeed, use the same coefficient reduction as in §1 and take the
   product over $d\mid b^2$, $d>1$. The polynomial $H_j/X$ has no
   complex root on the unit circle. Multiplication by $1-X$ gives 1
   minus a convex combination of $X,\ldots,X^j$ with positive
   coefficients. Equality at 1 in that combination forces $X=1$,
   where $H_j$ does not vanish. At unit roots each factor is bounded
   by $j!(1+\log j)$, giving logarithmic weight $O(b^2 J^2\log(2J))$
   after summation. The combined cost is $bq^{1-2\epsilon/3+o(1)}$.
2. For any $R_{q^2 e}$, $e\mid b^2$, put $g_2=\operatorname{ord}_{q^2}(p)$.
   We have $g_2<\min(p,n/p)$ by §1. For each $g_2\mid q(q-1)$ there are
   at most $g_2$ possible classes modulo $q^2$, using cyclicity of the
   unit group for an odd prime square. Thus the number $N$ of these
   primes is at most $g_2+b^2$. The unordered products of pairs with
   repetitions are distinct, in the same subgroup, and at most
   $n^2/g_2^2$. Consequently $N^2\le2(g_2+b^4q^2/g_2)$. Splitting
   at $g_2=(b^2 q)^{2/3}$ and using $g_2<bq$ gives weight
   $O((b^2+(b^2q)^{2/3}+\sqrt{bq})q^{o(1)})=o(bq)$.
3. All remaining factors of $V_0$ have $d=qe$. Apply (5) with
   $Y=b^{5/3}q^{2/3+\epsilon}$. For large $q$ the stated threshold
   holds. Summing over $e\mid b^2$ costs weight at most
   $(bq^{1-3\epsilon}+b^{1/3}q^{5/6-\epsilon})q^{o(1)}=o(bq)$.

This proves (7) without any splitting assumption. For example, if $b$
is fixed and $q-1=2^k r$ for an odd prime $r\ge q^{2/3+\delta}$ with
fixed $\delta>0$, the common odd valuations through $n$ cost $o(q)$.
No assertion on the infinitude of such primes $q$ is needed.

If the discriminant is square then $U_0,V_0$ have the same squarefree
part, by the [full product identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
and nonvanishing. If a separate argument gives a lower bound $cm$ for
its logarithm, the primes in (7) together with those above $n$ must
supply at least $(c-o(1))m$. The lower bound here is conditional. An
example of sufficient hypotheses is given in
[#980, §2](https://github.com/porarrirr/yamamura-conjecture/blob/b09c40e6a302397c0f37b53483b5ba50bac5db0f/research/strategies/mixed-cofactor-cut.md).
Nothing in (5) or (7) assumes this additional input.

## 5. A pointwise bound by selecting shifts

We now give a second argument. It strengthens the pointwise bound in
[#985, §5](https://github.com/porarrirr/yamamura-conjecture/blob/05f597e6a32f16b5d1526d9909542dac9613aade/research/strategies/weighted-harmonic-orbits.md).
The selection and independence arguments in this section are **paper
proofs**. The separation hypothesis of the Lean theorem in §1 is
stronger than the one used here.

**Claim.** Let $1\le j<p$, $p$ prime, $d\ge1$. In an algebraic closure
of $\mathbb F_p$, let $G$ be the number of **distinct** solutions of
$X^d=1,\ H_j(X)=0$, including 1 if applicable. Then
$$
                        G^4<2^{16}d^2j.                         \tag{8}
$$
No restriction on $d\bmod p$ is needed. We use two facts. First,
spacing by $A$ already gives independence when the initial interval
has few shifts and $j$ is sufficiently large. Second, when the shifts
are crowded, the number of conditions after reduction modulo $X^d-1$
decreases along with the number of usable shifts.

### 5.1. Independence in a short interval

Let $A,L,E$ be positive integers, $L<p$, and $\mathcal S$ a finite set
of nonnegative shifts with pairwise distances at least $A$. Suppose any
half-open interval of length $j$ contains at most $E$ shifts. Put $T_0=EL$.
If
$$
       T_0(A-1)+T_0(T_0-1)/2 < K=j-A,                           \tag{9}
$$
then all $X^t(1-X)^i H_j^k$ with $t\in\mathcal S$, $0\le i<A$,
$0\le k<L$ are independent over $\mathbb F_p$.

Suppose a nontrivial linear combination vanishes. At each shift write its
coefficient as a polynomial in a formal variable $Y$, with coefficients
in $\mathbb F_p[X]$ of degree $<A$. The powers of $1-X$ form a basis for
these coefficients. Remove zero blocks and divide by $X^{t_0}$ for the
least remaining shift. Retain just the offsets $s=t-t_0<K$. There are
at most $E$ of them, including 0. We obtain
$$
   \sum_s X^s P_s(X,H_j)=0\bmod X^K,\qquad
   P_s(X,Y)=\sum_{k=0}^{c_s} P_{sk}(X)Y^k,\quad P_{s c_s}\ne0 .
$$
Put $T=\sum_s(c_s+1)\le T_0$. Form rows indexed by $r=0,1,\ldots$
by concatenating the coefficients in $Y$ of
$$
 \nabla_s^r P_s,\qquad
 \nabla_s=X(1-X)\partial_X+s(1-X)+X\partial_Y .
$$
Every row annihilates the column $(X^s H_j^k)_{s,k}$ modulo $X^K$.
Indeed $\Theta$ preserves the ideal $(X^K)$ and the discrepancy in
differentiating $H_j$ has a factor $X^{j+1}$. The row entries have
$X$-degree at most $A-1+r$.

**Rank of the first $T$ rows.** Work over $k_0=\mathbb F_p(X)$.
For the rank argument only, multiply the columns in block $s$ by $X^s$.
The rows are now successive iterates of the same operator
$\nabla=\Theta+X\partial_Y$ applied blockwise to $(X^s P_s)_s$.
Their span $W$ is stable under $\nabla$ by the product rule. The
first dependence would make the preceding span stable as well, so it
suffices to prove $\dim W=T$.

There is a short way to separate the two variables in positive
characteristic. The space $W$ is stable under
$$
             T_* = X^{-1}\nabla=(1-X)\partial_X+\partial_Y .
$$
On **polynomial tuples**, $T_*^p=(1-X)\partial_X$. Indeed the two
summands commute, the $p$-th power of $\partial_Y$ vanishes, and
$(1-X)\partial_X$ acts on $(1-X)^mY^k$ with eigenvalue $-m$ in
$\mathbb F_p$. Consequently, whenever a polynomial tuple belongs
to $W$, so do its images by
$$
    \partial_Y = T_*-T_*^p,\qquad
    X\partial_X = \frac{X}{1-X} T_*^p .
$$
These images are again polynomial tuples, so we may iterate. Only
the span is taken over $k_0$. We do not treat the differential
operators as $k_0$-linear.

In the initial tuple the $X$-exponents in block $s$ lie in
$[s,s+A-1]$. These intervals are disjoint and below $p$. For each
block select an exponent $m$ with nonzero coefficient in
$X^sP_{s c_s}$. Apply $1-(X\partial_X-m)^{p-1}$ to the initial tuple.
This kills all exponents except $m$, since $X\partial_X$ has
eigenvalue $i$ on $X^i$. Dividing by $X^m$ gives a vector supported
only in that block, of $Y$-degree $c_s$. Its first $c_s+1$
successive derivatives in $Y$, starting at order zero, have distinct
degrees $c_s,c_s-1,\ldots,0$ since $c_s<p$. They span the block.
This proves full rank.

The determinant of the first $T$ **unscaled** rows is therefore nonzero.
Its degree is at most $T(A-1)+T(T-1)/2<K$. Multiplying the congruences
by the adjugate shows it is divisible by $X^K$, using the component
$s=k=0$ of the column, which is 1. This contradiction proves independence.

### 5.2. Keeping enough coefficients

Suppose (8) fails. Write $x=d/G,\ y=j/G,\ z=xy$. Then $x,y\ge1$,
$j\ge2^{16}z^2$ and $G=j/y\ge2^{16}$. Take
$$
 B=L=\lceil12x\rceil,\quad E=\lceil16y\rceil,\quad
 D=\lceil41z\rceil,\quad A=4D .
$$
In particular $L,D<p$. From the **set** of distinct integers
$b'j+ud$ with $0\le b'<B,\ 0\le u<E$, repeatedly keep the least
remaining $t$ and remove everything in $[t,t+A)$. Denote the kept
set by $\mathcal S$, of size $P$. Its spacing is at least $A$, and
each half-open interval of length $j$ contains at most $E$ elements
by fixing $u$. We have $EL\le221z$ and $A\le168z$. Thus
$$
 (EL)(A-1)+(EL)(EL-1)/2 + A
 \le (221\cdot168+221^2/2+168)z^2 < 2^{16}z^2\le j .
$$
By §5.1 there are $ALP$ independent terms available.

Let $Q$ be the monic product of the distinct linear factors from the
solutions except 1. It is defined over $\mathbb F_p$ by Frobenius
stability, has degree at least $G-1$ and divides $X^d-1$ and $H_j$.
Choose one original pair $(b',u)$ for each kept $t$. As in §1, modulo
$Q$ all iterates of orders $0\le r<D$ have support in the residue set
$$
 \mathcal R=\{i+b''j\bmod d:0\le i<A+D,\ 0\le b''<2B\}.
$$
Here we bound the dimension by the number of residues, since $X^d=1$.
Write $\mathcal R_0$ for the restriction $b''<B$. Then
$\mathcal R=\mathcal R_0\cup(Bj+\mathcal R_0)$.

For each distinct residue in $\mathcal R_0$ fix one representation
$i+b''j$. The $E|\mathcal R_0|$ integers $i+b''j+ud$ are all distinct,
since different base residues remain different modulo $d$, and varying
$u$ for one base gives distinct integers. By the greedy covering, all
these integers lie in the union of $[t,t+2A+D)$ over the $P$ kept
shifts. Therefore
$$
 E|\mathcal R|\le 2P(2A+D),\qquad
 D|\mathcal R|\le \frac{9 D}{2 E} A P < ALP .
$$
Indeed $9D/2\le189z<192z\le EL$. A nonzero combination $\Psi$ thus
satisfies $Q\mid\Theta^r\Psi$ for all $0\le r<D$. Apply the multiplicity
argument of §1 to each irreducible factor of $Q$. We obtain
$$
 \begin{aligned}
 D(G-1)&\le\deg\Psi\le A-1+2(B-1)j+(E-1)d\\
       &<168z+40zG .
 \end{aligned}
$$
But $D(G-1)\ge41z(G-1)$ and $G>209$. This proves (8).

## 6. Arithmetic consequences of (8)

For $p\le n$ dividing $R_d(n)$ and $p\nmid d$, §1 places the whole
Frobenius orbit of degree $g$ among the $G$ roots of §5, hence
$g^4<2^{16}d^2j$. If $n=q^2$ and $d=q$ for an odd prime $q$, then
$p=q$ is excluded by the monomial reduction. Every other such prime
satisfies $j<q$, so
$$
                  \operatorname{ord}_q(p)<16 q^{3/4}.           \tag{10}
$$
For comparison, the pointwise exponent in #985 is $4/5$ with a
logarithmic factor. Here no exceptions are needed even for even
valuations.

For $n=b^2q^2$ and $d=qe$ as in §3, fixing $b$ and taking $p\nmid bq$,
(8) gives $f^4<2^{16}b e^2 q^3$ and
$p\le n/j<2^{16}n d^2/f^4$. For a fixed $f\mid q-1$ there are at most
$f$ possible residue classes modulo $q$. Thus the count at order $f$
is at most
$$
                 f+2^{16}b^2 e^2 q^3/f^3.
$$
For $f\ge q^{2/3+\epsilon}$ this is $O_b(q^{3/4}+q^{1-3\epsilon})$.
Summation over the orders and $e$ proves the fixed-$b$ conclusion of
§3 again, even after weighting by $\log p$. The primes dividing $bq$
can be dropped at cost $O(\log(bq))$. The dependence on $e$ in (5)
is better for the second term of this new count, which matters when
$b$ grows.

### A subcase with no common odd valuation through the degree

Let $q-1=2^k r$ with $r$ an odd prime and
$$
                         r^4\ge2^{16}q^3.                      \tag{11}
$$
Then no prime $p\le q^2$ has odd valuation in both $R_q(q^2)$ and
$R_{q^2}(q^2)$. This is the argument of
[#985, §5](https://github.com/porarrirr/yamamura-conjecture/blob/05f597e6a32f16b5d1526d9909542dac9613aade/research/strategies/weighted-harmonic-orbits.md)
with the new sufficient condition (11). Indeed (10) excludes orders
divisible by $r$. The valuation in the lower layer is a multiple of
$f$. To see this, filter the $p$-primary cokernel of multiplication by
$L_nF_n$ on $\mathbb Z[X]/(\Phi_q)$ by powers of $p$. The resultant
is its determinant, nonzero by
[binary reduction](../../Yamamura/Research/ActualBinaryResultant.lean).
Each successive quotient is a module over a product of fields of
degree $f$ by the factorization of $\Phi_q\bmod p$. Thus odd valuation
requires $f=1$, contrary to **common_orders** in §2 if the upper
layer is divisible as well.

If also $q\equiv2\bmod3$ and $2\cdot3^c\le q^2<3^{c+1}$, $c\ge1$,
then each resultant is positive by conjugate pairing and is $2\bmod3$.
Indeed the reduction is a unit times $(X(1-X))^{3^c}$, the two
cyclotomic degrees are even, and $\Phi_q(1)=\Phi_{q^2}(1)=q$.
Neither layer is square. A square discriminant would force matching
valuation parities and hence a **common prime above $q^2$ congruent
to $2\bmod3$ with odd valuation in both layers**. We have no exclusion
of such a prime and do not assume infinitely many roots of this shape.

## 7. Reproduction and scope

Run from the repository root.

~~~sh
lake build Yamamura.Research.HarmonicOrbitJets
python3 Yamamura/Research/check_harmonic_orbit_jets.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/orbit-final.json
~~~

The [Python controls](../../Yamamura/Research/check_harmonic_orbit_jets.py)
use CPython 3.12.16 and the standard library. For each $1\le n\le160$
and prime $p\le n$ they check the cleared coefficients and differential
identity, 3,373 pairs including 597 with $a>1$.

A separate exclusion illustrates (3) at a 192-bit third-quarter
degree. The integers below are given exactly.
$$
\begin{aligned}
 q&=71305346262837903920837165057,\\
 f&=4250129834582680697491,\\
 p&=837413666117111792611851029995513057.
\end{aligned}
$$
The script proves primality by Lucas certificates with trial division
at the leaves, $q-1=2^{24} f$, $f=\operatorname{ord}_q(p)$ and
$q^{2/3}<f<q^{3/4}$. For $n=q^2$, $d=q$, $a=1$, the inequality
$f<j=6071613840789832357622$ passes. Take $F=f$, $M=16777217$, $U=2$.
The minimum of $|uq-vj|$ over $1\le u<32$ and all integral $v$ is
$106639639787873718809$, at $(u,v)=(5,58720258)$.
It exceeds $896M^2U=504403218395039488$, so $p\nmid R_q(q^2)$ by (3).
This computation excludes a candidate prime without expanding the
resultant. It does not assert that $q$ belongs to the residual set.

The same $p$ is also excluded by (8) since $f^4\ge 2^{16}q^2j$.

For §5.1 the script directly row-reduces all families with
$p\in\{37,67,101\}$, $j\in\{\lfloor p/2\rfloor,p-2,p-1\}$,
$2\le A\le4$, $L,E\in\{2,3\}$ satisfying (9), first shift 0, $E$
shifts in total and all gaps in $[A,AL)$. All 733 families have full
rank. The use of $X^i$ in place of $(1-X)^i$ is an invertible basis
change. For §5.2 it checks $E|\mathcal R|\le2P(2A+D)$ for every
$1\le d,j\le24$, $1\le A,B,E\le4$, $D\in\{1,3\}$. Among the 73,728
cases, 17,636 have $P<BE$.

For (11) take the certified primes
$$
 q=15600926743123649,\qquad r=243764480361307,\qquad q-1=64r .
$$
The script checks (11) and $r^5\le324q^4(1+\lfloor\log_2 q\rfloor)^6$,
so (7) of #985 does not apply. The two ternary conditions hold with
$c=67$. This tests the exclusion through the degree on a third-quarter
odd square. It is **not a residual root**. We have
$2\cdot191^{14}\le q^2<3\cdot191^{14}$ and
$[3(2^{q^2}+1)]^{95}\equiv-1\pmod{191}$.

The first open arithmetic question for this approach is whether common
odd valuations in (7) and above the degree can account for the entire
squarefree part. A bound on that intersection alone would still leave
the case of two individually square factors for a prime root.
