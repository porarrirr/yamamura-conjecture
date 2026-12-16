# Small primes and both ramified primes can miss eight independent conductors

Research candidate for #871 and #1, outside the selected proof route.
The target concerns $F_n=1+\sum_{a=1}^n X^a/a$. The complete claim is a paper proof candidate with unconditional
analytic inputs. A Lean module verifies the inverse-Frobenius step.

## Claim

Let $N=2^K$, $T=\sqrt N$. For every fixed $\epsilon>0$ and
$0\le\sigma<1/2$, every sufficiently large $K$ admits
$\gg_{\epsilon,\sigma} T^{1-\epsilon}$ distinct odd semiprimes
$m=br$, with primes $b\asymp (\log T)^{1/4}$ and $r\asymp T/b$,
such that $3N/2<n=m^2<7N/4$ and the following hold simultaneously.
Write $A=L_n F_n$, $L_n=\operatorname{lcm}(1,\ldots,n)$ and
$R_d=\operatorname{Res}(\Phi_d,A)$ for the eight $d>1$ dividing $n$.
With sufficiently small fixed positive constants, put

$$
 Y=c(\log T)^{1/8-\sigma/4},\qquad
 Z=\begin{cases}2&\sigma=0,\\ c'\sqrt{\log\log T}&\sigma>0.\end{cases}
$$

* At **each** of $2,b,r$ and every prime $p\le Z$, all eight $R_d$
  are squares in $\mathbb Q_p^\times$.
* At every prime $p\le Y$, $\operatorname{disc}(F_n)$ is a square
  in $\mathbb Q_p^\times$. The eight columns of local squareclasses
  over **all** $p\le Y$ together with $b,r$ have binary rank at most four.
* At eight other primes in a common second band $2s^E<n<3s^E$ the
  same columns have binary rank eight. In particular they are independent
  over $\mathbb Q^\times/\mathbb Q^{\times 2}$, and the discriminant
  is a rational nonsquare. The exponent $E$ depends only on the fixed
  parameters. The construction can use the same eight primes for all
  the counted roots of a given block.

For instance $\sigma=1/4$ gives growing bounds for both individual
and full-product local squares. The claim obstructs a universal selector
restricted to these places, even if it is used only on composite roots
with both factors tending to infinity. It supplies no pointwise exclusion
of the remaining odd squares.

[PR 483](https://github.com/porarrirr/yamamura-conjecture/pull/483)
uses first bands on recurrent blocks for a fixed bank and old core.
[PR 612](https://github.com/porarrirr/yamamura-conjecture/pull/612)
gives a larger cutoff for the full product without this joint demand on
both moving factors and the conductor ranks. We combine a choice of the
smaller ramified prime with inverse Frobenius at that prime, reciprocity
at the larger prime, and independent test rows. The latter adapt the
square-multiplier idea of [PR 228](https://github.com/porarrirr/yamamura-conjecture/pull/228)
using opposite exponents for mixed products.

## Normalizations and the dyadic place

Put $G_d=1+\cdots+X^{d-1}$ and $C_{ij}=\operatorname{Res}(G_{b^i r^j},A)$
for $0\le i,j\le2$, so $C_{00}=1$. These are rectangular prefix
products of the $R_d$, an invertible triangular change of the eight
nontrivial columns. Since $F_n'=G_n$ and $n\equiv1\pmod8$,

$$
 \operatorname{disc}(F_n)=n L_n^{1-n} C_{22}.
$$

Every testing polynomial $G_d$ or $\Phi_d$ for $d>1$ here is monic
of even degree. At $p\le n$ with $p^e\le n<p^{e+1}$ we may replace $A$
by $p^e F_n$ in each resultant up to a unit square. The reduction is
$H_h^{p^e}$, where $h=\lfloor n/p^e\rfloor$ and
$H_h=\sum_{a=1}^h X^a/a$ over $\mathbb F_p$. For odd $p$ this
leaves the resultant against $H_h$ modulo $p$, since Frobenius fixes
base-field values. A nonzero square residue lifts to a square unit.

At 2, with $W=2^{K-2}$, the terms surviving in $2^K F_n$ modulo 8 give
$P(X^W)$ for $P=4X+2X^2+4X^3+X^4+4X^5+6X^6$.
Powering by $W$ permutes each primitive orbit and $X^4$ has norm one.
Write $P/X^4=1+2U$, where
$U=2X^{-3}+X^{-2}+2X^{-1}+2X+3X^2$. Since $b,r>5$, the sum of
$\zeta^a$ over primitive $d$th roots is $\mu(d)$ for $0<|a|\le4$.
Thus $\operatorname{Tr} U=10\mu(d)$. The second elementary symmetric
sum of its conjugates modulo 2 equals that for $X^{-2}+X^2$, namely
$2\mu(d)^2-\varphi(d)-\mu(d)$ by the trace of the square.
The norm is therefore $1+20\mu(d)+4(2\mu(d)^2-\varphi(d)-\mu(d))
\equiv1\pmod8$. This gives the claim for **each** conductor at 2.

## Uniform prime counts used below

For $x/(\log x)^2\le H\le x$ and a reduced class modulo
$2\le q\le x^\eta$ we use the lower bound

$$
 \#\{x-H<p\le x:p\equiv a\bmod q\}\gg H/(q^{3/2}\log x)
$$

for any sufficiently small fixed $\eta>0$. Indeed in
[Thorner–Zaman, Theorem 1.1, (1.2), (1.7)](https://arxiv.org/pdf/2108.10878)
the possible exceptional-zero factor satisfies $\lambda\gg q^{-1/2}$.
Hence $\lambda H/\varphi(q)\gg H/q^{3/2}$ exceeds
$x^{32/37+\delta}$ for some fixed $\delta>0$ if $\eta$ is small.
The relative error is below $1/2$ after shrinking $\eta$ further, since
the denominator in its exponential is $\log q+o(\log x)$ here.
Divide the weighted count by $\log x$. The modulus may depend on the
interval. This step retains the exceptional class and uses no GRH.

## Choosing a good smaller prime in each block

Write $B=\kappa(\log T)^{1/4}$ and take $Y=\delta_0 B^{1/2-\sigma}$.
For $\sigma>0$ take $Z=\delta_1\sqrt{\log B}$, decreasing $c'$ in the
statement accordingly. For real $v\in(3N/2,7N/4)$ form the digit $h_p$
as above at $v$ in place of $n$. For each odd $p$ put

$$
 M_p=\operatorname{lcm}\big(p,p-1,\{p^{\deg f}-1:
 f\ne X\text{ distinct monic irreducible factor of }H_{h_p}\}\big),
 \qquad M_{\le y}=\operatorname{lcm}_{3\le p\le y} M_p
$$

with $p$ prime. The distinct degree sum besides $X$ is at most $h_p-1$.
Thus $\log M_{\le y}\le y\sum_{p\le y}\log p\ll y^2$.
The pair $(e_p,h_p)$ has $O(p)$ cuts on the block because at most one
power of $p$ lies inside it.

For $\sigma=0$ take the whole block as $I$. Otherwise take a longest
subinterval $I$ on which all pairs through $Z$ are fixed. Its length
$D\gg N\log Z/Z^2$ by the prime number theorem. In either case
$N/D=o(\log B)$. Consider the primes $B<b\le2B$ with
$b\equiv1\pmod{M_{\le Z}}$. Their number is $\gg B/\log B$ for
$\sigma=0$, and $\gg B^{1-\sigma}/\log B$ otherwise by the uniform
count with $x=2B$ and sufficiently small $\delta_1$.

For each such $b$, a fixed positive fraction of $I$ has
$H_{h_b}(1)\ne0$ in $\mathbb F_b$. Keep a side of length at least
$D/2$ with $e_b$ constant and put $w=b^{e_b}$. If $w>D/100$, then
$h_b\le175N/D=o(\log B)$. The positive integer
$L_{h_b}\sum_{a=1}^{h_b}1/a$ is then below $B$ for large $B$, since
$\log L_j=O(j)$. Otherwise the equal digit cells of length $w$ have
no two consecutive zeros, as successive harmonic sums differ by
a unit. Losing the two end cells still leaves a fixed proportion.

For each $v$ at most $O(Y^2/\log B)$ of the candidate primes divide
$M_{\le Y}(v)$. This is negligible for $\sigma>0$ and smaller than the
preceding positive fraction for $\sigma=0$ by choosing $\delta_0$ small.
Integrating over $I$ gives one $b$ for which both $b\nmid M_{\le Y}$
and $H_{h_b}(1)\ne0$ hold on measure $\gg D$. Cutting at all remaining
digits through $Y$ and at $b$ uses $O(Y^2+B)=O(B)$ cuts. Keep one good
open interval of length $\gg D/B$. Requiring $n=(br)^2$ in it gives
an interval for $r$ with right endpoint $x\asymp T/B$ and length
$H\gg D/(TB^2)\ge x/(\log x)^2$ for large $T$.

## The initial progression and local calculations

Start a modulus $Q$ with $8,M_{\le Y}$ and $M_b/b$ as lcm components.
In particular $b\nmid Q$. Prescribe $r\equiv b^{-1}\pmod Q$.
At each odd $p\le Y$, $G_{b^i r^j}(\alpha)$ for a root $\alpha$ of
$H_{h_p}$ depends only on $i-j$, since $b^i r^j\equiv b^{i-j}\bmod M_p$.
This uses the order of $\alpha$ except at 0 and 1, where the values are
1 and $b^i r^j\bmod p$. None vanish because these exponents are units
modulo $M_p$. The leading coefficient contribution
$h_p^{1-b^i r^j}$ likewise depends only on $i-j$. Products over roots
with multiplicity thus give equal normalized prefix residues on each
diagonal, with 1 on the main diagonal. This leaves at most four
nontrivial columns of local characters. Through $Z$ one has
$b\equiv r\equiv1\bmod M_p$, so every prefix residue is 1.

At $b$ the nonzero roots of $H_{h_b}$ satisfy
$(\alpha^r)^b=\alpha$. The map $\alpha\mapsto\alpha^r$ is inverse
Frobenius on the whole root multiset, including 0. There is no root 1.
For $j=1,2$ the products over these roots of

$$
 \Phi_{r^j}(\alpha)=
 (\alpha^{r^j}-1)/(\alpha^{r^{j-1}}-1)
$$

are 1, with denominators nonzero. The leading scalar contributes a
square. Also $\Phi_1$ has nonzero resultant by the choice of $b$.
For $i>0$, $\Phi_{b^i r^j}\equiv\Phi_{r^j}^{\varphi(b^i)}\bmod b$,
so all remaining columns are square units at $b$.

For the larger ramified prime, let $C=b^2$ and define over the integers

$$
 U_C=L_C\sum_{a=1}^C X^a/a,\qquad D_d=\operatorname{Res}(\Phi_d,U_C)
 \quad(d=1,b,b^2).
$$

Modulo $b$ only $(L_C/C)X^C$ survives. Hence all $D_d$ are units there,
with squares for $d>1$. Enlarge $Q$ by the absolute values of the three
$D_d$ and keep the inverse class. This is possible since $b\nmid Q$.
On the unit circle $|U_C|\le L_C(1+\log C)$, giving
$\log Q\ll Y^2+b\log b+C^2\ll B^4$.
At $r>C$, the digit is $C$ with $e_r=2$. All $D_d$ are units at $r$.
For $d>1$, quadratic reciprocity gives

$$
 (D_d/r)=(D_d/b)=1.
$$

Indeed $r\equiv b\bmod8$ and $r\equiv b^{-1}$ modulo each odd prime
factor of $D_d$. The scale $L_C$ contributes a square for $d>1$.
For $j>0$ the reduction $\Phi_{b^i r^j}=\Phi_{b^i}^{\varphi(r^j)}$
over $\mathbb F_r$ again has even exponent. This proves all local
assertions for every prime $r$ eventually chosen in the progression.

## Recovering all eight columns at other primes

Fix a sufficiently large integer $E$ and put $P=T^{2/E}$. Work in

$$
 \mathcal S=((7/12)^{1/E}P,(3/4)^{1/E}P).
$$

Every prime $s$ here is in the second band simultaneously on the block.
For $d=b^i r^j>1$ the local character of $C_{ij}$ is therefore

$$
 \chi_s(G_d(-2))=\chi_s((1-(-2)^d)/3),
$$

provided this value is nonzero. Indeed $H_2=X(X+2)/2$, $G_d(0)=1$,
and $d-1$ is even. These rows only require $r\bmod(s-1)$.

### Two independent projections

The two fixed products $G_b(-2)$ and $G_{b^2}(-2)$ are independent
rational squareclasses. To see it, $G_b(-2)\equiv3\pmod8$, while
$V=G_{b^2}(-2)/G_b(-2)\equiv1\pmod8$ and $V$ is a nonsquare.
For the last point let $a=2^b$, $j=(b-1)/2$. Then

$$
 \sqrt V=a^j(1+a^{-1})^{-1/2}(1+a^{-b})^{1/2}.
$$

The first $j$ terms of $a^j(1+a^{-1})^{-1/2}$ are integers, as
$4^k\mid a$ for $0\le k<j$. The next term has absolute value
$\binom{2j}j4^{-j}$ between $2/a$ and $1/2$. The alternating-series
remainder and the correction for the final factor have total absolute
value at most $1/a+a^{j-b}/2<2/a$. This excludes an integer square root.

By quadratic reciprocity the resulting two characters on reduced classes
modulo $8G_{b^2}(-2)$ are independent. In fact the two odd positive
integers $G_b(-2), V$ divide $G_{b^2}(-2)$ and each nontrivial product
has an odd prime factor of odd multiplicity. The CRT with classes 1
modulo 8 gives both independent sign patterns. The log modulus is
$O(b^2)=o(\log P)$, so the uniform prime count supplies two primes
in $\mathcal S$ giving independent projections to $j=0$.
For each, extend the current reduced class of $r$ to a reduced class
modulo the lcm with $s-1$. Such lifts always exist by prime powers.
Since $s\nmid G_{b^2}(-2)$, the order of $-2$ does not divide $b^2$.
It cannot divide any $b^i r^j$ as $r$ is a unit modulo $s-1$. Both
entire rows are now fixed and nonsingular.

### Supply of further primes

There are $\gg_E P/\log P$ primes $s\in\mathcal S$ with
$s\equiv5\pmod8$ and a prime $u>P^{0.54}$ dividing
$\operatorname{ord}_s(-2)$. Here is the progression detail of the
large-factor argument. Put $L=|\mathcal S|\asymp_E P$. By the prime
number theorem in a fixed progression, the total weight $\log(s-1)$
over these primes before imposing the order condition is
$(1+o(1))L/4$. The 2-part is negligible, since $v_2(s-1)=2$.

* For odd prime powers $q^k\le P^{0.48}$ use Bombieri–Vinogradov
  at both endpoints with the unique reduced class modulo $8q^k$
  specifying $s\equiv5\bmod8$ and $s\equiv1\bmod q^k$. The moduli
  are distinct and within the classical range. The total weighted
  error is $o(L)$ even after multiplying by $\log P$. The contribution
  is at most $(0.48+o(1))L/4$ by
  $\sum_{q^k\le z}\log q/\varphi(q^k)=\log z+O(1)$.
* Powers $q^k>P^{0.48}$ with $k\ge2$ contribute
  $O(P^{0.76}\log P)$ by counting all multiples. For $q\le P^{0.24}$
  sum the geometric tail starting at the first eligible power. For
  larger $q$ sum $O(P/q^2)$.
* For $P^{0.48}<q\le P^{0.54}$, the interval Brun–Titchmarsh bound
  $2L/(4(q-1)\log(L/(8q)))$ gives a contribution at most
  $(2\cdot0.06/0.46+o(1))L/4$ by the same weighted prime sum.

A positive fraction of the weight remains, giving the required number
with $u\mid s-1$. This factor is simple and unique. If it misses the
order, then $s$ divides some $(-2)^a-1$ with $a<P^{0.46}$. The product
of these integers has log absolute value $O(P^{0.92})$, so we may
discard all such primes. We can also demand that $u$ avoid the current
modulus for $r$. Its logarithm stays $O_E(\log P)$, so only $O_E(1)$
values of $u$ are forbidden, each losing $O(P^{0.46})$ primes.

### Extending the row span

Suppose fewer than eight rows have been fixed. Choose a nonzero binary
vector perpendicular to them. It has some $j>0$ component because the
first two projections were independent. We construct another fixed row
on which its product is negative.

Take a fresh prime as above and put $h=(s-1)/u$. Extend the progression
to a reduced class $r\equiv t\bmod h$ compatibly with all prior choices.
The residue $x=r\bmod u$ is still free and we take $x\ne0$. Decompose
$-2=\theta g$ in $\mathbb F_s^\times$ with $g$ of order $u$ and
$\theta$ of order dividing $h$. As $s\equiv5\pmod8$, $-2$ is a
nonsquare and $4\mid\operatorname{ord}(\theta)$. Each numerator is

$$
 1-\theta^{b^i t^j} g^{b^i x^j}.
$$

All are nonzero by coprimality of the two component orders and $u>b$.
For a polynomial $F$ of degree $O(b^2)$ with a simple nonzero root
over the algebraic closure, we use

$$
 \left|\sum_{x\bmod u}\chi_s(F(g^x))\right|\ll b^2\sqrt s=o(u).
$$

Indeed substitute $z^h$ for the argument, sum over nonzero $z$, and
divide by $h$. The substitution preserves a simple nonzero root as
$s\nmid h$. The Weil bound for polynomial quadratic character sums
(e.g. Lidl–Niederreiter, *Finite Fields*, Theorem 5.41) applies with
degree $O(hb^2)$. This also handles Laurent expressions after clearing
poles with an even power of the argument.

If the vector uses any $j=1$ column, multiply its signs at $x,-x$.
All $j=0,2$ terms cancel. Up to squares, the expression in $y=g^x$ is

$$
 \prod_{i\text{ used at }j=1}
 (1-\theta^{b^i t}y^{b^i})(1-\theta^{b^i t}y^{-b^i}).
$$

For the largest selected $i$ these two root sets are simple and
disjoint because $4\mid\operatorname{ord}(\theta)$ and $b^it$ is odd.
All smaller pairs together have fewer roots. Thus the bound just proved
ensures a negative pair product at some $x\ne0$. One of the two rows
has the desired sign.

Otherwise the moving part uses only $j=2$. Write its sign as $f(x^2)$,
where $f(v)$ is the character of the product including the fixed
nonzero scalars and factors $1-\theta^{b^i t^2}g^{b^i v}$.
For distinct $a,d\in\{1,2,3\}$,

$$
 \sum_{v\bmod u}f(a^2v) f(d^2v)=o(u).
$$

In the polynomial in $g^v$ the largest degree is $\max(a,d)^2 b^i$
for the largest selected $i$. It exceeds the sum of all other degrees
for large $b$, and its binomial has simple nonzero roots. This proves
the estimate as before. For $A(v)=\sum_{a=1}^3 f(a^2v)/3$, the average
of $A^2$ is therefore at most $1/3+o(1)$. The average of $f(x^2)$
equals that of $A(x^2)$ by permutation. Its absolute value is at most
$\sqrt{2/3+o(1)}$ by Cauchy–Schwarz and at most two preimages per square.
Both signs occur away from zero. Fix the chosen $x$ by CRT, preserving
all prior rows. This increases the rank by one. Six extensions suffice.

## Final count and controls

The final reduced class for $r$ has log modulus at most
$O(B^4)+8\log P$. Take the uniform prime-count exponent $\eta$ small
with $3\eta/2<\epsilon/2$, then $E$ large and $\kappa$ small so the
modulus is at most $x^\eta$. The interval already obtained has
$H\gg T/(\log T)^2$, implying the bound $H\ge x/(\log x)^2$ used
above. The uniform count supplies $\gg_{\epsilon,\sigma}T^{1-\epsilon}$
primes $r$. All choices of the eight test rows precede this count.

Replay with Python 3.12.16 and SymPy 1.14.0.

```sh
python3 Yamamura/Research/check_ramified_semiprime_obstruction.py
lake env lean -DwarningAsError=true Yamamura/Research/RamifiedSemiprime.lean
```

For $b=13$, $r=50874277$, $n=437404458186091201$ the checker uses
binary geometric sums modulo the digit polynomial and integer
resultants at the large ramified prime. It finds all eight local
squares at $2,3,5,b,r$ and six negative symbols at 7 whose product is
positive. Eight primes give rank eight at common exponent 4. On one
fiber all 63 nonempty moving products attain both signs, including 56
by opposite pairs. This tests the local conclusions independently of
the very large sufficient CRT prescription. It does not test the
asymptotic estimates. Local run about 6 s and 64,016 KiB peak RSS.

Lean 4.36 verifies `Yamamura.Research.RamifiedSemiprime.resultant_square`
for the reduction of an integer polynomial at the smaller ramified prime.
Its hypotheses include the splitting field, nonvanishing at 1, and
$x^{br}=x$ on the whole root multiset. It gives a nonzero square in
the base field for each $\Phi_{r^{j+1}}$. The next formal step is to
derive the root hypothesis from the period of each irreducible factor
of the harmonic reduction. The remaining local, rank and counting
arguments also await formalization.

The [companion estimate](semiprime-rank-saving.md) bounds how many semiprime roots can lack sufficient independent second-band rows. Its statement separates the unconditional ranges from those requiring Dirichlet GRH.
