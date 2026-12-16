# Rigidity of universal affine maps for the second band

A paper obstruction for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871),
concerning both odd witness obligations. The
[adaptive sieve](https://github.com/porarrirr/yamamura-conjecture/pull/927)
leaves a small exceptional set. One possible next step would turn one
exception into many by maps preserving the local tests. Here is a
restriction on that approach, independent of the sieve's splitting input.

## Statement

Put $I_T=[T,21T/20]\cap(2\mathbb Z+1)$ for positive integers $T$.
Call a prime $p\ge5$ common if for some $e\ge1$

$$
2p^e\le T^2,\qquad (21T/20)^2<3p^e.
$$

At $p$ an integer $x$ passes if it is odd and

$$
\chi_p\big(3(1+2^{x^2})\big)\ge0,
$$

where $\chi_p$ is the Legendre symbol, including $\chi_p(0)=0$.
This is the complement on $I_T$ of the
[local nonsquare test](../../Yamamura/Research/OddSquareCriterion.lean)
for that common prime.

A polynomial $F$ with integer coefficients **preserves each test** in a
family if for every $p$ in it, and every tuple of inputs from $I_T$ that
all pass at that $p$, the output passes at that $p$. Inputs can vary with
$p$. We do not require the output to be in $I_T$ in this definition.

**Theorem.** Fix $C>0$ and a positive integer $D$. For all sufficiently
large $T$ take the common primes with $e=4$. Let $F$ have any finite
number of inputs, degree at most $D$ in each variable, and coefficients
of absolute value at most $T^C$. Suppose $F$ preserves each test.
If $F$ has degree **exactly one** in an input $x$, then $F=a x$ for an
integer $a\ne0$. If even one tuple from $I_T$ has output in $I_T$, then
$a=1$.

In particular every nonconstant affine map of a vector of inputs
satisfying these requirements is a projection. The same holds for
polynomials affine separately in every input, including mixed products.
Such maps cannot produce any new root in the window from one or more
old ones. Constant maps would require already knowing an output that
passes every test.

This is a **universal** obstruction. It does not apply to maps required
to work only on simultaneous survivors, or only at one prescribed
root. Nor does it treat polynomials of degree at least two in each
active variable. No residual root is excluded here.

## 1. Finite criterion

Take a finite family of common primes with $p-1\le T/20$. For each
choose a distinct odd prime $s\ge7$ dividing $\operatorname{ord}_p(2)$
with $s^2\nmid p-1$. Set $d=(p-1)/s$. For odd $u\bmod d$ write

$$
E_u=\{z\in\mathbb F_s:\ x\equiv u\bmod d,\quad x\equiv z\bmod s
\ \text{gives a passing }x\}.
$$

The test depends only on $x\bmod(p-1)$. Every odd class has a
representative in $I_T$, and $E_u=-E_u$ since changing the sign of
$z$ preserves $x^2$ modulo $p-1$. Suppose for every such fibre that

$$
2s/5<|E_u|<3s/5. \tag{1}
$$

For the full polynomial statement also assume $s>15D$ and

$$
|\{c\in\mathbb F_s^\times:c E_u=E_u\}| < (s-1)/(3D). \tag{2}
$$

For coefficients bounded by $B\ge1$ it suffices that
$W=\prod s>B^2$.

**Unary step.** If $x\mapsto ax+b$ preserves the test at $p$, then
$s\mid ab$. Indeed suppose $s\nmid a$. The map $\psi(u)=au+b\bmod d$
takes odd classes to odd classes because every $E_u$ is nonempty.
It has a cycle, even when $a$ is a nonunit modulo $d$. Along the cycle

$$
a E_u+b\ \subseteq\ E_{\psi(u)}
$$

has nondecreasing cardinalities, hence equality at every step.
The target is invariant under reflection about $b$ by symmetry of the
source, and about zero by its own symmetry. It is therefore invariant
under translation by $2b$. A nonempty proper subset of the additive
group of prime order cannot admit a nonzero translation, so $s\mid b$.

**Affine maps.** For $F=b+\sum_i a_i x_i$ only (1) is needed. If
$s\nmid a_i$, freeze all other inputs at any passing values. The unary
step gives $b+\sum_{j\ne i}a_j x_j=0\bmod s$ for every such choice.
Varying each $x_j$ over two different members of a fibre shows
$s\mid a_j$ for all $j\ne i$, then $s\mid b$. Thus $W\mid a_i a_j$
for every $i\ne j$ and $W\mid a_i b$ for every $i$. The height bound
forces all these products to vanish in $\mathbb Z$.

**Polynomial extension.** Write $F=A(Y)x+H(Y)$ with $A$ nonzero.
At a fixed $p$ freeze the complementary residues of $Y$ modulo $d$
and vary the residues modulo $s$ on the resulting product of fibres.
Every point of this grid is realized by passing inputs. For each $Y$
with $A(Y)\ne0\bmod s$ the unary step gives $H(Y)=0\bmod s$.
All those specializations induce the same map on odd classes modulo
$d$. Choose one step $u\mapsto v$ of a cycle of that map. Then

$$
A(Y)E_u=E_v
$$

for all of the nonzero slopes. Their ratios belong to the stabilizer
in (2), so the number of distinct nonzero slopes is less than
$(s-1)/(3D)$.

If $A$ were nonconstant modulo $s$, specialize all but one variable
on this grid to obtain a nonconstant polynomial of degree at most $D$.
This is possible because a nonzero coefficient polynomial in the
remaining variables cannot vanish on the whole grid, by induction
using the root bound and (1). The resulting line supplies more than
$(2s/5-D)/D$ distinct nonzero slopes by the same root bound. Since
$s>15D$ this contradicts (2).

So every nonconstant coefficient of $A$ is divisible by every $s$,
and $W>B$ forces $A=a\ne0$ in $\mathbb Z$. For every $s\nmid a$ the
grid root bound applied to $H$ gives $H=0$ as a polynomial modulo $s$.
Consequently $W$ divides $a$ times each coefficient of $H$. As
$W>B^2$, $H$ is identically zero. Finally an integer multiple of an
element of $I_T$ lies in $I_T$ only for multiplier $1$.

## 2. Availability of the fibres

We include the argument to specify the unconditional analytic inputs.
It adapts §§2–3 of the
[#228 sieve](https://github.com/porarrirr/yamamura-conjecture/blob/ad37f3f48c86dad476a7ef81445db3202d481f1c/research/strategies/single-private-order-large-sieve.md).

Put $P=(T^2/2)^{1/4}$ and $\alpha=(4/5)^{1/4}$. All primes in
$(\alpha P,P]$ are common with $e=4$, and $p-1\le T/20$ for large $T$.
There are $\gg P/\log P$ such primes with a prime $s>P^{0.55}$ in the
order of $2$. Indeed, by the prime number theorem the total
$\log(p-1)$ weight is $(1-\alpha+o(1))P$. Split it into $\log\ell$
for prime powers $\ell^j\mid p-1$.

* For $\ell^j\le P^{0.49}$ Bombieri–Vinogradov at the two endpoints
  bounds the contribution by $(0.49+o(1))(1-\alpha)P$.
  Here $\sum_{\ell^j\le z}\log\ell/\varphi(\ell^j)=\log z+O(1)$
  and the error summed over moduli absorbs the extra $\log P$ weight.
* Higher powers above that cutoff with $j\ge2$ contribute $o(P)$
  by summing $P\log P/\ell^j$ and splitting at $\ell=P^{0.245}$.
* For $P^{0.49}<\ell\le P^{0.55}$ use
  [Brun–Titchmarsh, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)
  with interval length $(1-\alpha)P$ and modulus $\ell$.
  Partial summation bounds the contribution by
  $(2\int_{0.49}^{0.55}(1-v)^{-1}dv+o(1))(1-\alpha)P$.

Since $0.49+2\log(0.51/0.45)<0.75$, positive weight remains above
$P^{0.55}$. This large factor $s$ is unique and simple. Losing it
from the order forces $p\mid\prod_{1\le j\le P^{0.45}}(2^j-1)$,
costing $O(P^{0.9})$ primes by the logarithm of the product.
Each $s$ serves at most $P^{0.45}$ primes, so retaining one $p$ for
each $s$ gives $\log W\gg P^{0.55}$, more than $2C\log T$.

For balance let $e_d,e_s$ be the CRT idempotents modulo $p-1$ and set
$U=2^{e_d u^2}$, $g=2^{e_s}$ in $\mathbb F_p^\times$. The order of
$g$ is $s$. Membership in $E_u$ is $f(z^2)\ge0$, where

$$
f(t)=\chi_p(3(1+U g^t)).
$$

For any fixed $j\ge1$, uniformly in $c\in\mathbb F_s^\times$ and $u$,

$$
\sum_{w\in\mathbb F_s} f(c^2 w^{2j})=o(s). \tag{3}
$$

To see this, fix an integer $R\ge2$ and average over replacing $w$ by
$aw$ for $1\le a\le R<s$. Let
$M(t)=R^{-1}\sum_{a=1}^R f(a^{2j}t)$. For $a<b\le R$,

$$
\left|\sum_{t\bmod s} f(a^{2j}t)f(b^{2j}t)\right|
\ll_{R,j}\sqrt p.
$$

Replace $g^t$ by $y^d$ over $y\in\mathbb F_p^\times$ and divide by $d$.
The binomials $1+U y^{d a^{2j}}$, $1+U y^{d b^{2j}}$ are separable
for large $p$ and the latter has a simple root outside the former
over the algebraic closure. Their product is not a square up to a
constant. The quadratic character bound of Weil gives the estimate,
including the omission of $y=0$. Hence
$s^{-1}\sum_t |M(t)|^2\le 1/R+O_{R,j}(\sqrt p/s)$.
Pull back by $t=c^2w^{2j}$ at a cost of at most $2j$ in this second
moment, then apply Cauchy–Schwarz. Letting $P$ grow first and then
$R$ proves (3).

There are at most $2j$ zeros in (3). Taking $j=1,c=1$ proves (1).
If (2) failed, the stabilizer would have index $j\le3D$ and thus
equal the subgroup of $j$th powers. Its cosets are parametrized by
$c w^j$ for $w\ne0$. By (3) every such coset has both passing and
failing elements for large $P$. Invariance under that subgroup would
make each coset homogeneous, a contradiction. This proves (2).

The finite criterion also applies directly to the common test primes
on a dense graph in #927 whenever such a graph is supplied. Its
$\gg S/\log P$ distinct column primes $s\asymp S$ give $\log W\gg S$
with $s>P^{0.54}$ and $\log T\asymp P^{1/200}$. The balance argument
only used $\sqrt p/s=o(1)$. Even deleting $O(\sqrt P)$ test primes
leaves these bounds valid after retaining one edge per column.

## 3. Finite controls

Run with Python 3.12.16 from the repository root.

```sh
python3 Yamamura/Research/check_affine_band_rigidity.py
```

The [script](../../Yamamura/Research/check_affine_band_rigidity.py)
takes $T=1{,}115{,}000$ and the seven primes
$823,839,853,857,863,877,887$. It checks all fibre sizes, symmetries
and stabilizers for (1) and (2) with $D=4$, and verifies
$W=6078278191232419>T^2$. It exhausts all $5{,}131{,}984$ unary
coefficient pairs modulo the respective $p-1$, including nonunits,
checking $s\mid ab$ for every test-preserving pair.

As a control on the quantifiers, exactly 212 inputs in the window pass
these seven tests simultaneously. Translation by 288 carries the first
one, $1{,}115{,}183$, to the second, $1{,}115{,}471$, and fails the
universal property. Neither value is asserted to be residual.
