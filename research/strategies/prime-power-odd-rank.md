# Odd valuations in separate prime-power layers

Mathematical research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
For a square full product we obtain the explicit necessary
cost $m\Omega(m)/96$ in (7) at every composite root in the residual
range, using the external Dedekind zeta statement. The projections
and the finite example use no zero hypothesis. All statements here are
paper candidates. The example shows why an implication from high ideal
rank alone to an odd rational column would fail even for the actual
polynomial on a prescribed set of primes.

## 1. What survives other layers?

Fix an odd square $n=m^2$, $3M/2<n<7M/4$, with $M$ the largest power
of 2 below $n$. Put $L=\operatorname{lcm}(1,\ldots,n)$,
$A=L(1+\sum_{i=1}^n X^i/i)$ and $K_e=\mathbb Q(\zeta_e)$ for $e\mid n$,
choosing compatible primitive roots. Put
$$
 z_e=\zeta_e^{-M}A(\zeta_e),\qquad
 R_e(Z)=\operatorname{Res}(\Phi_e,A+Z),\qquad
 W=\prod_{e\mid n,\ e>1} R_e(0).
$$
Use the common field $K_n$. For a set $P$ of rational primes away
from $2m$ write $V_e(P)$ for the binary span of the vectors
$$
  (v_{\mathfrak P}(\tau z_e)\bmod 2)_{\mathfrak P\mid p,\ p\in P},
       \qquad \tau\in\operatorname{Gal}(K_e/\mathbb Q).
$$
Extension to $K_n$ just repeats the valuations, since these places
are unramified. The term *layer* will refer to one prime-power
conductor $d=q^j>3$ dividing $n$. The other conductors still matter
for $W$.

Let $D=\varphi(d)$ and $s=D/2$. Use either row of this table.

| Mode | Allowed rational primes $P_d$ away from $2m$ | $r_d$ |
| --- | --- | ---: |
| All | all | $s-1$ if $j=1$, and $s-s/q$ if $j>1$ |
| Restricted | $p\equiv1$ or $-1\bmod d$ | $\varphi(s)$ |

**Rank statement.** Assume the zero-free strip of §3 with exponent
$\delta$. There is a constant $c>0$ such that for sufficiently large
$n$, if
$$
 D\left(\log(2n)+\sum_{p\in P_d\setminus P}\log p\right)
                 < c n^\delta,                                      \tag{1}
$$
then
$$
 \dim\big((V_d(P)+U_d(P))/U_d(P)\big)\ \ge r_d,\quad
 U_d(P)=\sum_{e\ne d,\ e\mid n,\ e\ {\rm prime\ power}} V_e(P).        \tag{2}
$$
One can additionally put all $V_e(P)$ with $d\nmid e$ into $U_d(P)$.
Only the omitted primes where at least one $z_{q^i}$, $i\ge j$, has
an odd valuation need be counted in (1). Thus $P$ may be finite.
In restricted mode take $P$ to consist only of primes in $P_d$ if
desired. A prime congruent to $-1$ has residue degree two in $K_d$.

These are **simultaneous** bounds. For any collection of eligible
layers and a common $P$, choose $r_d$ actual conjugates in each
layer as in §2. All chosen vectors are independent even modulo the
span of the remaining prime-power layers. Indeed in a putative
relation, a selected layer occurring nontrivially would contradict
its individual independence modulo all the others. Along a chain
$q,\ldots,q^b$ the all-primes ranks telescope to
$\varphi(q^b)/2-1$, assigning zero to $d=3$. No restriction on the
size of higher layers used for cancellation is imposed.

[Earlier #284](https://github.com/porarrirr/yamamura-conjecture/pull/284)
studies rational norms, [#472](https://github.com/porarrirr/yamamura-conjecture/pull/472)
primitive dyadic projections, [#500](https://github.com/porarrirr/yamamura-conjecture/pull/500)
the neutral band, and [#935](https://github.com/porarrirr/yamamura-conjecture/pull/935)
the full local rank and ideal ranks with class group losses. Here
the extra step is isolation of **one prescribed layer modulo all
other prime powers**, followed by an odd-place estimate uniform in
their coefficients and the lost prime pool. There is no hypothesis
on a class group.

## 2. A difference operator and a norm

Use the cyclic group $G=(\mathbb Z/d)^\times$, generator $g$,
and $H=G/\{1,-1\}$ of size $s$. Lift elements compatibly to the
$q$-part of $\operatorname{Gal}(K_n/\mathbb Q)$ and act identically
at the other prime factors. Only individual lifts are needed.
Products in the integral group ring act multiplicatively on elements.

* In all-primes mode take $T=1-\sigma_g$ for $j=1$.
  For $j>1$ use $T=1-\sigma_u$ with $u$ of order $q$ in $G$.
* In restricted mode choose for each prime $\ell\mid s$ an element
  $u_\ell$ of order $\ell$ in $G$ for odd $\ell$, and of order
  four for $\ell=2$. Put $T=\prod_{\ell\mid s}(1-\sigma_{u_\ell})$.

In both modes the augmentation is zero. For $j>1$ one factor
fixes $K_{q^{j-1}}$, so $T$ kills the multiplicative contribution
of every $z_e$ with $d\nmid e$. For $j=1$ this follows from the
chosen lifts at the other primes.

Suppose a product of conjugates representing a potential relation
has even valuations above $P$. Apply $T$ in $K_n$. What is left
lies in $K_{q^b}$, $b=v_q(n)$, because the other terms were killed.
**First restrict** to this field, then take its norm to $K_d$.
The restriction preserves even valuations by unramifiedness. A norm
directly from $K_n$ could multiply the desired digit by an even
degree. Write $B$ for the resulting element of $K_d^\times$. The norm
preserves even valuations above $P$, and on the $d$-term it acts by
the odd power $q^{b-j}$. On a layer $q^i$, $i>j$, it is the norm
from $K_{q^i}$ followed by an odd power.

In restricted mode $B$ also has **zero** valuations above every
$p\nmid 2m$ outside $P_d$. Indeed it is $C^T$ for some $C\in K_d^\times$,
and the cyclic decomposition group generated by $p\bmod d$
contains a chosen $u_\ell$ if its image in $H$ is nontrivial.
For an odd prime divisor of the image order this follows from
uniqueness of the subgroup of that order. If the image has even
order the decomposition group has order divisible by four.
The corresponding difference kills the valuation at every place
above $p$.

### How many choices keep the first digit nonzero?

The dyadic digit $\lambda(x)=(x-1)/2\bmod2$ is additive on products
of local units congruent to 1 modulo 2. For every $e>1$,
$$
 \lambda(z_e)=\frac{L/M-1}{2}+\zeta_e^{M/2}+\zeta_e^{-M/2}\pmod2 .
$$
Only denominators $M/2,M,3M/2$ occur modulo four. This also proves
nonvanishing of all values. The scalar dies under $T$. For $i>j$,
tracing either root from $q^i$ to $q^j$ gives zero, by the complete
fibre of size $q$ in the last step. Thus **all coefficients of all
higher layers are free**.

For the $d$-term, send a basis label $a$ of $\mathbb F_2[H]$ to
$\zeta_d^{aM/2}+\zeta_d^{-aM/2}$ in $\mathcal O_{K_d}/2$.
Multiplication of the exponents by $M/2$ permutes the labels.
For $j=1$ the map is injective. For $j>1$ its kernel consists exactly
of sums constant on fibres of $H\to(\mathbb Z/q^{j-1})^\times/\{\pm1\}$.
Indeed a polynomial of degree $<d$ supported on unit exponents
vanishes precisely when it is a multiple of
$\Phi_d=\sum_{k=0}^{q-1}X^{k d/q}$. The multiplier has degree $<d/q$,
giving exactly the fibre relations. When $j=1$ the absent constant
term rules out the nonzero multiple. Pairing opposite exponents gives
the asserted description in $H$.

At $j>1$ the image of $T$ intersects this kernel trivially. Summing
over the subgroup of order $q$ acts as the identity on the kernel
and as zero on the image. In all-primes mode the difference has
rank $s-1$ or $s-s/q$ by counting cycles. In restricted mode take
the tensor product over the Sylow factors of $H$. On a cyclic
factor of order $\ell^a$ the corresponding difference has rank
$\ell^a-\ell^{a-1}$, also in characteristic two at $\ell=2$.
The product rank is $\varphi(s)$.

Select translates of $T$ forming a basis of the image. They can
include the identity translate, since the image is nonzero and
all translates are equivalent under permutation. Choose the matching
**raw** conjugates of $z_d$ as the columns in (2). Every nonempty
binary product has $\lambda(B)\ne0$, even with the other layers
present. A square root of $B$ would reduce to 1 at 2 since 2 is
unramified, so its square would be 1 modulo 4. Therefore $B$ is
nonsquare.

## 3. Analytic input and odd places

Use the hypothesis $Z_\delta$ that the Dedekind zeta functions of
$K_d$ and $J=K_d(\sqrt B)$ have no zeros in $\Re s>1-\delta$ for
the tests under consideration, $0<\delta\le1/2$. Two readings are
useful.

* For $\delta=10^{-6}$ one can use Theorem 1.2 in
  [Primitive roots for every admissible integer base, October 2026](https://mathcommunity.github.io/oai-math-revised/papers/Primitive-roots-for-every-admissible-integer-base-October-4-2026/primitive-roots-all-integer-bases.pdf)
  as an external input. Put $F=K_{\operatorname{lcm}(12,d)}$.
  The extension $FJ/F$ has degree at most two. Its zeta factors
  over $F$ are covered by that theorem, including the principal
  factor. The extensions $FJ/J$ and $F/K_d$ are abelian by base
  change. Their nontrivial Hecke factors are entire, so zeros
  downstairs away from 1 persist upstairs. This gives the asserted
  strip for both fields.
* The stronger choice $\delta=1/2$ uses Dedekind GRH for these
  fields. The quadratic extensions $J$ need not be abelian over
  $\mathbb Q$. **Dirichlet GRH alone has not been shown to give this
  choice.** Neither input is asserted as a Lean result.

Choose a fixed nonnegative nonzero smooth $f$ supported compactly
inside $(1/2,1)$. For a number field $E$ write
$$
 \Theta_E=\sum_{\mathfrak p,k\ge1}\log N\mathfrak p\,
                    f((N\mathfrak p)^k/n),
$$
where the first index runs over prime ideals. By Lemma 9.2,
especially (9.8)–(9.9), of the same paper, under $Z_\delta$
$$
 \Theta_E=n\int f(u)\,du+
       O_f\big(n^{1-\delta}(\log|\Delta_E|+[E:\mathbb Q])\big).
$$
The constant is uniform in the field. This uses rapid decay of the
Mellin transform against the zero count on intervals of height one.

If $p$ is odd and $n/2<p^a<n$, then $A\equiv(L/p^a)X^{p^a}\bmod p$.
Every $z_e$ is a local unit with the same squareclass as the rational
scalar $L/p^a$ at every place over $p$, by odd order of the roots
and Hensel lifting. This includes ramified places. The differences
in $T$ have augmentation zero. Equivalently after the other factors
are killed, write $B=C^T$ with $C$ a product of relative norms of
$q$-power values. The scalar in each norm is raised to its extension
degree and remains the same at every place. Thus $B$ is a local
square everywhere over $p$.

In $2\Theta_{K_d}-\Theta_J$ every term over an odd prime cancels by
splitting, since a contributing norm power is itself a rational prime
power in the band. Above 2 there is at most one rational power in
the open interval and the total is $O_f(D)$. Comparing the nonzero
main term and using $|\Delta_J|\ge|\Delta_{K_d}|^2$ gives
$$
 \log|\Delta_J|+D\gg_f n^\delta.
$$
At odd places quadratic ramification occurs exactly at odd valuations
of $B$ and has discriminant exponent one. At dyadic places $B$ is a
unit so the relative discriminant divides $(4)$ there. Consequently
$$
 \log|\Delta_J|\le 2D\log d+D\log4+
   \sum_{\mathfrak p\nmid2,\ v_{\mathfrak p}(B)\ {\rm odd}}
                         \log N\mathfrak p .
$$
The primes of $m$ cost at most $D\log m$. After decreasing an absolute
positive constant $c_0$, this proves
$$
 \sum_{\mathfrak p\nmid 2m,\ v_{\mathfrak p}(B)\ {\rm odd}}
        \log N\mathfrak p\ \ge c_0 n^\delta-4D\log(2n).               \tag{3}
$$
If a relation held on $P$ the left side could be at most
$D\sum_{p\in P_d\setminus P}\log p$, by §2. The summand is zero if
no layer $q^i$, $i\ge j$, has odd depth over $p$. Choosing
$c<c_0/4$ proves (1)–(2).

## 4. A necessary cost for a rational square

For $p\nmid2m$ let $k_{e,p}$ count the roots of exact order $e$ whose
unramified lifts have odd depth in $A$. This is the sum of residue
degrees of the odd places of $z_e$ over $p$ in $K_e$. Each depth,
even a very large odd one, counts once per geometric root. In (3)
use just $B=z_d^T$, which has nonzero first digit by §2.
A difference can at most double the support weight because conjugation
permutes places and preserves the norm. Hence
$$
 \sum_{p\in P_d} k_{d,p}\log p\ \ge\
   \frac{c_0 n^\delta-4D\log(2n)}{b_d},\qquad
 b_d=\begin{cases}
  2 &\text{all primes},\\
  2^{\omega(s)} &\text{restricted}.
 \end{cases}                                                        \tag{4}
$$
Here $\omega$ counts distinct prime factors. In all-primes mode
every $d>3$ that is a prime power dividing $n$ with $d\le n^{\delta/2}$
therefore costs $\gg n^\delta$ for sufficiently large $n$. The
count is additive over layers even when the same prime occurs many
times.

For the connection to the actual target let $k_p=\sum_{e\mid n,e>1}
k_{e,p}$, $F(Z)=\prod_{e\mid n,e>1} R_e(Z)$ and
$H_*=\gcd(W,F'(0))$. All conductors participate. If $W$ is a square
then $k_p$ is even since $k_p\equiv v_p(W)\bmod 2$. Every term in
the derivative omits only one root, so at least $k_p-1$ positive
depths remain if $k_p>0$. Thus
$$
 \log H_*\ \ge\ \sum_{p\nmid2m}\lfloor k_p/2\rfloor\log p
     \ \gg\ n^\delta\,
       \#\{d=q^j\mid n: 3<d\le n^{\delta/2}\}.                       \tag{5}
$$
In particular at a fixed prime base $m=q^a$, as $a$ grows this
requires $\gg_{q,\delta} n^\delta\log n$ in the third quarter.

### Explicit version at the repository cutoff

Here we use $Z_{1/2}$ for the actual tests. The external theorem
[openai/math, family 384, pinned scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md)
is for every number field. The
[independent check and exact statement](https://math.mit.edu/~drew/erh/index.html)
cover the theorem `OAI.NumberTheory.ERH.extended_riemann_hypothesis`
for analytic continuations agreeing with the ideal Dirichlet series
in real part greater than one. Apply it to the ordinary continuations
for $K_d,J$ in the open strip. On $\Re s=1$ use standard Dedekind
zeta nonvanishing, also immediate away from the pole by applying
$3+4\cos t+\cos(2t)\ge0$ to the logarithmic Euler product.
This references an external input on Lean 4.34.1. The estimate below
has not been connected to it in this project's Lean 4.36.0 build.

For $m\ge1\,284\,239$ replace the right side in (3) by
$$
   B_d=m/6-D(2\log d+\log m+4).                                     \tag{6}
$$
Here are details so the dependence on the degree and the quadratic
extension can be checked. Use the triangular smoothing of
[#910, §4](https://github.com/porarrirr/yamamura-conjecture/blob/087e056cedcc9b04fda250dfd45309be06b36924/research/strategies/cm-fourth-depth.md)
with $X=n/\sqrt2$, $h=\log(2)/4$,
$$
 w(u)=(u/X)^{-1/2}(2h-|\log(u/X)|)_+/(4h^2),\qquad
 G(s)=\left(\frac{\sinh(h(s-1/2))}{h(s-1/2)}\right)^2 .
$$
The transform is $X^sG(s)$, $G(1)=G(0)\in[1,2]$, and $0\le w\le4$.
Replace $f(u/n)$ by $w(u)$ in the same signed sum. At 2, a prime
of $K_d$ of residue degree $f_0$ contributes at most $2f_0\log2$
before weighting at the one possible rational power. This follows
by checking split, inert and ramified cases in a quadratic extension.
Thus the signed sum has absolute value at most $8D\log2$.

The signed logarithmic derivative corresponds to
$\zeta_{K_d}^2/\zeta_J=\zeta_{K_d}/L_{K_d}(\chi)$ where $\chi$ is
quadratic. Its nontrivial zero and pole terms, counted without
signs, are bounded by the zeros of $\zeta_J$ with multiplicity,
by the holomorphy of the nonprincipal Hecke factor. Both fields
are totally imaginary. Their trivial zero orders at negative integers
cancel, and the signed order at zero is $2(D/2-1)-(D-1)=-1$.
The pole at one contributes $XG(1)$. These residue calculations
follow by Mellin inversion: on each fixed strip take heights avoiding
zeros with logarithmic derivatives $O_J(\log^2 T)$ using the local
zero count and partial fractions. Horizontal integrals tend to zero
by quadratic decay. On the lines $\Re s=-k-1/2$ the functional
equation and the absolutely convergent series on the reflected side
bound the derivatives by $O_J(\log(2+k+|\Im s|))$, while the kernel
gives geometric decay $(2/n)^k$.

For $\rho=1/2+i\gamma$, $0\le G(\rho)\le100/(100+\gamma^2)$.
Indeed $\mathrm{sinc}^2 x\le3/(3+x^2)$ follows from the sine product
and $1-t\le e^{-t}$ for $|x|<\pi$, and from $1/x^2$ beyond,
with $10h>\sqrt3$. Pairing zeros of the completed entire $\xi_J$
about the centre in its logarithmic derivative gives
$$
 \sum_{\rho_J}G(\rho_J)\le 10\,\xi'_J/\xi_J(10.5)
                  \le 5\log|\Delta_J|+2.1+5.2D .
$$
See [Grenié–Molteni, §2](https://arxiv.org/abs/1312.4463) for the
completed function. Here $J$ has $D$ complex pairs. The Euler
derivative of $\zeta_J$ is nonpositive at 10.5 and
$\Gamma'/\Gamma(10.5)\le\log(10.5)$ by Jensen, with
$10\log(10.5/(2\pi))<5.2$. Therefore
$$
 X\le \sqrt X(5\log|\Delta_J|+2.1+5.2D)+2+8D\log2 ,
 \qquad \sqrt X\le 5\log|\Delta_J|+8D .
$$
Since $\sqrt X>5m/6$, the discriminant upper bound in §3 yields
(6), using $\log4+8/5<4$. In (1) one may now use the explicit
condition $D\sum_{p\in P_d\setminus P}\log p<B_d$, with the same
support restriction as before. In (4) the bound is $B_d/b_d$.

For $d\le\sqrt m$ we get $B_d\ge m/8$, because
$\sqrt m/24\ge2\log m+4$ already at the cutoff and the gap is
increasing there. Thus a square $W$ requires
$$
 \boxed{\quad
 \log H_*\ \ge\ \sum_{p\nmid2m}\lfloor k_p/2\rfloor\log p
 \ \ge\ \frac14\sum_{\substack{d=q^j\mid n\\d>3}}\max(0,B_d)
 \ \ge\ \frac{m\Omega(m)}{96}\quad}                                  \tag{7}
$$
for every **composite** root in the specified range. Here $\Omega$
counts factors with multiplicity. The factor $1/4$ comes from the
two translates in all-primes mode and pairing the surviving roots.

To check the last constant, at least $\Omega(m)/3$ eligible layers
lie below or at $\sqrt m$. If some prime exceeds $\sqrt m$ its
exponent is one and all powers of the other primes through their
exponents in $m$ fit. For a factor 3 with exponent $a$, omit 3 itself
and use $3^2,\ldots,3^a$, or just 9 when $a=1$. These are divisors
of $n$ and there are at least $a/2$ of them. This gives at least $(\Omega(m)-1)/2$ layers when a
large prime is lost, enough for $\Omega(m)\ge3$. For $\Omega(m)=2$
the smaller factor supplies one layer, using 9 in the case of 3.
If every prime is at most $\sqrt m$, each $q\ge5$ with exponent $a$
supplies at least $\max(1,\lfloor a/2\rfloor)\ge a/3$ layers.
For 3 the layers from 2 through $\min(2a,6)$ suffice for $1\le a\le8$
since $3^6\le\sqrt m$, and $\lfloor a/2\rfloor-1\ge a/3$ for $a\ge9$.
This argument gives no such bound for a prime root.

The discriminant is $nW/L^{n-1}$. To contradict a square one still
needs an upper bound below the required cost, or a rational odd
valuation by a different argument. Neither (2) nor (5) excludes
paired contacts. In particular (2) does not quotient out arbitrary
mixed conductors divisible by the chosen $d$.

## 5. Mixed conductors and simultaneous removals

The same bound (6) applies to more conductors than the prime powers
needed for (7). It also permits certain contacts to be discarded
before charging a pair. No rank assertion for arbitrary mixed
conductors is needed here.

Choose disjoint families $\mathcal C$ of conductors $e>1$ dividing
$n$. For each family choose $3\le d\le\sqrt m$ dividing all its
members. Exactly one member must have the form $e=dt$ with
$(t,d)=1$ and $t$ squarefree, possibly $t=1$. Set
$$
 U=\prod_{e\in\mathcal C}
    \sigma_e N_{K_e/K_d}(z_e),\qquad
 h_{\mathcal C}=\sum_{e\in\mathcal C}\varphi(e)/\varphi(d).
$$
Each $\sigma_e$ is any single automorphism of $K_d$, fixed for all
primes. Set $b_{\mathcal C}=1$ if $h_{\mathcal C}$ is even and
$b_{\mathcal C}=2$ otherwise. In the latter case require $d>3$.

Delete the entire family at any $p\nmid 2m$ for which all valuations
of $U$ above $p$ are even. Let $k'_p$ count all remaining odd-depth
geometric roots, retaining also the conductors outside the families.
For a square $W$ one has
$$
 \log H_*\ \ge\ \sum_{p\nmid2m}\lfloor k'_p/2\rfloor\log p
 \ \ge\ \frac12\sum_{\mathcal C} B_d/b_{\mathcal C}.                 \tag{8}
$$
For example, in a family consisting of $d$ and one higher power of
the same prime, a pair of split contacts can be discarded at all
primes where the two chosen projections agree.

**Proof.** The nonconstant digit of a norm to $K_d$ is obtained by
trace. If $e/d$ has a factor in common with $d$, the trace of the
primitive root is zero by a complete fibre of prime-power lifts.
If $(e/d,d)=1$ it is $\mu(e/d)$ times a primitive $d$-th root,
by the Chinese remainder theorem and the sum of the primitive roots.
The inverse gives its inverse with the same coefficient. Thus the
one distinguished member contributes $x+x^{-1}$ for a primitive
$d$-th root $x$ modulo 2, up to the common scalar digit of $U$.
When $h_{\mathcal C}$ is even this scalar digit vanishes and $U$
is locally square in the neutral band. Take $B=U$. Its digit
is nonzero, including at $d=3$.

For odd $h_{\mathcal C}$ take $B=U/\sigma_g U$, with $g$ a unit
modulo $d$ outside $\{\pm1\}$. The band scalar cancels. The digit is
nonzero because $x+x^{-1}=y+y^{-1}$ implies $y=x$ or $x^{-1}$
in a residue field, and the reduction of $x$ has order $d$. Here
$d$ can have several prime factors. The analytic proof required only
a totally imaginary cyclotomic base, $|\Delta_{K_d}|\le d^{\varphi(d)}$,
and a dyadic unit giving a nontrivial quadratic extension with the
band splitting. It gives (6) in both cases.

For the norm map the valuation at a downstairs place is the sum
of upstairs valuations weighted by relative residue degrees. Its
odd support weighted by absolute residue degrees is bounded above
by the original odd support with those weights. This remains an
upper bound after adding the counts for all members of a family.
Taking a quotient by a conjugate can at most double that weight.
A deleted family contributes zero to the support of $B$ and has
even total rational valuation since $N_{K_d/\mathbb Q}U$ is the
product of its $R_e(0)$. Thus deletion preserves $k'_p\bmod2$.
Disjointness and the derivative argument of §4 give (8).

**A closed count without choosing rotations.** Let $s_0=\omega(m)$,
$u=[3\mid m]+\#\{q\mid m:q\ {\rm prime},\,q>\sqrt m\}$, and let
$J$ count the prime powers $q^j\mid n$ with $j\ge2$ and $q^j\le\sqrt m$.
For a composite root put
$$
 \Lambda=2^{s_0}-1-u+2^{s_0-1}J,\qquad R=s_0-u+J .
$$
Use singleton families. Take each squarefree divisor of $m$ above
one except 3 and primes above $\sqrt m$. For a composite squarefree
divisor choose its least prime as $d$, so $t>1$ and $h_{\mathcal C}$
is even. Also take every power counted by $J$ multiplied by every
squarefree divisor of $m$ coprime to its base, including 1. For
these choose that prime power as $d$. Their one repeated prime
prevents duplicates. There are $\Lambda$ families, with $R$ cases
$t=1$ and $\Lambda-R$ cases $t>1$. Therefore
$$
  W\ {\rm square}\quad\Longrightarrow\quad
  \log H_*\ \ge\ \sum_{p\nmid2m}\lfloor k_p/2\rfloor\log p
               \ \ge\ m(2\Lambda-R)/32.                             \tag{9}
$$
Here $R$ is precisely the number used in the last step of (7).
For a check of the counting only, $m=3^6\cdot5\cdot7\cdot11\cdot13
=3648645$ gives $J=9$, $\Lambda=174$, $R=13$ and $2\Lambda-R=335$.
This example has a separate detector at 7, so it does not test the
square hypothesis. The checker enumerates every divisor for this
count and every odd composite root from 9 through 10,001. For
roots below the analytic cutoff this tests the counting identity
only, with no analytic or Galois conclusion.

## 6. Rank 74 with three even rational columns

Take $a=159354000$, $n=9^a$. Use this fixed control to test whether
high ideal rank already forces an odd rational valuation on the
**same** primes. The three even columns have support in three
different layers and no other contacts.

| $p$ | leading exponent $e$ | first two digits $j,b$ | order | roots in $\mathbb F_p$ | depth digits | rank | $v_p(W)$ |
| ---: | ---: | ---: | ---: | --- | --- | ---: | ---: |
| 37 | 96966071 | 13,19 | 9 | 33,34 | 27,28 | 4 | 2 |
| 109 | 74634525 | 89,80 | 27 | 22,89 | 94,29 | 17 | 2 |
| 1297 | 48848471 | 504,421 | 81 | 432,642 | 961,757 | 53 | 2 |
| 19 | 118914512 | 2,12 | 9 | 17 | 17 | 6 | 1 |

The last prime is a separate witness. This is outside the residual
set, since 359 is a second-band detector. No statement about all
residual degrees follows from the finite computation.

Here are details for reproducing the entries. All primes displayed
are $1\bmod3$. To recover leading digits of the prescribed power,
square and multiply while enclosing it between integer endpoints
times a common power of $p$, always rounding outwards on rescaling.
Both endpoints give the same truncated digits. The first three bits
are 110. Write $n=j p^e+b p^{e-1}+\cdots$. Modulo $p$ the normalized
polynomial $p^e A/L$ on the roots is the Frobenius transform of
$h_j=\sum_{i=1}^j X^i/i$. If $v$ is the 3-part of $p-1$, all
orders up to $v$ are tested directly. At order $vf$ with $f>1$ a
power of 3, the residue degree is $f$ by lifting the exponent.
The minimal polynomial is $X^f-x$ with $x$ of order $v$ in
$\mathbb F_p$. Check every remainder for $f<j$. For $f\ge j$,
$h_j/X$ has too small a degree. This tests **every** possible
higher order, including nonsplit places.

For each listed root $x$, let $y=x^p\bmod p^2$ be its Teichmüller
lift to this precision. Since $e\ge2$, the constant term drops out.
After the top digit vanishes the next one is
$$
  \frac1p\left(\sum_{i=1}^j y^i/i \bmod p^2\right)
   +\sum_{\substack{1\le i\le jp+b\\p\nmid i}}x^i/i \pmod p .
$$
The second sum has period $pd$ with sum zero over a period by CRT
and $x\ne1$, where $d$ is its order. All displayed digits are
nonzero. Since $L/p^e$ is a unit, all depths are one.

At each of the first three primes the local vector and its translates
are incidence vectors of the pairs $(x^k,y^k)$, $k$ a unit modulo
$d$. Binary elimination gives ranks $4,17,53$. Equivalently, writing
$y=x^u$, the three multipliers $u=4,11,59$ have orders $3,18,54$,
so the ranks are $\varphi(d)(1-1/\operatorname{ord}_d(u))$ by cycle
decomposition. The blocks occupy disjoint coordinates, hence the
rank 74 on these primes alone. Every rational sum is even there.
At 19 the singleton has six translates. One order-nine root suffices for the full product.

### Reproduction and scope

Run from the repository root with CPython 3.12.16, standard library.
The checker also tests both digit ranks by polynomial reduction and
binary elimination at all 187 odd prime powers $5\le d\le1024$,
and the decomposition condition for all 84,450 unit residues outside
$\{\pm1\}$ there. The two rank sums are 41,967 and 23,917. This
checks the indicated finite instances, with no numerical inference
of a zero-free strip or its constants.

~~~sh
python3 Yamamura/Research/check_prime_power_odd_rank.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py --check
python3 scripts/verify.py --report .lake/rank-imports.json
~~~
