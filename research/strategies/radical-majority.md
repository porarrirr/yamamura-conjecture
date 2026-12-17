# A lower bound on the cost of cancelling all rational odd valuations

Mathematical research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The hypotheses of the Lean declarations are given in §6. The general bound
below is a paper result. It needs no GRH.

## 1. The bound

Let $m\ge3$ be odd and $n=m^2$. For $M$ the largest power of two
at most $n$, assume $3M/2\le n<7M/4$. Write
$L=\operatorname{lcm}(1,\ldots,n)$ and $A=LF_n$. Group **all** the
nontrivial cyclotomic conductors by their sets of prime factors. For
$1<r\mid\operatorname{rad}(m)$ put
$$
 \mathcal D_r=\{d\mid n:\operatorname{rad}(d)=r\},\qquad
 R_r(Z)=\prod_{d\in\mathcal D_r}\operatorname{Res}(\Phi_d,A+Z),
 \quad R_r=R_r(0),\quad U_r=W/R_r,
$$
where $F(Z)=\prod_r R_r(Z)$, $W=F(0)$ and $J=F'(0)$.
All $R_r$ are positive by conjugation and reduction of $A$ to a unit
monomial modulo 2. The actual discriminant is $nW/L^{n-1}$.

Mark a block $r$ if any one of the following holds.

1. Some $q\mid r$ is $3\bmod4$.
2. Some $q\mid r$ is $17\bmod24$.
3. Among the prime factors of $r$ congruent to $1\bmod4$, join two by
   an edge when they are quadratic nonresidues of one another. A component
   contains primes of both types $5$ and $13\bmod24$.

Let $b$ be the number of marked blocks. Let $\omega_o(W)$ count rational
primes with **odd** valuation in $W$, and $\Omega$ count prime factors
with multiplicity. Then
$$
 \boxed{\quad \omega_o(W)+2\Omega(\gcd(W,J))\ \ge\ b.\quad} \tag{1}
$$
In particular, if $s$ is the number of distinct prime divisors of $m$
and $a$ of them satisfy the first or second condition, then
$b\ge 2^s-2^{s-a}$. The third condition can contribute even when $a=0$.
A square $W$ would force $\Omega(\gcd(W,J))\ge\lceil b/2\rceil$.
A stronger test below distinguishes the signs on the actual common parts.
Neither bound proves that the required cancellations are impossible for
every residual root.

This extends the individual prime-power content conditions of
[#789](https://github.com/porarrirr/yamamura-conjecture/pull/789),
[#790](https://github.com/porarrirr/yamamura-conjecture/pull/790) and
[#807](https://github.com/porarrirr/yamamura-conjecture/pull/807).
Grouping by radical preserves a dyadic sign that may disappear on multiplying
all $q$-containing conductors, as in the mixed cases of
[#659](https://github.com/porarrirr/yamamura-conjecture/pull/659).
The derivative in (1) uses the same scalar collision test as
[#785](https://github.com/porarrirr/yamamura-conjecture/pull/785) and
[#787](https://github.com/porarrirr/yamamura-conjecture/pull/787).
No input from another open PR is needed.

## 2. Two congruences common to an entire block

Use the quadratic field $K=\mathbb Q(\delta)$, $\delta^2=D$,
where $D=-q$ in case 1, $D=q$ in case 2 and $D$ is specified below
in case 3. In every case $D$ is squarefree, $D\equiv1\bmod4$ and
$|D|\mid r$. Set
$$
 C(Z)=\prod_{d\in\mathcal D_r}N_{\mathbb Q(\zeta_d)/K}
        \big(\zeta_d^{-M}(A(\zeta_d)+Z)\big),\qquad C=C(0).
$$
The norm here is the product over the kernel of the quadratic
character $(\,\cdot\,/|D|)$ on the units modulo $d$. This description
follows from the quadratic Gauss sum for the primitive character of
conductor $|D|$. Indeed, substitution by a unit multiplies the sum by
the character, conjugation by its sign at $-1$, and Fourier orthogonality
gives absolute square $|D|$ since the transforms at nonunits vanish.
We have $C(Z)\in\mathcal O_K[Z]$ and $R_r(Z)=C(Z)\bar C(Z)$.
The monomial has full norm one.

For each prime $l\mid D$ write $l^a\Vert m$. Fix the prime-to-$l$
part $h$ of $d$. At the unique prime over $l$, the primitive
$l^i$-roots all reduce to 1. In the half norm for $d=h l^i$, every
primitive $h$-root occurs $\varphi(l^i)/2$ times after reduction,
since the sign condition fixes one half of the units modulo $l^i$
for each fixed unit modulo $h$. This includes $h=1$. Across all
$1\le i\le 2a$ the exponent is $(l^{2a}-1)/2$, an even number.
The product over the primitive $h$-roots is rational integral.
Consequently $C$ has **square residue** at $l$. If that residue
vanishes then for the responsible $h$ every one of its $2a$ factors
vanishes there. Hence $C\in l^a\mathcal O_K$ by ramification.
In particular the singular case already gives rational content.

For the dyadic calculation put $\lambda=L/M$, and write $z=w^{M/4}$
at a primitive $d$-root $w$. The actual top denominator digits give
$$
 \lambda^{-1}w^{-M} A(w)\equiv
 1+2z^{-2}+6z^2+4(z^{-3}+z^{-1}+z)\pmod8 .
$$
Here $M\ge16$ in the stated range. The full scalar exponent in the half
product is $\frac12\prod_{l\mid r}(l^{2v_l(m)}-1)$, even, so it contributes
1 modulo 8. Congruences computed in the cyclotomic integers descend to
$\mathcal O_K$ by integrality of the quotient by the modulus.

## 3. Imaginary case and a sign on the actual overlap

Let $q\mid r$ be $3\bmod4$ and $D=-q$. Inversion exchanges the two
halves. Modulo 4 the coefficient of 2 in the half product at $d$ is
the sum of all primitive $d$-roots, $\mu(d)$. In the entire block only
$d=r$ contributes and $\mu(r)=\pm1$. Hence $C\equiv-1\bmod4\mathcal O_K$.

Write $C=X+Y\delta$ with $X$ odd, $Y$ even and $X+Y\equiv3\bmod4$,
using $\mathcal O_K=\mathbb Z[(1+\delta)/2]$. Put
$$
 c=\gcd(X,Y)>0,\quad x=|X|/c,\quad y=|Y|/c,\quad
 T=R_r/c^2=x^2+qy^2,\quad G=\gcd(T,U_r).
$$
The odd $c$ is the integral content. If $q\mid R_r$, §2 gives
$q\mid c$. Otherwise $(X/q)=1$ and we have the fixed trace sign
$$
 \boxed{\left(\frac q c\right)
        \left(\frac {2x}T\right)=-1.} \tag{2}
$$
Indeed $T\equiv1\bmod4$ and reciprocity gives
$(x/T)=(T/x)=(q/x)$ by primitivity.
As $q\equiv3\bmod4$, $(q/|X|)=(-1)^{(X-1)/2}(X/q)$,
including negative $X$. If $X\equiv3\bmod4$ then $4\mid Y$
and $T\equiv1\bmod8$. If $X\equiv1\bmod4$ then $Y\equiv2\bmod4$
and $T\equiv5\bmod8$. Multiplication by $(2/T)$ proves (2).

In particular the following test uses only the content and the common
depth with the remaining product after the coordinates have been obtained.
$$
 \left(\frac q c\right)\left(\frac{2x}G\right)=+1
 \ \Longrightarrow\
 \exists p:\ v_p(W)\text{ odd},\qquad 2v_p(R_r)>v_p(W). \tag{3}
$$
The two symbols on the left are nonzero since $(2x,T)=1$.
Equation (2) makes $(2x\,/\,(T/G))=-1$. An odd valuation of $T/G$
means $v_p(T)>v_p(U_r)$ with odd difference. Adding back $c^2$
only strengthens the strict inequality. A single $p$ cannot satisfy
this inequality for two different blocks. If $W$ is square, every
regular choice of $q$ in **every** block must give $-1$ on the left
of (3). In particular, when $(q/c)=+1$ there must then be a prime
with odd valuation on both $T$ and $U_r$ and negative trace character.
This follows because the two valuations must have the same parity.

## 4. Real case and paths of nonresidues

Use $D=q$ in case 2. For case 3 we may assume case 2 is absent.
Choose a shortest path between the two indicated types of primes
and take $D$ to be the product of its vertices. Interior primes are
$1\bmod24$ since any further endpoint type would shorten the path.
There are no chords, so the induced graph is a path. In both cases
$D\equiv17\bmod24$ and the induced graph on its primes is a tree,
possibly a single vertex.

Inversion now preserves the half. The product of the two §2 expansions
at $z,z^{-1}$ is
$1+4(z^3+z^{-3}+z^4+z^{-4})\bmod8$. Thus it suffices to sum
$z^3+z^4$ over the half. Separate the roots into their components at
primes dividing $D$ and all other primes, using products of primitive
prime-power roots. The half condition is on the former only. If some
$l\mid D$ occurs with exponent at least two, the sum over lifts of
a unit modulo $l$ vanishes for both powers since $l\nmid12$.
For each $l\mid r$ outside $D$ and $j=3,4$, the sum over **all**
nontrivial $l^{2v_l(m)}$-roots raised to $j$ is $-1$, since
$l^{2v_l(m)}\nmid j$. These components therefore give the same sign
for both powers. On the remaining primitive $D$-roots the two powers
land on opposite halves because $(3/D)=-1$ and $(4/D)=1$.
The resulting sum is $\pm\mu(D)$, odd. In particular
$$
                    C\equiv5\bmod8\mathcal O_K. \tag{4}
$$
For clarity on orientations, fix one primitive root for every prime
power, taking $\zeta_d$ to be the product of these roots for the exact
prime powers in $d$. Use this choice in $C(Z)$ throughout §4. In this
convention the half condition on the $D$-part is independent of the
outside prime powers. Simultaneously conjugating the entire product is
also valid. An independent switch at a single $d$ need not preserve (4)
when $3\mid r$. For instance switching just $d=51$ when $r=51,D=17$
changes the sum modulo 2 by $c_{51}(3)+c_{51}(4)=-1$, where $c_d$
is the Ramanujan sum. The needed orientation is a free choice because
$R_r(Z)$ is unchanged by it.

We claim $R_r$ cannot be a square if $C$ has content one.
Suppose $R_r=s^2$ with $s>0$. The two real values of $C$ are positive
by pairing complex conjugates. The identity
$(C+s)^2=C(\operatorname{Tr} C+2s)$ gives $C=g\beta^2$ with $g$
positive squarefree rational integral and $\beta\in K^\times$.
Any unramified prime dividing $g$ would have positive valuation on $C$
at every prime above it, by integrality and parity. That would contradict
primitivity. Thus $g\mid D$.

For $l\mid D$ outside $g$, the nonzero square residue in §2 gives
$(g/l)=1$. For $l\mid g$ use the equivalent representative $D/g$,
since $g/(D/g)=(g/\delta)^2$. This gives $((D/g)/l)=1$.
Hence at each vertex the number of edges crossing the cut between
$g$ and $D/g$ is even. A nonempty subforest has a leaf, so the cut
is empty. Connectivity forces $g=1$ or $D$ and $C$ is a square in
$K$. Since $D\equiv1\bmod8$, the two dyadic completions are
$\mathbb Q_2$, where a unit square reduces to 1 modulo 8. This
contradicts (4). In particular when the content is one and
$\gcd(R_r,U_r)$ is a square, the quotient
$R_r/\gcd(R_r,U_r)$ is nonsquare and the same strict inequality as
in (3) holds at some prime with odd valuation in $W$.

## 5. The derivative bound

For each marked block, if there is no prime of odd total valuation
where the block supplies more than half the depth, then either

* a prime divides the content of the chosen $C$, or
* a prime divides both $R_r$ and $U_r$.

Indeed otherwise (3) applies in the imaginary case, or the last
consequence of §4 applies in the real case. In the first alternative
$p\mid R_r'(0)$ as well as $p\mid R_r$, by differentiation of
$C(Z)\bar C(Z)$ and divisibility of both constant factors by the
rational integer $p$. In either alternative $p\mid\gcd(W,J)$.

Charge each such block to one of these primes. If $k\ge2$ blocks
charge the same prime, the product rule for $F$ leaves at least
$k-1$ vanishing factors in every summand of $J$. Thus
$v_p(\gcd(W,J))\ge k-1\ge k/2$. For one charge the preceding
paragraph suffices. All other marked blocks have distinct strict
majority witnesses. This proves (1), including the case $J=0$.

### The size of a prime that pays for a cancellation

Write $H=\gcd(W,J)$ and let $\mathcal B$ be the marked blocks. One
can distinguish witnesses **outside** $H$ from all costs within $H$.
For every $r\in\mathcal B$ choose one prime $p_r\mid R_r$ such that
$p_r\mid H$ or $v_{p_r}(W)$ is odd. This is possible by §§3–5.
Put $\mathcal C=\{r\in\mathcal B:p_r\mid H\}$. Then
$
 \boxed{\quad\prod_{r\in\mathcal C}(2r+1)\ \le\
         H\operatorname{rad}(H).\quad} \tag{5}
$
Every $r\in\mathcal B\setminus\mathcal C$ gives a distinct rational
odd valuation at $p_r\ge2r+1$ outside $H$. In particular, if $W$ is
square then
$
 H^2\ \ge\ H\operatorname{rad}(H)\ \ge\ \prod_{r\in\mathcal B}(2r+1).
$
These are additional constraints to (1). If the $2r+1$ are sorted,
at most the length of the longest initial segment with product at
most $H\operatorname{rad}(H)$ can be lost. This also works with the
weaker upper estimate $H^2$ in that comparison.

Here is the local argument, including primes of ramification.
Write $p=p_r$, necessarily odd. For $p\nmid r$ set
$w_r=\operatorname{ord}_r(p)$. For $p\mid r$ set
$w_r=2v_p(m)\operatorname{ord}_{r/p}(p)$, with order 1 at modulus 1.
Then
$
 p^{w_r}\ge2r+1,\qquad
 p^{w_r}\mid R_r,\qquad p^{w_r-1}\mid R_r'(0).
$
For the size bound use $p^f\ge 2h+1$ for $h$ odd prime to $p$
and $f=\operatorname{ord}_h(p)$, by parity, including $h=1$.
In the ramified case apply this with $h=r/p$ and use the additional
factor at least $p$ from the remaining powers.

For divisibility, choose $d\in\mathcal D_r$ that contributes $p$,
and write $d=p^i h$ with $p\nmid h$. In the integers of an unramified
extension of $\mathbb Q_p$ containing the $h$-th roots, group the
factors over primitive $h$-roots $\xi$ as
$
 \operatorname{Res}_X(\Phi_{p^i}(X),A(\xi X)+Z).
$
This includes $i=0$. Its reduction has constant term
$A(\bar\xi)^{\varphi(p^i)}$ by reduction of the cyclotomic polynomial.
At least one such root vanishes and so does its entire Frobenius orbit
of length $\operatorname{ord}_h(p)$. This length is at least the order
at the prime-to-$p$ part of $r$. If $p\mid r$, all $2v_p(m)$ positive
choices of $i$ occur for that **same** $h$ and orbit. Thus there are at
least $w_r$ separate integral factors with constant term divisible by
$p$ in the unramified ring. The product rule loses at most one.
These divisibilities descend to rational integers.

For any prime used by the assignment, the product over blocks gives
$
 v_p(H)\ \ge\ \sum_{r:p_r=p} w_r-1.
$
Hence outside $H$ the weight must be one and there is just one block
using $p$. Inside $H$ multiply the inequalities $2r+1\le p_r^{w_r}$
and use one extra copy of each prime in $\operatorname{rad}(H)$.
This proves (5). It does not require factoring the derivative to use
the $H^2$ version.

## 6. Scope and replay

[RadicalMajority.lean](../../Yamamura/Research/RadicalMajority.lean)
proves (2) from the two residue inputs and primitive coordinates,
(3) from those inputs and the indicated sign, and the distinct-prime
count from the divisibility $R_iR_j\mid W$ for different indices.
The weighted theorem proves the product estimate from the local sum bounds,
primality, the size inequalities and the support divisibility. The harmonic
congruences, real-field argument, derivative and local inputs are paper results.

[The exact checker](../../Yamamura/Research/check_radical_majority.py)
computes the constant and linear terms together in each cyclotomic
quotient at $m=7,21$. The respective full products have 3425 and
279393 bits, both derivative gcds are 1 and all four tests of (3)
pass. The two choices at $r=21$ count only once, giving lower bounds
1 and 3 on distinct odd valuations. The same script checks (4) by
the paired residue sum for every applicable single prime at odd
$m\le200$ in the quarter ($41,113,119$), and for $D=65$ at $m=325$. At $m=459$ it checks both the compatible product
for $D=17,r=51$ and the effect of switching only $d=51$.
It exhausts the multiplier cuts for the paths $5,13$ at $325$ and
$5,193,61$ at $58865$. It does not compute the derivative gcds of
these larger inputs. For a ramified check at $m=117$, the $r=3$
block contains $d=3,9,27,81$. The script verifies that all four have
zero constant term modulo 3 and that both $R_3$ and $R_3'(0)$ vanish
modulo $3^{12}$ by direct multiplication. This is a lower bound on
their valuations, not an assertion of equality.

~~~sh
python3 Yamamura/Research/check_radical_majority.py
lake build Yamamura.Research.RadicalMajority
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/radical.json
~~~

Use Python 3.12.16 with python-flint 0.9.0 and Lean 4.36.0.
The first missing pointwise step is to rule out all the required
content and common-depth signs simultaneously, or to bound the
derivative gcd sufficiently. When $b=0$ this bound gives no restriction.
