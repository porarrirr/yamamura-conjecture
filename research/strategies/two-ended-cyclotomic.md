# Square quotients of the sixth cyclotomic polynomial at odd powers of two

Mathematical research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
Write
$$
 C_t=\Phi_6(2^t)=2^{2t}-2^t+1,\qquad A_d=\Phi_d(-2)\quad(d>1\text{ odd}).
$$
The main formal result allows **unrelated** integer arguments $2\le x<y$
with $x,y\equiv-1\pmod3$ and $2^h\mid x,y$, $h\ge3$. It gives
$$
 \Phi_6(y)/\Phi_6(x)\in\mathbb Z^2\quad\Longrightarrow\quad
 x^{2^{h-2}}<2y.
$$
We apply it to prove the primitive odd valuation for every $3q^j$,
$q\ge5$ prime and $j\ge1$, in Lean without a repunit hypothesis.

**Relation to existing results.**
[Granville, Theorem 1](https://arxiv.org/pdf/1212.6306#page=2)
already gives a primitive odd valuation for $2^{2s}-1$ at every
odd $s>3$, and hence for $A_s$. In particular the following
base-two consequences are known mathematically. Concurrent
[#973](https://github.com/porarrirr/yamamura-conjecture/pull/973)
uses a general repunit input in Lean and
[#976](https://github.com/porarrirr/yamamura-conjecture/pull/976)
addresses the transfer. Our proof below is independent of that input.
The two unrelated arguments in the displayed result need not be
powers of a common integer.

For **any distinct positive odd** $h,k$, the numbers $C_h,C_k$
have different rational squareclasses. In particular all $A_{3^i q^j}$
for $i,j\ge1$ and primes $q\ge5$ are nonsquares. For $1\le i\le4$ they
always have a primitive odd valuation. The last assertion gives
a block of actual conductors at a prescribed degree in §4.

[TripleGap.lean](../../Yamamura/Research/TripleGap.lean) addresses the
elementary range in §1 and
[TriplePrimitive.lean](../../Yamamura/Research/TriplePrimitive.lean)
the primitive assertion for $i=1$. The all-exponent extension, the
rational squareclass statement and the transfer to actual resultants
are paper arguments. In particular the finite part of §2 uses Python.

## 1. Exponential gap for an integral square quotient

Let $3\le h<k$ be odd and assume $C_k=C_h v^2$ with $v$ a positive
integer. We show
$$
 k\ge h2^{h-2}.                                                     \tag{1}
$$
Put $a=(2^{h+1}-1)/3$, $b=(2^{k+1}-1)/3$, $d=3a^2+1=4C_h/3$.
Then $a,b$ are odd positive integers and $3b^2+1=dv^2$.

In the equation $x^2-3dy^2=1$ with $x,y$ positive integers,
$x\ge3ay+1$ implies $y\ge2a$. Equality is attained at
$(e,f)=(6a^2+1,2a)$. We claim that among solutions with $2^t\mid y$,
$t\ge1$, the smallest $y$ has valuation exactly $t$ and satisfies
$$
 y\ge (2a)^{2^{t-1}} .
$$
This holds for $t=1$. Given the least pair $(e,f)$ at step $t$,
the doubled pair $(e^2+3df^2,2ef)$ has second coordinate of valuation
$t+1$. Any candidate $(x,y)$ at the next step has $y>f$.
Dividing its unit by $e+f\sqrt{3d}$ gives
$$
 x'=xe-3dyf>0,\qquad y'=ey-xf>0,\qquad 2^t\mid y'.
$$
Indeed $(ey-xf)(ey+xf)=y^2-f^2$ and $xx'=e+3dyy'$.
By minimality $y'\ge f$ and $x'\ge e$. Thus $y=ey'+fx'\ge2ef\ge f^2$,
proving the claim without any classification of Pell equations.

Now $v^2\equiv1\pmod{2^h}$ by the quotient, so we can choose
$w=\pm v\equiv1\pmod{2^{h-1}}$. Also $b\equiv a\pmod{2^{h-1}}$.
The solution
$$
 x=|dw-3ab|,\qquad y=b-aw
$$
has $0<y<2b$ since $a^2v^2<b^2$. Applying the claim with $t=h-1$
gives $2^{h2^{h-2}}\le(2a)^{2^{h-2}}\le y<2b<2^{k+1}$, proving (1).

For the general statement of `dyadic_gap`, replace $2^h,2^k$
in $a,b$ by $x,y$ respectively, keeping $2^h$ as the common
divisibility threshold. Both quadratic values are 1 modulo $2^h$,
and the two coordinates are still odd and congruent modulo $2^{h-1}$.
The same proof gives $x^{2^{h-2}}\le(2a)^{2^{h-2}}<2b<2y$.

## 2. Removing the upper cutoff

This part uses a logarithmic estimate and an exact, bounded computation.
Keep the positive $v$ and let
$$
 \alpha=a\sqrt3+\sqrt d,\qquad \beta=b\sqrt3+v\sqrt d.
$$
Then $\beta/\alpha=(dv-3ab)+(b-av)\sqrt{3d}$ is a unit of norm one
greater than 1. Here $3d$ is not square since $d\equiv1\pmod3$.
The least unit above 1 of norm one in $\mathbb Z[\sqrt{3d}]$
is $\alpha^2$ by the first inequality of §1. Dividing by its
powers until the quotient lies in $[1,\alpha^2)$ proves
$\beta=\alpha^{2j+1}$ for some $j\ge1$.

As $2<\alpha<2^{h+2}$ and $\beta<2^{k+2}$, we have $2j+1<k+2$.
The identity $\sqrt3(\beta-\beta^{-1})=2(2^{k+1}-1)$ gives
$$
 0<\left|\alpha^{2j+1}\sqrt3\,2^{-k-2}-1\right|<2^{-k-1}.
$$
Apply [Matveev's estimate as stated in Bugeaud–Mignotte–Siksek,
Theorem 9.4](https://arxiv.org/pdf/math/0403046#page=16) in the real
field $\mathbb Q(\sqrt3,\sqrt d)$ of degree at most four.
The three height parameters can be taken as $4(h+2),3,3$:
$\alpha$ is integral and its conjugates have modulus at most
$\alpha$, and the other two heights are $(\log3)/2,\log2$.
With $B=k+2$ we obtain
$$
 k<10^{15}(h+2)(1+\log(k+2)),\qquad k<10^{20}h^2.                   \tag{2}
$$
Indeed $1.4\cdot30^6\cdot3^{4.5}\cdot16(1+\log4)\cdot36/\log2<10^{15}$.
For the second bound $x/(1+\log(x+2))$ is increasing and
$1+\log(10^{20}h^2+2)<50+2h$. Equations (1) and (2) exclude $h\ge100$.

For $3\le h<100$ odd and $k<160$ check the quotient directly.
For larger $k$ define $b_j,v_j$ by
$\alpha^{2j+1}=b_j\sqrt3+v_j\sqrt d$ using the formal multiplication
rules, starting at $(a,1)$. In particular $b_j=(\alpha^{2j+1}-
\alpha^{-2j-1})/(2\sqrt3)$, so a solution requires $3b_j+1\equiv0\pmod{2^{160}}$.
At precision $t$, the step $(\alpha^2)^{2^t}=e+f\sqrt{3d}$
has $e\equiv1,f\equiv0\pmod{2^t}$ by repeated squaring from $t=0$
(the assertion at $t=1$ follows from $e$ odd and $f$ even).
Thus $2^t$ is a period modulo $2^t$. For each surviving $j$ in
$[0,2^t)$ test $j$ and $j+2^t$ modulo $2^{t+1}$, the latter by
$(b,v)\mapsto(eb+dfv,ev+3fb)$. All operations may be reduced
modulo $2^{160}$. The [finite check](../../Yamamura/Research/check_triple_gap.py)
finds every final representative strictly larger than $10^{20}h^2$,
contradicting (2). The remaining case $h=1$ is immediate from
$C_1=3$ and $C_k\equiv1\pmod8$ for $k\ge3$.

## 3. Rational squareclasses and primitive valuations

Let $g=\gcd(h,k)$ for positive odd $h<k$. We have
$$
 \gcd(C_h,C_k)=
 \begin{cases}
 C_g & v_3(h)=v_3(k),\\
 3 & v_3(h)\ne v_3(k).
 \end{cases}
$$
Indeed $v_3(C_t)=1$ by $C_t=(2^{3t}+1)/(2^t+1)$ and LTE.
For any prime power $p^s$ with $p\ge5$ dividing both, the element
$2^h$ has order 6 modulo $p^s$ and so does $2^k$.
The order of $2$ has 3-part $3^{1+v_3(h)}=3^{1+v_3(k)}$ and
divides $6g$. Thus $2^g$ has order 6, also modulo $p$ by the
same argument, and $p^s\mid C_g$. Conversely in the equal case
$h/g,k/g$ are prime to 6, giving $C_g\mid C_h,C_k$ by the
polynomial divisibility at primitive sixth roots.
A rational square quotient would make both coprime quotients by
the gcd integral squares. The larger one contradicts §§1–2,
using $C_1=3$ in the unequal case.

Now let $i,j\ge1$, $q\ge5$ prime, $h=3^{i-1}q^{j-1}$, $k=hq$.
Cyclotomic substitution gives
$$
 A_{3^i q^j}=\Phi_{6k}(2)=C_k/C_h .
$$
This is an integer nonsquare. For $i=1$, $j\ge2$ the elementary
argument already suffices since $h\ge q\ge5$ and $q<2^{h-2}$.
The case $i=j=1$ follows modulo 4.

A prime $p$ dividing this atom has $\operatorname{ord}_p(2)=6k$
unless it divides $6k$, in which case the order is the prime-to-$p$
part of $6k$ by cyclotomic reduction. The atom is odd and $p=3$
is impossible since $2q^j>2$. Thus only $q$ can be imprimitive,
and only if $\operatorname{ord}_q(2)=2\cdot3^i$. For $i=1$ this
requires $q\mid9$. If $i\ge2$, the atom is $1\bmod8$, so having
even valuations at all primitive primes would force $A_{3^i q^j}=qz^2$
and $q\equiv1\pmod8$. For $i=2$ order 18 requires $q\mid513=27\cdot19$,
and $19\equiv3\pmod8$. This proves the primitive assertion for
$i=1,2$, and for all but at most one row $i$ for any fixed $q$.
An odd primitive valuation in the atom stays odd in $2^{3^i q^j}+1$
since no proper divisor index has this order.

Two refinements allow a uniform count of independent columns.

* Rows $i=3,4$ also have a primitive odd valuation for all $j$.
  The imprimitive $q$ would divide $C_{3^{i-1}}$. We have
  $C_9=3\cdot87211$ and $C_{27}=3\cdot163\cdot135433\cdot272010961$
  (prime factors checked by trial division in the finite check).
  Only the last two candidates are $1\bmod8$. They are $1\bmod24$,
  so $C_k/C_h\equiv1$ modulo $p=5,7$ whenever the denominator
  is a unit. It is a unit since the order of 2 modulo $p$ divides 24
  and cannot have 3-part $3^4$. Yet $135433$ is nonsquare modulo 5
  and $272010961$ is nonsquare modulo 7, excluding $qz^2$.
* Even in the one possible exceptional row, failures of primitive
  odd valuation cannot be adjacent. Two such atoms would both be
  $q$ times a square. Their product would be a square, contradicting
  §§1–2 for $C_{hq^2}/C_h$.

## 4. Actual conductor products at a prescribed degree

Let $D=3^I q^J$ with $I,J\ge1$ and consider the indices $s>1$ dividing
$D$. Among the $(I+1)(J+1)-1$ auxiliary values $A_s$ we can retain an
independent set after deleting at most $\lceil J/2\rceil$ entries.
**No deletion** is needed when $I\le4$, $q\not\equiv1\pmod8$,
or the order exception of §3 is absent.

Indeed retain the mixed entries with primitive odd valuation.
For $s=q^j$ use the elementary even-base descent of
[#969, §1](https://github.com/porarrirr/yamamura-conjecture/blob/318a1cb4f5e478a20271f4fb7d78bc48254c4bcc/research/strategies/even-base-descent.md)
at $x=2^{q^{j-1}}$ to get an odd valuation in $(x^q+1)/(x+1)$.
Order reduction excludes $q$ since it would require $q\mid3$.
For $s=3^i$, $i\ge2$, $A_s=C_{3^{i-1}}$ has valuation 1 at 3 and
is 1 modulo 8, so the quotient by 3 is nonsquare. All other primes
are primitive. Finally $A_3=3$. In any putative nonempty square
product take its largest index. Its primitive prime cannot divide an
earlier factor, or the product is just 3. This proves independence.
The argument adds mixed powers to the squarefree indices of
[#968](https://github.com/porarrirr/yamamura-conjecture/pull/968)
and uses no square-root expansion in the size ranges of
[#290](https://github.com/porarrirr/yamamura-conjecture/pull/290).

For $D\mid n$, put $L_n=\operatorname{lcm}(1,\ldots,n)$ and
$R_s(n)=\operatorname{Res}(\Phi_s,L_n F_n)$.
For **fixed** $D$ and all sufficiently large $n$, the corresponding
retained $R_s(n)$ are independent, even with any fixed finite set of
valuation primes removed. For $n/3<p<n/2$ prime and $n>9$,
$L_nF_n$ reduces to a nonzero scalar times $(X(X+2))^p$.
The monic cyclotomic polynomial has even degree and constant term 1,
so the character of $R_s(n)$ is that of $A_s$ modulo $p$.
Each nonempty retained product has auxiliary product $B>1$ nonsquare.
The prime number theorem for arithmetic progressions supplies a
negative test for this fixed quadratic character on the interval
for all sufficiently large $n$. To discard any fixed finite set of
primes, first test the actual products separately in the first band $n/2<p<n$:
there the reduction is a scalar times $X^p$, so the character is +1.
Each nontrivial squarefree product of the discarded primes has a
negative test in that band. This rules out those classes, and the
second band rules out the trivial one. There are finitely many tests.

For a growing $D$, assume explicitly that every positive nonsquare $B$
with $\log B\le c n^\delta$ has a negative quadratic character
at some prime in $(n/3,n/2)$ for all sufficiently large $n$, with
fixed positive $c,\delta$. This is the prime estimate discussed in
[#968, §2](https://github.com/porarrirr/yamamura-conjecture/blob/0e843d166117c7636e464504de569a66a5f903f1/research/strategies/squarefree-cyclotomic-reciprocity.md).
Then the same independence without deleting primes holds for
$(D-1)\log3\le c n^\delta$, since $A_s\le 3^{\varphi(s)}$ and
$\sum_{s\mid D}\varphi(s)=D$. No such estimate is used for the
finite example below or in Lean.

## 5. Reproduction and limit

Run with Lean 4.36.0, CPython 3.12.16 and SymPy 1.14.0.

~~~sh
lake build Yamamura.Research.TriplePrimitive
python3 Yamamura/Research/check_triple_gap.py
python3 Yamamura/Research/check_triple_block.py
python3 scripts/verify.py --report .lake/triple.json
~~~

The [gap check](../../Yamamura/Research/check_triple_gap.py) covers
2,646 small pairs, then 123,186 lift tests for 49 values of $h$,
leaving 392 classes at precision 160. The smallest representative
is $5818382737422735022687711598634790403973840896$.

The [block check](../../Yamamura/Research/check_triple_block.py) takes
$m=3^{11}5^6=2767921875$, $n=m^2=7661391506103515625$, strictly
in the third dyadic quarter. It uses every $s>1$ dividing $n$.
At each of the first 298 primes above $n/3$ (last $2553797168701185269$)
the script computes $2^s+1$ modulo the prime, recovering the
characters of the atoms by multiplicative Möbius inversion. There
are no zero rows discarded. The sign matrix has binary rank 298,
so every nonempty product of the **actual** conductors is nonsquare.
The product of all columns has 160 negative tests, the first at
$2553797168701171907$. The primes testing the symbols are not the
prime divisors furnishing odd valuations. All inputs to SymPy's
prime search are below $2^{64}$.

This example is outside the residual set. The first remaining
obligation is to prevent cancellation by the complementary actual
conductors at a prescribed residual root. Even the full rank of the
auxiliary atoms does not provide a negative test in a prescribed
interval when $D=n$ grows without the height budget.
