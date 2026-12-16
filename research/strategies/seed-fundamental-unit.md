# The fundamental unit of the second-band quadratic field

For each positive odd integer $n$, write $C_n=(2^n+1)/3=d_n y_n^2$ with $d_n$
positive and squarefree and $y_n>0$. For an odd square degree $n=m^2\ge9$, the
second-band character at an odd prime $p\nmid 3C_n$ is $(d_n/p)$. The following
calculation gives information about $d_n$ at **each prescribed degree**.

## The positive Pell generator and injectivity

For any positive integers $d,y$ with $C_n=dy^2$, let
$$
 U=2^{n+1}+1,\qquad V=2^{(n+1)/2}y.
$$
Expansion gives $U^2-6dV^2=1$. The pair $(U,V)$ is the fundamental positive
solution of this Pell equation, even when $6d$ contains a square factor.

To prove minimality, take the fundamental positive solution $\eta=x+z\sqrt{6d}$,
so $U+V\sqrt{6d}=\eta^k$ for an integer $k\ge1$. An even power is a square in
$\mathbb Z[\sqrt{6d}]$ and its rational coordinate is a square modulo 3.
But $U\equiv-1\pmod3$. For the odd case write $x_i=(\eta^i+\eta^{-i})/2$.
There are integers $A_i$ such that
$$
 x_i-1=(x-1)A_i,\qquad A_i\equiv i\pmod 2 .
$$
Indeed $A_0=0$, $A_1=1$, and the recurrence $x_{i+2}=2x x_{i+1}-x_i$ gives
$A_{i+2}=2+2x A_{i+1}-A_i$. Thus $A_k$ is a positive odd divisor of
$U-1=2^{n+1}$, so $A_k=1$ and $U=x$. For positive units the rational coordinate
increases strictly with the unit, proving $k=1$.

If $d_i=d_j$ at two odd exponents, the same Pell equation has rational
coordinates $2^{i+1}+1$ and $2^{j+1}+1$ for its fundamental positive solution.
Consequently $i=j$. Thus the squareclasses of $C_n$ are pairwise distinct over
all odd exponents, and $d_n>1$ for $n>1$ since $d_1=1$.
Ribenboim's even-base theorem already implies this pairwise injectivity, since an equality of two squareclasses would make $(2^i+1)(2^j+1)$ a square.
Maohua Le states Ribenboim's result and determines all solutions across all bases.
Here Lean verifies the implication directly from the positive Pell generator.
The archived argument gives a stronger joint independence statement on the
subset of odd square exponents using private prime divisors.
[Lean proof](../../Yamamura/Research/SeedPellUnit.lean) ·
[P. Ribenboim (1989), cited in Maohua Le (1997), introduction and reference 7](https://matwbn.icm.edu.pl/ksiazki/aa/aa82/aa8212.pdf) ·
[Prior square-exponent independence, #162](https://github.com/porarrirr/yamamura-conjecture/pull/162)

Set $M=2^{(n+1)/2}$. The unnormalized radicand is $6C_n=M^2+2$.
For squarefree $M^2+2$, the displayed unit agrees with the classical Richaud–Degert
formula. The Pell proof above also applies after removing square factors $y^2$
from that radicand.
[Richaud–Degert formula in Yokoi (1968), Lemma 2](https://doi.org/10.1017/S0027763000012939)

## The maximal order and the pointwise bound

For an odd square $n=m^2$, lifting the exponent at 3 gives
$v_3(2^n+1)=1+v_3(n)$. Hence $v_3(C_n)=2v_3(m)$ is even and $3\nmid d_n$.
The radicand $6d_n$ is squarefree and congruent to 2 modulo 4.
Thus $K_n=\mathbb Q(\sqrt{6d_n})$ has ring of integers $\mathbb Z[\sqrt{6d_n}]$
and discriminant $\Delta_n=24d_n$. There is no unit of norm $-1$, as its
rational coordinate would have square $-1$ modulo 3. The ordinary field regulator is
therefore exactly
$$
 R_{K_n}=\log\bigl(U+\sqrt{U^2-1}\bigr)=\operatorname{arcosh}(2^{n+1}+1).
$$

Dirichlet's real quadratic class number formula reads
$2 h_{K_n}R_{K_n}=\sqrt{\Delta_n}L(1,\chi_{\Delta_n})$ for the ordinary class
number. For a nonprincipal character modulo $Q$, the partial sums of $\chi$
are bounded by $Q$ and sum to zero at $Q$. Partial summation bounds
$|\sum_{k>Q}\chi(k)/k|\le Q\int_Q^\infty t^{-2}dt=1$. The initial sum has
absolute value at most $1+\log Q$. Since $h_{K_n}\ge1$ and $R_{K_n}>\log U$
we obtain $2(n+1)\log 2<\sqrt{24d_n}(2+\log(24d_n))$. If $d_n\le n^2$,
substituting the upper bound in the logarithm gives
$$
 \boxed{\displaystyle d_n>
 \frac{((n+1)\log 2)^2}{6\bigl(2+\log 24+2\log n\bigr)^2}} .
$$
The displayed right side is smaller than $n^2$ for every $n\ge1$, so this
bound also holds for $d_n>n^2$. For $n=q^2$ with $q>3$ prime it gives
$d_n\gg q^4/(\log q)^2$. The archived divisibility argument gives
$d_n\ge(2q+1)(2q^2+1)$. For composite $m$ the older product can carry
additional information from its individual prime factors.
[Dirichlet class number formula, Burde, Corollary 5.2.8](https://homepage.univie.ac.at/Dietrich.Burde/papers/burde_71_ant.pdf#page=57) ·
[Prior cyclotomic lower bound, #419](https://github.com/porarrirr/yamamura-conjecture/pull/419)

**Other odd exponents.** One can also pass to the maximal order for every odd
$n\ge5$. Let $\delta$ be the squarefree part of $6d_n$, equal to $6d_n$ or
$2d_n/3$ according as $3\nmid d_n$ or $3\mid d_n$. In either case $\delta\equiv2\pmod4$,
and the displayed unit has integral coordinates in $\mathbb Z[\sqrt\delta]$.
The positive odd-power argument above works in this order as well. If the unit
were a square of a norm-one unit with positive rational coordinate $a>1$,
then $U=2a^2-1$, so $(a-1)(a+1)=2^n$. The two powers of two $a-1,a+1$ differ
by 2, forcing them to be 2 and 4 and giving $n=3$. This proves that the displayed
unit generates the positive norm-one units for $n\ge5$. If any norm-minus-one
unit exists, a positive generator of all units up to sign then squares to this
norm-one generator. Taking its rational coordinate $b$ gives $U=2b^2+1$ and
$b^2=2^n$, impossible at odd $n$. Thus the same regulator formula holds,
with discriminant $4\delta\le24d_n$, giving the same stated bound. At $n=3$
one has $d_3=3$ and $17+12\sqrt2=(1+\sqrt2)^4$ in the maximal order.
The positive solution $(17,4)$ is still fundamental for the Pell radicand 18.

## The remaining band condition

For $n=m^2\ge9$ the primitive character detecting the seed at odd
$p\nmid 3C_n$ is $\chi_{4d_n}$, since $d_n\equiv3\pmod8$.
The regulator identity above involves $\chi_{24d_n}(p)=(6/p)\chi_{4d_n}(p)$.
Consequently the conductor $4d_n$ of the band character satisfies a pointwise **lower** bound.
A prescribed-root band proof still requires a prime with negative sign in
$n/3<p^e\le n/2$ for some $e\ge1$, or another witness for the actual conductor
product. The class-number formula does not estimate that signed prime sum in
this moving interval. The upper-conductor hypothesis of the archived smooth-GRH
criterion also remains unresolved.
[Band criterion, #283](https://github.com/porarrirr/yamamura-conjecture/pull/283) ·
[Residual prime roots, #870](https://github.com/porarrirr/yamamura-conjecture/issues/870)

The continued-fraction check verifies 72 Pell orders at every odd $1\le n\le127$
and independently checks 11 fully factored maximal orders, including the
exceptional $n=3$. At $n=25$ the admissible band powers are $3^2$ and $11$.
Both primes divide $3(2^{25}+1)$, so the unsigned Pell theorem can hold even
when that band supplies no nonsingular prime. This small degree is below the
residual range. Replay with
`python3 Yamamura/Research/check_seed_pell_unit.py`.
