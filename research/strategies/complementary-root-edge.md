# Reflected stationary pairs near the square-root edge

Exploration for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1),
related to the reciprocal edge cut #682 and the nonsplit-support cut #683.
This is a different pair: $x,1-x$ need not be inverses and they can be
split. The fixed target and proof graph do not change.

**Result.** Let $c\ge2$ be even, let $p>c^2$ be prime, and put
$N=(p-c)^2$. For each fixed $c$ only finitely many such primes can have
stationary roots $x,1-x$ in the algebraic closure of $\mathbf F_p$.
For $c=2,4,6$ there are **no** such primes. The exact certificates
cover all residue degrees; they are not a prime search up to some
bound. The strict-Q3 control $115^2$, farther from this edge, really
does have a nonreciprocal reflected pair whose two lift depths are
different and sum to an odd number.

## A rational map forced by two stationary roots

Write $L_j(X)=\sum_{i=1}^j X^i/i$. The reduction of $pF_N$
is $L_b(X)^p$, where $b=\lfloor N/p\rfloor=p-2c$. Here $p\nmid N$,
and stationary means $x^N=1,\ x\ne1,\ L_b(x)=0$.
For a reflected pair, $x$ and $1-x$ are both nonzero.
Set $k=2c-1$, so $b=p-1-k$. In $\mathbf F_p$,
$$
 L_{p-1}(X)=L_{p-1}(1-X),\qquad
 L_{p-1}(X)=L_b(X)-X^p L_k(1/X).
$$
For the first, the derivative is $(X-X^p)/(X(1-X))$, which changes
sign under reflection. The derivative of the difference is zero, its
degree is less than $p$, and the constant is zero since
$L_{p-1}(1)=0$. The second reverses the last $k$ terms. Thus for
$A=L_k(1/x)$ and $B=L_k(1/(1-x))$,
$x^p(A+B)=B$.

Let $L=\operatorname{lcm}(1,\ldots,k)$,
$V(X)=\sum_{i=1}^k (L/i)X^{k-i}$, $U(X)=V(1-X)$,
$P(X)=X^k U(X)$, and $D(X)=P(X)+(1-X)^k V(X)$.
Off the common pole, $R=P/D$ satisfies $R(x)=x^p$, and
$D(x^p)=D(x)^p\ne0$. If $D(x)=0$, both $U(x)=V(x)=0$.
Also $R(1-X)=1-R(X)$ as rational maps.

The degree of $D$ is precisely $k-1$, including in the allowed
characteristics. As formal series at infinity,
$\sum_{i\ge1}(1/X)^i/i$ and $\sum_{i\ge1}(1/(1-X))^i/i$ cancel
because $(1-1/X)(1-1/(1-X))=1$. The first term missing from the
two truncations contributes $-2X^{-(k+1)}/(k+1)$ to the truncated
sum, since $k+1$ is even. Multiplying by $LX^k(1-X)^k$ gives
leading coefficient $2L/(k+1)$ for $D$. The formal-series argument
is over $\mathbb Q$ and the resulting coefficient is a unit modulo $p$.

The square root of the degree now matters:
$$
  x^{(p-c)^2}=1 \quad\Longrightarrow\quad
  R(R(x))x^{c^2}=R(x)^{2c}.
$$
For $J=U,D$, let $J_h(S,T)=T^{k-1}J(S/T)$. After clearing
denominators and dividing by the nonzero factor $x^k$, the equation is
$$
  M_c(X)=X^{(c-1)^2}U_h(P,D)D-U D_h(P,D)=0.
$$
The first term has strictly larger degree than the second, and all
factors of its leading coefficient are units at $p>c^2$. The degree
is therefore $C=(c-1)^2+2k(k-1)$. Both $x$ and $1-x$ annihilate
it. In the pole case $V$ has degree $k-1<C$.

## Effective bound without factoring cyclotomic values

The common residue degree $f$ of $x$ and $1-x$ is at most $C$.
For either multiplicative order $d$, $p^f=1\bmod d$ and
$(p-c)^2=0\bmod d$. Since $p^f-c^f$ is divisible by $p-c$,
this implies $d\mid(c^f-1)^2$. Put $e_f=(c^f-1)^2$, which is odd.
Then $p$ divides the resultant of $X^{e_f}-1$ and $(1-X)^{e_f}-1$.
This integer is nonzero: if both $x$ and $1-x$ are on the complex
unit circle, $x$ is a primitive sixth root of unity, incompatible
with odd $e_f$. The product formula bounds the absolute value by
$(2^{e_f}+1)^{e_f}$. In particular $p>2^{\,2c^{4C}}$ excludes
all reflected stationary pairs at this offset. The small-offset
certificates do not use this very coarse bound.

## Exact exclusions at offsets 2, 4 and 6

Take the primitive part $K$ of $M_c$. For these offsets its content
is supported at primes $\le c^2$. Write
$2K(X)=E(W)+(2X-1)O(W)$, $W=X(1-X)$, by the recurrence
$X^2=X-W$. Except at $x=1/2$, simultaneous vanishing gives
$E(w)=O(w)=0$. Their exact nonzero resultant gives an initial
superset of possible primes. For each subresultant $Q_j$ of positive
degree, the subresultant identity gives an integer polynomial
combination of $E,O$, so $Q_j(w)=0$. On the portion of the
resultant coprime to the leading coefficient of $Q_j$, use the
monic reduction of $Q_j(X(1-X))$ to test $X^{e_f}-1$ and
$(1-X)^{e_f}-1$ for every $f\le 2\deg Q_j$.

These are simultaneous polynomial gcd tests at the prime residue
fields of a possibly unfactored modulus. Unit-leading Euclid
specializes to the same remainder at every prime. For a nonunit
pivot, split prime support by integer gcd, removing all powers of
bad primes from the complementary component. On the bad side the
pivot vanishes modulo its gcd with the modulus, so that branch also
makes progress. No probable-prime assumption or large-integer
factorization is used. The checker independently compares this
method to prime-by-prime gcds on 100 small cases with prime powers.

At the midpoint, $f=1$ forces $p\mid 2^{(c-1)^2}-1$; also require
$p\mid 2^{\deg K}K(1/2)$. For the common pole, use the integer
resultant of $U,V$. Replay the exceptional primes individually:

| $c$ | Non-midpoint gate (degree in $W$, modulus bits) | Primes replayed |
|---:|---|---|
| 2 | (1,17) | 5 |
| 4 | (1,967) | 19, 73, 151 |
| 6 | (1,6472) | 89, 97, 601, 863, 1433, 1801, 5749, 26606059 |

The three nonempty projected gcds are just the midpoint at
$(c,p)=(4,73),(6,601),(6,1801)$, and in each case it fails to
vanish under the actual $L_b$. At $p=26606059$ the projected
gcd suffices; no polynomial of degree near $p$ is constructed.

## Actual strict-Q3 control: $N=115^2$, $p=11$

Here $11^3\le N<11^4$ and $b=9$. The full gcd of
$S_N=(X^N-1)/(X-1)$ with $L_9$ is $(X-3)(X-9)$. Its two roots
have order five, sum to one, and product five modulo eleven;
they are split and **not reciprocal**. The values of $11^3 F_N$
at the Teichmüller lifts are 1023 and 242 modulo $11^3$ by
Horner and independently by order-five grouping. Their depths
are 1 and 2, with first units 5 and 2. All other factors are
units with product 2 modulo 11: use the resultant of
$S_N/((X-3)(X-9))$ with $L_9$, unchanged by Frobenius.
For odd-square $N$, the discriminant is $N\operatorname{Res}(S_N,F_N)$,
with $N$ an 11-adic unit square. Thus the discriminant valuation is
$1+2-3(N-1)=-39669$ and its normalized unit is $2\cdot5\cdot2=9
\bmod 11$. The witness is the odd valuation, not a nonsquare unit.
Equality of the leading harmonic values does not force equal depth.

## Replay and first unresolved obligation

    # Python 3.12.16, python-flint 0.9.0, SymPy 1.14.0
    python3 Yamamura/Research/check_complementary_root_edge.py
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

Lean checks the square-power identity, its square-zero residue
return, the reflection split, the offset-two clearing step and
polynomial, and the modular/strict-Q3 control arithmetic. The
resultant gates and actual lifts are exact independent computations,
not Lean claims. The replay took 5.14 seconds and 105744 KiB peak RSS.

This is a support obstruction, not an all-degree discriminant result.
It neither forces the existence of an odd-valuation prime nor
controls other pairs and angular units. The next obligation is an
$N$-dependent prime selection or global squareclass argument making an
actual full resultant nonsquare; checking more offsets alone will not
settle it.
