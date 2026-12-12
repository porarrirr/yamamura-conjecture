# No saturated lower Frobenius support above a prime-square degree

[Scope #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7652696293).
This complements [#794](https://github.com/porarrirr/yamamura-conjecture/pull/794)
above the degree, and uses a different coefficient obstruction
from the short unprojected bands of [#160](https://github.com/porarrirr/yamamura-conjecture/pull/160).
It does not assert that individual above-degree split contacts never occur.

## Statement and signed consequence

Let $q$ be an odd prime, $n=q^2$, $p>n$ prime. The actual $F_n$ cannot
vanish at every primitive $q$-th root in a splitting field of
characteristic $p$. For $q\ge5$ it cannot even take a constant value
on that set. The latter assertion is independent of the constant
coefficient of $F_n$.

Thus for $\operatorname{ord}_q(p)=q-1$ the entire lower conductor
factor is a unit. For $q\equiv3\bmod4$, $q\ge7$ and
$f=\operatorname{ord}_q(p)=(q-1)/2$ there is at most one lower
Frobenius orbit of contacts, since there are exactly two orbits
and they cannot both vanish.

In the latter odd-degree case, if
$\operatorname{ord}_{q^2}(p)=qf$ (the relative order jumps), the upper
packet is a unit as well whenever $p\le n$, by the short band
degree, and whenever $p>n$, by the relative Cauchy argument below
(the support mechanism of [#167](https://github.com/porarrirr/yamamura-conjecture/pull/167)).
Therefore in this **above-degree maximal odd parent sector with a
relative jump**, any locally square full discriminant has both local
Hasse signs $(+,+)$. Indeed the only possible positive-depth orbit
has odd degree and hence even depth under local squareness. Quotient
by a square scaling makes the trace form unimodular at the odd
prime; the twist $1-X$ is a unit on every nonidentity root and
preserves this conclusion. Conversely, an odd depth in that orbit
is by itself an odd full valuation. The relatively split upper
case and $f=1$ are not covered.

## Cauchy row saturation forces three incompatible equations

Fold $F_{q^2}$ modulo $X^q-1$. For $1\le j\le q-1$, the coefficient
of $X^j$ is
$$
 B_j=\sum_{k=0}^{q-1}\frac1{j+qk}
 =\frac1q\,\frac{D'(j/q)}{D(j/q)},\qquad
 D(T)=\prod_{k=0}^{q-1}(T+k).
$$
The prime exceeds $q^2$, so every denominator is a unit. If the
folded polynomial is constant on the primitive $q$-th roots,
subtracting that constant leaves a scalar multiple of
$\Phi_q(X)=1+\dots+X^{q-1}$ (the degree of the folded representative
is at most $q-1$). In particular all the nonzero rows $B_j$ are equal.
Their common logarithmic-derivative value $s=q B_j$ would imply
$$
 H(T)\mid D'(T)-sD(T),\qquad
 H(T)=\prod_{j=1}^{q-1}(T-j/q).
$$
Write $D=T^q+a_1T^{q-1}+\cdots$ and
$H=T^{q-1}+b_1T^{q-2}+\cdots$. The quotient must be
$-sT+q-s(a_1-b_1)$. Matching degree $q-k$ for $k=2,3,4,5$ gives
the equations
$$
 (q-k+1)a_{k-1}-s a_k+s b_k-(q-s(a_1-b_1))b_{k-1}=0.
$$
The coefficients are obtained without any guessed rows:
the power sums for $D$ and $H$ are respectively
$(-1)^i\sum_{j=0}^{q-1}j^i$ and $q^{-i}\sum_{j=0}^{q-1}j^i$,
then one uses the coefficient Newton identities.

Eliminating $s$ between the $k=2$ equation and $k=3,4,5$ and
dividing by the displayed factors, all units for $q\ge5,p>q^2$,
gives respectively
$$
\begin{aligned}
 F(q)&=3q^4-3q^3+7q^2-5q+2=0,\\
 G(q)&=15q^5-55q^4+65q^3-97q^2+60q-12=0,\\
 J(q)&=27q^8-162q^7+309q^6-380q^5+381q^4-214q^3+15q^2-4q-4=0 .
\end{aligned}
$$
For example the first result is multiplied by
$-(q-2)(q-1)^3(q+1)^2/(576q)$ before normalization; the other
two exact factors are in the checker. At $q=5$, the missing degree
five coefficient of $H$ is zero as required, and the same comparison
still applies. Two integral Bézout identities give
$(F,G)\ni58528$ and $(F,J)\ni7196416$. Their integer gcd is $32$,
so simultaneous roots are impossible in odd characteristic.
The Lean module checks both exact polynomial identities and the
resulting impossibility, without assuming that either linear equation
has nonzero leading coefficient in $s$.

For $q=3$, the actual cleared folded coefficients of $2520F_9$
are $(4060,3510,2079)$. The gcd of their differences is 1,
so complete vanishing is impossible at every $p>9$. This case
needs the actual constant coefficient; the general constant-value
claim is not made for $q=3$.

## Relative jump and checks

For completeness let $p>q^2$ with relative order jump.
If an upper root $x$ with $y=x^q$ is a contact, its degree over
$\mathbf F_p(y)$ is $q$. All nonzero rows in the basis
$1,x,\ldots,x^{q-1}$ must vanish. For row $j=1,\ldots,q-1$ the relevant
value is $q^{-1}\sum_{k=0}^{q-1} y^k/(j/q+k)$.
This rational function over $\mathbf F_p(y)$ has numerator of degree
at most $q-2$ because $\sum y^k=0$. Its numerator is nonzero by evaluating
at one of the simple poles after multiplication by $D(T)$.
It cannot vanish at the $q-1$ distinct samples. For $p\le q^2$ the
leading harmonic polynomial has degree $b-1<q$ at $p\ne q$,
and cannot contain an orbit with the relative degree jump at all.

    python3 Yamamura/Research/check_above_degree_lower_saturation.py
    python3 scripts/verify.py

Python checks the power-sum coefficient certificate, the three
resultants and both Bézout identities. Literal modular replay checks
648 actual above-degree rows (367 full and 281 half parent orders),
including degree 9. Those checks are controls, not the proof over
unbounded $q$. Lean checks the elimination arithmetic, not the
cyclotomic and sign connections. Remaining: relatively split upper
contacts, odd parent orders below maximal half, and the fully split
above-degree angle sector; no general discriminant claim.
