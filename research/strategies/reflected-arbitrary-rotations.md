# Reciprocal capacity for arbitrary rotations, including fully split primes

Follow-up to the [reflected Euler budgets](reflected-euler-capacity.md) on the same [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7640156428). Extends #436's arbitrary-rotation transform, and for one rotation recovers #478/#673's reciprocal triple root. No claim about sparse prescribed pairs or global nonsquareness.

Let $n>1$ be odd, $p>n$ prime, and $S^\leftrightarrow$ be the set of nonidentity $n$-th roots at which both $F_n(x)$ and $F_n(x^{-1})$ vanish over the algebraic closure of $\mathbb F_p$. For **any** nonempty set $A$ of $k$ distinct $n$-th root rotations, set
$$
C_A=\bigcap_{a\in A} a S^\leftrightarrow.
$$
Then
$$
                    (k+2)\lvert C_A\rvert\le n+k.
$$
In particular this applies at fully split primes, without a nontrivial binomial kernel. For a multiplicative rectangle $B C\subset S^\leftrightarrow$ this gives both $(|B|+2)|C|\le n+|B|$ and $(|C|+2)|B|\le n+|C|$. The earlier ordinary #436 budget is also available. The new one improves it when the common root count exceeds the number of rotations.

## Exact reflected transform

Write $P_A=\prod_{a\in A}(X-a)$, $D_a=P_A'(a)$, $\rho=\prod_{a\in A}a$. Use #436's forward transform
$$
U_A(X)=\sum_{a\in A}\frac{(X-a)^{k-1}}{D_a}F_n(X/a).
$$
It has degree $n$ and $U_A^{(k)}=(k-1)!(X^n-1)/P_A$. These identities follow by Lagrange moments on the $a$, taking exactly $k$ derivatives; the executable checks the whole derivative identity separately. Define the reflected transform
$$
V_A(X)=U_A(X)+\rho^{-1}X^{n+k}U_{A^{-1}}(1/X).
$$
For the actual constant 1 its degree is $n+k$: the second term's leading coefficient is nonzero because $U_{A^{-1}}(0)=(-1)^{k-1}$. The argument below also bounds derivatives of a constant shift, with degree at most $n+k$; if any eligible root exists the precise multiplicity proves nonzeroness.

Fix $y\in C_A$. Then $y\notin A$ and $y^{-1}\notin A^{-1}$. By the forward transform, $U_A$ at $y$ and $U_{A^{-1}}$ at $y^{-1}$ have exact multiplicity $k+1$. For $U_A$, the leading local coefficient $c$ and the ratio $d/c$ of its next coefficient to its leading coefficient are
$$
c=\frac{(k-1)!\,n}{(k+1)!\,yP_A(y)},\qquad
\frac d c=\frac{(n-1)/y-2P_A'(y)/P_A(y)}{k+2}.
$$
These follow by differentiating its given $k$-th derivative once and twice at $y$. For the reversed term use the identity
$$
P_{A^{-1}}(1/X)=(-1)^k\rho^{-1}X^{-k}P_A(X).
$$
Substitution $1/X$ and multiplication by the monomial in $V_A$ make its leading coefficient $-c$. Put $a=P_A'(y)/P_A(y)$; logarithmically differentiating the preceding product identity and transforming the next jet gives the reversed term's next-to-leading ratio
$$
\frac{n-1}{y}-\frac{(n-1-2k)/y+2a}{k+2}.
$$
In detail, the displacement of $1/X$ contributes $-(k+1)/y$ to this ratio, the monomial $X^{n+k}$ contributes $(n+k)/y$, and the next jet of $U_{A^{-1}}$ supplies the remaining fraction with a minus sign. The difference of the two ratios is exactly $-k(n+1)/((k+2)y)$, nonzero. If $C_A$ is nonempty then $k<n$, and $p>n$ odd with $n$ odd implies $p>n+1$, so no denominator or this numerator is killed. Thus each $y\in C_A$ has multiplicity **exactly $k+2$** in $V_A$. The degree gives the bound.

## Strictness in a fully split configuration

At $n=25,p=151$, let a *candidate* reciprocal set be the eight points with exponents $9,\ldots,16$ of a primitive 25th root. It is inverse-closed and contains no identity. The old global triple budget is $3\cdot8\le26$, and the gap budget easily passes. It passes **every** older #436 rotation budget: translate a common point to exponent zero, after which every rotation lies in the eight-element negative exponent set. The exact enumeration of its nonempty subsets gives maximum $(k+1)|C_A|=25$. But the rotations of exponent 0 and 1 have seven common roots, so the new bound requires $28\le27$. This excludes that entire hypothetical fully split configuration, not an actual collision at these roots. An actual nonsplit $n=21,p=41$ reciprocal contact supplies a positive multiplicity-three control; positive multi-rotation checks also use clearly labeled derivative-preserving constant deformations. The 60 artificial anchored tests use a separate constant for each row to stress the local-jet identity through $k=10$; they are not one polynomial with all those contacts.

    python3 Yamamura/Research/check_reflected_rotations.py

The next obligation is to connect such constraints to sparse **actual** split-prime collisions, or find a surviving witness without eliminating all of them. A single pair does not violate this degree bound in general.

The [maximal-ratio profile obstruction](../failures/maximal-ratio-split-pair-profiles.md)
makes the sparse exception precise: the sign-only synthetic models
can all be chosen without reciprocal pairs, and with the maximal
possible root ratio order.
