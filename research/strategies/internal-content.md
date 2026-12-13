# A lower internal content bound even with no interlayer overlap

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870),
[#477](https://github.com/porarrirr/yamamura-conjecture/pull/477),
[#717](https://github.com/porarrirr/yamamura-conjecture/pull/717),
[#790](https://github.com/porarrirr/yamamura-conjecture/pull/790),
[#882](https://github.com/porarrirr/yamamura-conjecture/pull/882).
The conditional analytic input is precisely SchoenfeldPsiBound and
GrenieMolteniQuadBound of #252. No GRH axiom is introduced.

Let $q\equiv1\bmod4$ be prime, $n=q^{2e}\ge1\,284\,239^2$ with $e\ge1$,
in strict Q3. Write $A=\operatorname{lcm}(1,\ldots,n)F_n$,
$E=\mathbf Q(\sqrt q)$, $K_j=\mathbf Q(\zeta_{q^j})$. For **any**
nonempty subset $I\subseteq\{1,\ldots,2e\}$ put
$$
 C_I=\prod_{j\in I}N_{K_j/E}A(\zeta_{q^j}),\quad
 T_I=N_{E/\mathbf Q}C_I,\quad
 g_I=\operatorname{cont}_{\mathbf Z}(C_I),\quad
 d_I=\operatorname{sf}(g_I).
$$
Here content is the positive gcd in any integral basis of $E$;
$\operatorname{sf}$ is the positive squarefree part. If $T_I$ is square,
then under the two estimates
$$
 d_I=1\quad\text{or}\quad
   \log d_I>\frac{\sqrt n}{2\log n}.
$$
Moreover **the first alternative is impossible when
$q\equiv17\bmod24$ and $1\in I$**. In particular at $n=q^2$ and
in the square-total-overlap branch (including $D=1$) of #882, a
square full product requires the **lower conductor alone** to have
quadratic content with squarefree part $>\exp(q/(4\log q))$ in
this congruence class. This is an internal constraint within the lower
layer, *not* a bound on cross overlap $D$. A square of the full
product by itself gives the same bound on the **full** quadratic
content, even without the hypothesis on $D$.

## Arithmetic input

Write $g=g_I,d=d_I,C=C_I$. At every real embedding, pair complex
conjugates in each relative norm: $C$ is totally positive.
The stationary values are nonzero since the reduced polynomial
modulo $q$ is a unit times $X^n$. In particular $q\nmid g$.
A square $T_I=b^2$ forces $C=d\,v^2$ for some $v\in\mathcal O_E$.
Indeed, $C(\operatorname{Tr}C+2b)=(C+b)^2$ with $b>0$. In the
positive rational squareclass of the trace factor remove any factor
$q$ (already a square in $E$), obtaining squarefree $d'$ prime to $q$.
Then $C=d'v^2$ in $E$. At $p\ne q$ all ramification indices are 1,
so $v_{\mathfrak p}(C)$ has parity $v_p(d')$ at every $\mathfrak p\mid p$.
Its minimum is $v_p(g)$, proving $d'=d$; the valuations of $v$ are
nonnegative, including at $q$. In particular no class-number input
is needed.

For clarity about the individual lower layer, repeat the dyadic
calculation of #790. Put $M=2^{\lfloor\log_2 n\rfloor}$,
$z=x^{M/4}$ at a primitive $q^j$-th root $x$. The normalized weight
$MF_n(x)x^{-M}$ modulo 8 equals
$$
 1+2(z^{-2}-z^2)+4(z^{-3}+z^{-1}+z).
$$
Multiplying by the weight at $x^{-1}$ gives
$1+4(z^3+z^{-3}+z^4+z^{-4})$ modulo 8. Inversion preserves the
quadratic coset. The odd clearing scalar has even exponent **for
each conductor separately** and the monomial cancels in every pair.
In the sum over a coset all upper powers ($j>1$) vanish by full
lifting fibres. At $j=1$ the sums with exponents 3 and 4 are on
the same coset if $(3/q)=1$, hence their sum is even, and they
add to $-1$ otherwise. Thus $C\equiv1\bmod4$ always, and
$C\equiv5\bmod8$ if $1\in I$ and $(3/q)=-1$. In particular $d$ is
odd, so $v^2\equiv1\bmod2$ and $v\equiv1\bmod2$ by reducedness.
Then $v^2\equiv1\bmod4$ and $d\equiv1\bmod4$. For
$q\equiv17\bmod24$ the two dyadic places are split and $(3/q)=-1$:
$v^2\equiv1\bmod8$ there. Thus $d\equiv5\bmod8$ if $1\in I$.

At every prime $n/2<p<n$, $A$ reduces to $(L/p)X^p$ for $L$ the
clearing lcm. Each relative norm reduces to a square unit because
the scalar has even exponent and the monomial has odd order.
At split $p$ the reductions lie in $\mathbf F_p$, so
$(q/p)=1$ implies $(d/p)=1$. This input is unconditional given the
square hypothesis and does not involve a Band-2 witness.

## Explicit split-prime estimate

Put $J=\log n$, $y=\sqrt n$, $\Delta f=f(n)-f(n/2)$.
For $d>1$ the discriminants $d,q,qd$ are squarefree, $1\bmod4$.
Let $\psi_a$ be the quadratic psi of #252. The prime contribution
to $\Delta\psi_q+2\Delta\psi-\Delta\psi_d-\Delta\psi_{qd}$ has
coefficient $(1+(q/p))(1-(d/p))=0$. The other coefficients
are at most 4, so
$$
 \Delta\psi_q+2\Delta\psi-\Delta\psi_d-\Delta\psi_{qd}
    \le4(\psi(n)-\theta(n)).
$$
The elementary bound in #882 gives $\psi(n)-\theta(n)\le(2+2J)y$.
At both arguments the errors in #252 are at most $yJ^2/24$ for
$\psi$ and $y((J/6+2)\log a+J^2/12+4)$ for $\psi_a$.
Consequently
$$
 y/2\le (J/3+4)(2\log d+2\log q)+2J^2/3+32+8J
 \le (20/21)J\log d+(3/2)J^2.
$$
Here $2\log q\le J$, $J\ge28$, $J^2+12J+32\le3J^2/2$,
and $J^2\le y/100$ as in #882. If $J\log d\le y/2$ this would give
$1/2\le10/21+3/200$, impossible.

For a simple integer corollary, $39J\le\exp(J/4)$ because at
$J=28$ one has $39\cdot28=1092<2.718^7<e^7$, and $\exp(J/4)/J$
is increasing thereon. Thus $1521J^2\le y$, giving $d>n^{760}$
in the nontrivial case throughout the residual range.

## Where this much content must come from

For the individual lower layer $I=\{1\}$ every prime $p\mid d$
has odd $f=\operatorname{ord}_q(p)$. Indeed, at inert $p$ the order
contains the entire 2-part of $q-1$ and the relative residue degree
$f/2$ is even. At split $p$ the relative residue degree is $f$.
An even relative degree makes all valuations of the relative norm
even. Thus $p$ splits in $E$ and at **each** of its two primes the
valuation of $C$ is odd, so each quadratic coset must contain an odd-depth
place over $p$. These are two different actual places, not an
odd-valuation assertion about the rational norm. If their underlying
rational primes are all $\le n$, more than 760 distinct such primes
are required by the squarefree bound.

The Lean module SplitContent checks the split-prime analytic inequality
and the $g\equiv5\bmod8$ arithmetic wrapper (including $d>n^{760}$).
The harmonic-to-content descent, dyadic comparison and application to
opposite cosets above are paper proofs.

This adapts #477's asymptotic whole-product argument with the
existing two explicit bounds, and keeps the individual lower
constraint in the branch where both conductor norms are square.
It does not give an upper bound on the actual content, or show
that any candidate is residual. The next problem is to bound
its opposite-coset support or exclude its required split-prime
signature by the actual harmonic arithmetic.
