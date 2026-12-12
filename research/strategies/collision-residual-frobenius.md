# Actual derivative restriction for all above-degree Hasse collisions

Same [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7639601341) as the [synthetic profile obstruction](../failures/split-hilbert-probe-profiles.md). Related: #689, #693, #695 and #697. The synthetic profiles need not obey the conditions below, which depend on the actual harmonic coefficients and their derivative. This extends the single-contact residual Frobenius formula of #693. No universal exclusion is claimed.

## Above-degree formula with mixed depths

Let $n>1$ be odd and $p>n$ an odd prime. Write $F=F_n$, $G=F_n'=S_n$, $A=LF$, and $U=T_A$, $V=T_{(1-z)A}$ in the critical algebra, as in #693. The same formula applies to an integral constant shift of $F$, with its exact derivative unchanged. We work with the indicated rational trace forms; in the odd-square target these are the two rational forms in #693.

Over $\mathbb F_p$ put $T=\gcd(F,G)$ monic, $H=G/T$, and $F=T^2f$. Let $t=\deg T$ and $m=\deg f=n-2t$; $f$ is separable and prime to $T$ since $G$ is separable. Each irreducible factor $h$ of $T$ corresponds to one unramified component of the critical algebra and has positive depth $e_h=v_p(A)$. Let $J$ be the product of factors of odd depth, $E=T/J$, $r=\deg J$, and
$$
\mathcal U_E=\prod_{h\mid E}N_{\mathbb F_p[X]/h\,/\,\mathbb F_p}
                   \big(\overline{p^{-e_h} A}\big).
$$
When $E=1$, the product is 1. A bar on $A$ in this formula means evaluation in the Hensel component before dividing and reducing. Let $\Delta$ denote the polynomial discriminant, with the convention $\Delta(1)=1$.

For a diagonalization over $\mathbb Z_p$, let $d_0(B)$ be the determinant of the unit residues in the **even** exponent block of the form $B$ (remove even powers of $p$). The following are equalities of squareclasses over $\mathbb F_p$:
$$
\begin{aligned}
d_0(U)&\sim
(2nL)^t
\,\Delta(J)\,J(1)E(1)\,\Delta(f)\,\mathcal U_E,\\
d_0(V)&\sim d_0(U)\,n/J(1).
\end{aligned}
$$
Let $\delta_B$ be the unit of the full determinant after removing its $p$-power. For $r>0$ the exact Hasse sign is
$$
\epsilon_p(B)=\chi_p\big((-1)^{\binom r2}d_0(B)\delta_B^{\,r-1}\big).
$$
It is $+1$ for $r=0$. Hence an assumed local square determinant removes the dependence on $\delta_B$; if all contacts have odd depth, **no lifted angular values** remain in the Hasse test. The remaining discriminant of $f$ reads the parity of Frobenius on its simple roots.

In particular, for an actual odd square, if $p>n$ is fully split at level $n$, every positive depth is odd, and the rational determinant is locally square, then
$$
\epsilon_p(U)=\chi_p\big((-1)^{r/2}J(1)\big)\operatorname{sgn}(\operatorname{Frob}_p\mid f),\qquad
\epsilon_p(V)=\chi_p\big((-1)^{r/2}\big)\operatorname{sgn}(\operatorname{Frob}_p\mid f).
$$
The derivative relation therefore restricts exactly the sign that was tunable by a compensating unit in the synthetic construction. It does not yet determine the Frobenius sign of the actual residual polynomial.

## Derivation

For $c=1/n$, the leading coefficient of $f$, the regular complement has
$$
\Delta(H)\operatorname{Res}(H,A)\sim
\Delta(G)\Delta(T)\,L^{n-1-t}\operatorname{Res}(H,f).
$$
The cross-resultant in the product discriminant is square and
$\Delta(G)=(-1)^{(n-1)/2}n^{n-2}$. This factor must be retained even
though it happens to be square at the target odd-square degrees.

The identity $H=2T'f+Tf'$ gives, on evaluating at the $m$ roots of $f$,
$$
\operatorname{Res}(H,f)=(-1)^{(m-1)/2}c\,\Delta(f)\prod_{a:T(a)=0}f(a).
$$
Indeed $c^{\deg H} \prod H(\beta)$ contributes $c^{\deg H-t+2-m}=c$ after replacing the two factors by resultants and the derivative product. The two interchange signs combine to $(-1)^{m(\deg H+t)}=1$ since $\deg H+t=n-1$. At each contact,
$$
2T'(a)^2 f(a)=G'(a)=\frac{n}{a(a-1)}.
$$
The product of the $a$ has odd order, is rational over $\mathbb F_p$, and is a square. Taking the product across contacts gives $\prod f(a)\sim(-1)^t(n/2)^t T(1)$. The even positive-depth blocks contribute $\Delta(E)\mathcal U_E$; multiplying by $\Delta(T)$ leaves $\Delta(J)$. For $V$ the whole even-block determinant changes by $(G/J)(1)=n/J(1)$. The resultant sign and the contact sign combine to
$(-1)^{(m-1)/2+t}=(-1)^{(n-1)/2}$. Together with $c$ and $\Delta(G)$
this gives the square $n^{n-3}$. Finally $L^{n-1-t}\sim L^t$ and
$(n/2)^t\sim(2n)^t$. For the Hasse formula use the tame symbol of an even and an odd entry or two odd entries: writing $d_1$ for the odd unit determinant, the expression is $(-1)^{\binom r2} d_0^r d_1^{r-1}$, and $\delta_B\sim d_0 d_1$.

## Verification and limits

The independent executable constructs integer cyclic trace pairings and computes their Hasse signs by fraction-free leading determinants. In a separate path it Hensel-lifts the irreducible contact factors, determines depths and leading units, and computes the residual Frobenius formula. At $25,31$ the two genuine linear contacts have depths 1 and 1, full $U$ unit 13 and Hasse pair $(+,-)$; the unit is nonsquare, so this is not an example of the locally square obstruction. At three known isolated witnesses at 25 the two computations agree. A fixed shift of the constant to 652 at the same degree creates depths 1 and 2 and verifies the even-depth correction. Degree 21 at 41 supplies a genuine degree-two contact. Degree 21 at 31 and the derivative-preserving degree-7 constant shift at 13 test the general normalization at nonsquare derivative discriminants; the latter has a degree-two contact. No new nonsquare degree is claimed.

    python3 Yamamura/Research/check_collision_residual_frobenius.py
    python3 scripts/verify.py

Next: use the actual residual Frobenius signs on the collision support of #697 to exclude the paired products, together with whatever corrections are needed at primes at most the degree. The formulas give a check or reduction of those actual signs, not a theorem that they never match.

## Tame primes below the degree: a small geometric remainder

For odd $p\nmid n$, including $p\le n$, take any exact reduction
$\bar A=\gamma P^e$ over $\mathbb F_p$ with $\gamma$ a unit and $e$ odd.
For $p\le n$ choose $e=p^{v_p(L)}$, $P=H_b=\sum_{j=1}^b X^j/j$,
$b=\lfloor n/e\rfloor$, and $\gamma=L/e\bmod p$.
Define $T=\gcd(G,P)$, $H=G/T$, $K=P/T$ and $J,E,t,r,\mathcal U_E$ as
above. Then a single formula valid throughout the tame sector is
$$
d_0(U)\sim
\Delta(G)(\gamma n)^t(-1)^{t(t-1)/2}
\,T(1)\operatorname{Res}(H,K)\,\Delta(E)\mathcal U_E,\qquad
d_0(V)\sim d_0(U)\,n/J(1).
$$
Indeed $\operatorname{Res}(H,T)\sim
n^t(-1)^{t(t-1)/2}T(1)\Delta(T)$ by evaluating $H(a)=G'(a)/T'(a)$ at
all roots of $T$: the signs from interchanging $H,T$ and replacing
$a-1$ by $1-a$ cancel, since $\deg H=n-1-t$. The odd exponent $e$
does not change a character, and $\Delta(H)\sim\Delta(G)\Delta(T)$
removes the second factor $\Delta(T)$. The even-depth factors then
give the displayed result. For an odd square with locally square
determinant and all positive depths odd, $t=r$ is even and this
simplifies to
$$
\epsilon_p(U)=\chi_p\big(T(1)\operatorname{Res}(H,K)\big),\qquad
\epsilon_p(V)=\chi_p\big(\operatorname{Res}(H,K)\big).
$$
Here $t(t-1)/2$ and $r/2$ have the same parity. The leading digit of
$L$ and all lifted angular values disappear from these two signs,
conditional on the specified odd depths and local square.

The large degree never enters the polynomial arithmetic directly.
Compute $G\bmod P$ by geometric binary doubling. This remainder is
divisible by $T$; dividing it by $T$ gives $R=H\bmod K$ with the
small degree of $K$. With $a=\operatorname{lc}K$, recover the exact
resultant as
$$
\operatorname{Res}(H,K)=
(-1)^{\deg H\deg K}a^{\deg H-\deg R}\operatorname{Res}(K,R).
$$
At the genuine Q3 degree $7307^2=53,392,249$, $p=102299$ of #695, the
calculation uses $b=521$ only. It obtains $T(1)=74651$, the deflated
resultant 337, the leading values 93088 and 33108 by residue-class
grouping, and the square unit 56322. This independently gives
$(-1,+1)$ at that actual prime. It does not assert those products
on the entire collision support at that degree.

    python3 Yamamura/Research/check_collision_tame_remainder.py

The [ramified packet formula](ramified-collision-trace-jordan.md)
handles odd primes dividing the degree separately.
