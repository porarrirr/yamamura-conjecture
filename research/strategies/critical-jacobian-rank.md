# A rank obstruction on the curve of critical values

Paper result for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870) and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871). It applies to a **prescribed** odd square degree in the third quarter, whether the root is prime or composite. It does not rely on an average over degrees or on GRH.

## Statement

Fix $n=m^2$ with $m\ge3$ odd, $M=2^{\lfloor\log_2 n\rfloor}$ and $3M/2\le n<7M/4$. Write
$$
 H_n(Z)=\sum_{j=1}^n Z^j/j,\quad \alpha_\zeta=M H_n(\zeta),\quad
 B(X)=\prod_{\substack{\zeta^n=1\\\zeta\ne1}}(X-\alpha_\zeta).
$$
Let $C$ be the smooth projective curve $Y^2=B(X)$, $J$ its Jacobian, and $\infty_\pm$ the two rational points with $Y/X^{(n-1)/2}=\pm1$ at infinity. In particular $B$ uses the critical values of **one fixed polynomial**. The Galois action permutes the $\zeta$ labels.

1. $C$ has genus $(n-3)/2$. The class $D=[\infty_- -\infty_+]$ has infinite order. Even over the maximal unramified extension of $\mathbb Q_2$, the $2$-primary torsion of $J$ has exponent at most two.
2. For **any** rational point $P$ with $X(P)\in 4\mathbb Z_2$, the classes $D$ and $E=[P-\infty_+]$ are independent modulo torsion. In fact their images are independent in $J(\mathbb Q)/(2J(\mathbb Q)+J(\mathbb Q)_{\rm tors})$.
3. If $J(\mathbb Q)$ has rank one, the discriminant of $1+H_n$ is nonsquare, and its Galois group is the symmetric group.

For (3), since $H_n'=1+Z+\cdots+Z^{n-1}$ and $n\equiv1\bmod8$, the resultant identity gives
$$
 B(-M)=M^{n-1}\prod_{\zeta\ne1}(1+H_n(\zeta))
      =\left(\frac{M^{(n-1)/2}}{m}\right)^2\operatorname{disc}(1+H_n).
$$
Here and below the product is over nontrivial $n$th roots. Thus a square supplies $P$ with $X=-M$. Apply (2) and the [checked odd-square Galois equivalence](odd-square-galois-bridge.md). More generally (2) obstructs *every* integral constant shift simultaneously. No upper bound of one on the rank is known from this argument. The proof below does not require the finite generation theorem to deduce independence.

## 1. Branch labels and rational halves

Work at 2 in a finite unramified extension $K/\mathbb Q_2$ containing the $n$th roots of unity. Indeed these are obtained by lifting the distinct roots in a finite field containing $\mu_n$, since $n$ is odd. Put $u=\zeta^{M/2}$, and let $x=\bar u$ denote its reduction in the residue field $k$. The labels $x$ run over the nontrivial $n$th roots in $k$. Only the summands with $j=M/2,M,3M/2$ can survive modulo 4. Therefore
$$
 \alpha_x\equiv u^2+2(u+u^3)\pmod4.                                     \tag{1}
$$
In particular the branch values are distinct even modulo 2. Consequently $B$ is separable over $\mathbb Q$, and the degree-two map to the $X$ line has $n-1$ simple branch points $W_x=(\alpha_x,0)$ and is unramified at infinity. This gives the genus by Riemann–Hurwitz. The formulas also identify the Galois action on the geometric branch labels with $x\mapsto x^a$ for $a\in(\mathbb Z/n)^\times$ by the cyclotomic Galois action.

Here is an elementary account of the torsion classes needed below. Write $U=\infty_++\infty_-$, let $\iota$ be the hyperelliptic involution, and work first over an algebraic closure of $\mathbb Q$. For every degree $r$ divisor $V$ one has $V+\iota V\sim rU$ by fibres of $X$. Thus an invariant divisor class of degree $r$ is exactly a class satisfying $2[V]=r[U]$. Each such class has an invariant representative. To see this write $\iota V-V=\operatorname{div}v$. After multiplying $v$ by a constant we have $v\iota v=1$. Take $h=1+v$ if $v\ne-1$ and $h=Y$ otherwise. Then $v=h/(\iota h)$, making $V+\operatorname{div}h$ invariant.

Removing fibres in pairs now gives
$$
 V\sim \sum_{x\in S}W_x+\frac{r-|S|}{2}U,\qquad |S|\equiv r\bmod2.       \tag{2}
$$
The only ambiguity is $S\leftrightarrow S^c$. Indeed a function with invariant divisor is an eigenfunction of $\iota$ with eigenvalue $\pm1$. It is either rational in $X$, or $Y$ times a rational function of $X$. The valuations at the branch points therefore all have the same parity. The complement gives the same class by $\operatorname{div}Y$ and $2W_x\sim U$.

For $r=0$ this describes geometric two-torsion. For $r=1$ it describes halves of $D$ after adding $[\infty_+]$ to such a half. If the class is rational, the subset is Galois stable up to complement. Every Galois orbit has even cardinality $\varphi(d)$ with $d>1$ odd. Any element swapping the two subsets would also force $|S|=(n-1)/2$ even. Thus there is no rational *odd* subset up to complement, and $D\notin 2J(\mathbb Q)$.

## 2. A divisor test at 2

For a degree-zero divisor $V$ over $K$, form $U_i(V)$ by multiplying the leading coefficients of $X-\alpha_i$ at each geometric point of $V$, raised to the point's multiplicity. The index $i$ denotes a branch label. At $W_i$ use local parameter $Y$ and leading coefficient $1/B'(\alpha_i)$, at infinity use $1/X$ and leading coefficient one, and everywhere else use the value. The products belong to $K^\times$ by invariance. Take their squareclasses modulo a common scalar. This gives a homomorphism on $J(K)$, killing twice every class.

For completeness, for a function $h$ let $d_i=v_{W_i}h$, let $c_i$ be its leading coefficient there, and let $N$ be the sum of its orders at finite points. The rational function $h\iota h$ on the $X$ line equals $c_\infty\prod_{Q\ {\rm finite}}(X-X(Q))^{v_Q h}$. Its leading coefficient at $\alpha_i$ is $(-1)^{d_i}c_i^2 B'(\alpha_i)^{d_i}$ by the parameter $Y$. Comparison gives
$$
 U_i(\operatorname{div}h)=(-1)^N c_i^2/c_\infty.
$$
This proves the asserted independence from the representative. We use here the [identification in Milne, *Jacobian Varieties*, §1, Theorem 1.2 and the following paragraph](https://www.jmilne.org/math/xnotes/JVs.pdf#page=3) of the Jacobian with degree-zero divisor classes over a field when a rational point is present. Equivalently one can rigidify a line bundle at $\infty_+$, so the descent isomorphisms fixing the fibre are unique and satisfy the cocycle identity. A nonzero rational section then supplies a divisor.

Write $[a]$ for the Teichmüller lift of $a\in k^\times$. For $z=2^h v$ with $v$ a unit define the additive logarithm modulo 4 by
$$
 \ell(z)=\overline{(v/[\bar v]-1)/2}\in k.
$$
It is additive under multiplication and kills squares. The resulting map $\lambda$ takes $J(K)$ to the space of vectors over $k$ indexed by the branches modulo constant vectors, by applying $\ell$ to the $U_i$. We have $\lambda(D)=0$. For $X(P)\in4\mathbb Z_2$, (1) gives
$$
                  \lambda(E)_x=x+x^{-1}\pmod{\text{constants}}.         \tag{3}
$$

For the two-torsion class $T_S$ in (2) write $t_x=1_{x\in S}$. By the choice of local parameter its $i$th squareclass is
$$
 (-1)^{t_i}\prod_{j\ne i,\ t_i\ne t_j}(\alpha_i-\alpha_j).
$$
Indeed outside $S$ the product has even length. Inside $S$, the factors at the other $|S|-1$ points produce one minus sign and $1/B'(\alpha_i)$ cancels their unoriented product, leaving the inverse complementary product. Inverting does not change a squareclass. The sign at a point inside $S$ is essential.

For $x\ne y$ the unit $(u-v)^2$, where $v$ lifts $y$ as $u$ lifts $x$, is a square with the same residue as $\alpha_x-\alpha_y$. Subtracting this square from (1) for the difference, dividing by $2(u-v)^2$, and reducing gives
$$
 \ell(\alpha_x-\alpha_y)=\frac{y+1+x^2+xy+y^2}{x+y}.
$$
Since $\ell(-1)=1$, a representative of the vector is
$$
 w_x=t_x+\sum_{y\ne x,1}(t_x+t_y)\frac{y+1+x^2+xy+y^2}{x+y}.           \tag{4}
$$

## 3. The linear calculation

Extend $t$ by $t_1=0$ and interpolate $f=\sum_{j=0}^{n-1}f_j Z^j$ over $k$ on $\mu_n$. We have $f(1)=0$ and $f_0=0$, since the sum of the values is $|S|=0$ in $k$. Put $g(Z)=1+Z+Z^2$. In the sum (4), replace $(t_x+t_y)/(x+y)$ by the divided difference of $f$. For the monomial $Z^j$, $1\le j<n$, this is $\sum_{l=0}^{j-1}x^{j-1-l} y^l$, including the derivative value at $y=x$. On summing over **all** $y\in\mu_n$ only powers $y^0,y^n$ survive. The former contributes $(1+x^2)f(x)/x$ and the latter $f_{n-1}$. Subtract the summands at $y=1,x$, respectively $g(x)f(x)/(x+1)$ and $g(x)f'(x)$. Including $t_x$ yields
$$
 w_x=g(x)\left(\frac{f(x)}{x(x+1)}+f'(x)\right)+f_{n-1}.                \tag{5}
$$

Suppose $w_x$ equals $b(x+x^{-1})$ modulo constants for $b\in\mathbb F_2$. Set
$$
 P(Z)=f(Z)+Z(Z+1)f'(Z)=\sum_{j=1}^{(n-1)/2}(f_{2j}+f_{2j-1}) Z^{2j}.
$$
Multiplying (5) by $x(x+1)$ gives equality with $c(x^2+x)+b(x+1)^3$ for $g(x)P(x)$ and some $c\in k$. This equality holds at $1$ as well since $f(1)=0$. Hence by all $n$ roots and the degree bound,
$$
 gP=c(Z^2+Z)+b(Z+1)^3+(Z^n-1)(a+dZ)                                \tag{6}
$$
for some $a,d\in k$. Write $p_j$ for the coefficient of $Z^j$ in $P$. Coefficients 0 through 5 give
$$
 a=b,\qquad d=c+b,\qquad p_2=c+b,\qquad p_2=b,\qquad
 p_4=p_2,\qquad p_4=0.
$$
Since $n\ge9$ all these comparisons avoid the high terms. Thus $a=b=c=d=0$, and $P=0$. In particular (3) never equals the image of **any** geometric two-torsion class over $K$, and
$$
                  \lambda(T_S)=0\ \Longleftrightarrow\
                  f_{2j}=f_{2j-1}\quad(1\le j\le(n-1)/2).              \tag{7}
$$

## 4. Injectivity over the unramified field

For every subset as in (2) with $r=0$, the interpolation coefficients satisfy
$$
 f_j=\sum_{x\in\mu_n}t_x x^{-j},\qquad f_{2j\bmod n}=f_j^2.
$$
The first formula follows by orthogonality since $n=1$ in $k$ and the second uses $t_x\in\mathbb F_2$. If (7) holds, $f_1=f_2=f_1^2$. For $j>1$ even, $f_j=f_{j/2}^2$, and for $j>1$ odd, $f_j=f_{j+1}=f_{(j+1)/2}^2$. Strong induction gives $f_j=f_1$ for $1\le j<n$. Thus $f(x)=f_1$ on the nontrivial roots, so $S$ is empty or full and $T_S=0$.

We have proved that $\lambda$ is injective on the **whole** geometric two-torsion group, which is defined over $K$ by (2). This works over every larger finite unramified extension as well. An unramified point of order four would have a nonzero double in this kernel, which is impossible.

Every rational torsion point maps under $\lambda$ to the image of a two-torsion point, as odd torsion is killed. By (3) and (6), no relation involving $E$ with odd coefficient and any multiple of $D$ can belong to $2J(\mathbb Q)+J(\mathbb Q)_{\rm tors}$. For $D$ alone the torsion correction would have to be odd by injectivity, and hence divisible by two, contradicting §1. This proves the two independent classes modulo doubling and torsion. An integer relation modulo torsion could be divided through by the maximal common power of two, contradicting that independence.

## Remaining obligation

The statement is pointwise, but only a necessary rank jump for squareness. In particular **high genus does not give an upper bound of one on the rank**. One possible next step is to cut down the image of $J(\mathbb Q)$ in the dyadic vector space by global descent at the bad primes dividing critical-value differences. It suffices to rule out the particular vector (3), even when the rank is larger. The test on rational torsion does not exclude that vector on a free generator.

## Exact finite checks

Run `python3 Yamamura/Research/check_critical_jacobian.py` with Python 3.12.16 and the standard library. For the prime-square controls $n=25,49$ and mixed $n=441$, it checks the binary defining polynomials for irreducibility and exact root order, then computes the critical values and all ordered branch differences in the unramified ring modulo 4. For every basis candidate $\{1,j\}$ of the even-subset space (using exponents as labels), it compares (4) with (5) and computes the binary rank after removing constants. The short formula used to evaluate (5) sums $\sum_{j=1}^{(n-1)/2}(x/v)^{2j}=x/(x+v)$ for $v\ne x$, and zero for $v=x$ since $(n-1)/2$ is even. The last column tests the vector (3) computed at $X=-M$, without assuming that its fibre has a rational point.

| $n$ | Residue degree | Ordered differences | Rank on two-torsion | With (3) |
|---:|---:|---:|---:|---:|
| 25 | 20 | 552 | 22 | 23 |
| 49 | 21 | 2,256 | 46 | 47 |
| 441 | 42 | 193,160 | 438 | 439 |

The ranks in this table are ranks of finite binary matrices. These computations do not determine the Mordell–Weil ranks.

## Verification boundary

The [character calculation](critical-jacobian-character.md) reduces the required exclusion to a sufficient vanishing condition on a single binary character of the rational group, and gives a formula at odd places. These are paper arguments.

[CriticalDyadicKernel.lean](../../Yamamura/Research/CriticalDyadicKernel.lean) verifies the coefficient argument and the resulting constancy on nontrivial roots from the polynomial identity (6), the degree and constant-term conditions and the doubling recurrence. [CriticalDescent.lean](../../Yamamura/Research/CriticalDescent.lean) verifies the final group argument for an abstract homomorphism with the stated properties. The curve, its divisor theory, the construction of the map, the derivation of these hypotheses and the connection to the discriminant here are paper mathematics. Neither module proves a rank bound or any instance of the conjecture by itself.
