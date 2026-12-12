# Pooled Euler multiplicity bounds for reciprocal harmonic fibres

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7640156428), research on the exploration node target. Related #79 (Cauchy rank), #84 (reflected homogeneous rows above degree), #625 (above-degree ordinary Euler integration), #660 (effective CRT kernel), #679 (reciprocal support), #698 (limits of sign-only noncancellation), and #701 (prime-power Cauchy refinements). No change to the fixed theorem or selected route.

The new point is a **multiplicity budget shared by all actual conductors**. Incomplete harmonic rows below the degree admit separate integrations; reflection makes their multiplicity larger if an inverse fibre also survives. Above the degree, reflection can be integrated jointly with the real constant-one row, or yields an exact contradiction when the prime is very close to the degree.

## Labels and actual vanishing

Let $n>1$ be odd, $A=L_nF_n$, $p$ odd, and $d>1$ a divisor of $n$ prime to $p$. For a primitive $d$-th root $x$ over $\mathbb F_p$, assume $A(x)=0$ modulo $p$. Let $M\mid d$, $\operatorname{rad}(d/M)=\operatorname{rad}(d)$, with
$$
\operatorname{ord}_d(p)=M\,\operatorname{ord}_{d/M}(p).
$$
Equivalently, the full kernel of reduction to $d/M$ is contained in the Frobenius group at $d$ (#660). Thus the $M$ roots of $X^M-y$, $y=x^M$, are exactly the conjugates over $\mathbb F_p(y)$. They are all actual zeros. The choice of $M$ need not be maximal; for mixed conductors a common divisor of their effective kernels may be used. In particular one uses the effective CRT kernel, not the product of naïve local wild degrees. At degree primes the statement concerns the prime-to-$p$ tame roots only and still applies.

If $p\le n$, put $e$ equal to the largest $p$-power at most $n$ and $b=\lfloor n/e\rfloor$. Reduction of $A$ is a unit times $H_b(X)^e$ with $H_b=\sum_{k=1}^b X^k/k$, so the same actual zero set comes from $H_b$. Write $b=Mv+s$, $0\le s<M$. For a polynomial $\sum_{h=1}^M X^h R_h(X^M)$, vanishing on the full fibre is equivalent to all $R_h(y)=0$: after reduction modulo $X^M-y$, the remainder has degree less than $M$, and the fibre has $M$ distinct roots. Here the rows are
$$
R_{h,w}(Y)=\sum_{j=0}^{w-1}\frac{Y^j}{h+Mj}.
$$
Their two interval groups are $h=1,\ldots,s$ with $w=v+1$ and $h=s+1,\ldots,M$ with $w=v$. When $b<M$ no fibre is possible by degree.

Whenever one also imposes $A(x^{-1})=0$, the entire fibre above $y^{-1}$ is zero. This includes an inverse-stable Frobenius orbit automatically. If $y^{-1}$ is in a different Frobenius orbit, it must be counted separately; if it is in the same orbit, count it only once.

## The incomplete (leading-band) result

For any nonempty group with $w$ terms and a set $C$ of distinct row indices, all denominators below are nonzero. Define
$$
I_{C,w}(Y)=\sum_{j=0}^{w-1}\frac{Y^j}{\prod_{c\in C}(Mj+c)},\qquad
D=MY\,\frac{d}{dY}.
$$
For each $c\in C$, applying $\prod_{a\in C\setminus\{c\}}(D+a)$ to $I_{C,w}$ gives precisely $R_{c,w}$. Those operator polynomials span all polynomials in $D$ of degree at most $|C|-1$: evaluating at $D=-c$ diagonalizes their coefficient test. Thus a common nonzero root of the rows is a root of multiplicity at least $|C|$ of $I_{C,w}$. The conversion from Euler jets to ordinary derivatives is triangular with nonzero leading factors $(My)^j$; the derivative orders are less than $p$ since the indices are distinct in $\mathbb F_p$. This is a **multiplicative degree budget**, not just the dimension of the span of rows.

If both $y$ and $y^{-1}$ are roots, reflect the index by
$$
c^\ast=p-M(w-1)-c,\qquad
R_{c^\ast,w}(y)=-y^{w-1}R_{c,w}(y^{-1}).
$$
All reflected denominators are still in $[1,p-1]$. In **both** interval groups the reflected index interval is the original translated by $\delta=p-b-1\ge0$. An interval of length $a$ thus gives $a+\min(a,\delta)$ distinct valid rows.

Let $R$ count distinct geometric $y$ contributed by any collection of actual contacts with the same $M$, across all their conductors. For arbitrary contacts take $\delta=0$; for a reciprocal-closed collection use the actual $\delta$. The simultaneous inequalities are
$$
\begin{aligned}
(s+\min(s,\delta))R&\le v,\\
(M-s+\min(M-s,\delta))R&\le v-1.
\end{aligned}
$$
The first inequality is vacuous if $s=0$. The count is a sum of degrees of distinct residue orbits **at the descended coordinate**, not of rational primes or of multiplicities in the harmonic gcd. Different conductor orders give disjoint $y$ sets because $\operatorname{ord}(y)=d/M$. If a collection consists of disjoint actual irreducible factors of degrees $f_i$ with kernel divisible by $M$, its $R$ is $\sum_i f_i/M$.

For comparison, the additive Cauchy argument in a length-$w$ group
bounds its row count by $w-g$ when a descended root has degree $g$:
the independent rows must lie in the subspace of multiples of the
minimal polynomial. Across the two groups this yields
$b\ge f+(M^2+1)/2$ for odd $M$, with $f=Mg$ (or a stronger bound if
the top group is empty). Euler integration replaces this additive
constraint by multiplication of the row count and root count.

For one ordinary orbit of degree $f$ this gives $M(f+1)\le2b$; when $n=s_0^2$, $b<s_0$ so $M(f+1)\le2s_0-2$. When $\delta\ge M$, the reciprocal budget strengthens to $v\ge MR+1$. For an inverse-stable orbit of degree $f$, this yields $b\ge M(f+1)$. For two distinct reciprocal orbits of degree $f$ each it gives $b\ge M(2f+1)$. These estimates can be applied simultaneously for every divisor $M$ of an effective kernel. They do not assign a depth or a sign to a surviving orbit.

## Above the degree: the constant row and doubled multiplicity

Suppose $p>n$, $v=n/M$, so $y^v=1$ and $y\ne1$. All rows for $h<M$ vanish; they are $Y R_{h,v}(Y)$ after writing their terms with indices $j=1,\ldots,v$. The final row is $1+Y R_{M,v}(Y)$, with the actual constant 1.

If $0<p-n<M$, reflection of row $h=p-n$ is row $M$ **without** the constant. A reciprocal pair would force $R_{M,v}(y)=0$ and $1+yR_{M,v}(y)=0$ simultaneously. Thus such a pair cannot occur. More precisely a deformation of the constant would have to have constant zero modulo $p$ in this range; the derivative alone does not give the contradiction.

For $\delta=p-n\ge M$, ordinary and reflected homogeneous rows can be jointly integrated. Using indexing $j=1,\ldots,v$, put
$$
C=\{1-M,\ldots,0\}\cup\{\delta-M+1,\ldots,\delta-1\}.
$$
These are $2M-1$ distinct offsets in $\mathbb F_p$. Set
$$
Q_C(Y)=\frac{1}{\prod_{c\in C\setminus\{0\}}c}
          +\sum_{j=1}^v\frac{Y^j}{\prod_{c\in C}(Mj+c)}.
$$
All denominators are nonzero: original indices lie in $[1,n]$; reflected ones have largest value at most $p-1$. Omitting the offset $c=0$ from the operator product gives the original constant-bearing row. Each other omission gives an ordinary or reflected homogeneous row; its constant term vanishes because the offset 0 is included. Thus the Euler jets through order $|C|-1$ vanish at every complete reciprocal $y$. The full operator produces $\sum_{j=1}^{v}Y^j$, also zero at $y$. It follows that the multiplicity is at least $|C|+1=2M$ (indeed exactly $2M$, since the geometric sum has simple roots away from 1). Reflection of the last, constant-bearing row can further reduce exact support but is not needed for this budget.

Consequently the complete reciprocal fibres above degree have
$$
2M R\le v=n/M,\qquad\text{equivalently }2M^2R\le n .
$$
With no reflection the same integration uses just offsets $1-M,\ldots,0$ and recovers #625's $(M+1)R\le v$. The homogeneous reflected rows by themselves give #84's
$(2M-1)R\le v-1$ in this separated range. The extra constant-one row
was not included there. In the short-gap branch one may also use
#657's trace-gap budget, which already excludes these shapes by a
different argument; the direct argument here shows the explicit
role of the constant.

There is a further symmetrization. Put $B=(D Q_C)/Y$, of degree
$v-1$. Its coefficient of $Y^j$ is the inverse product of the
homogeneous-row denominators at $j$. Reflection permutes the
$2M-2$ homogeneous offsets and changes all denominator signs
under $j\mapsto v-1-j$. Therefore $B$ is reciprocal. Define
$$
Z=Q_C+Y^{v+1}Q_C(1/Y).
$$
Its derivative in Euler notation satisfies the exact identity
$D Z=M(v+1)Y^{v+1}Q_C(1/Y)$: the two $YB$ terms cancel. The scalar
$M(v+1)=n+M$ is nonzero mod $p$ because $p\ge n+M$ and $n+M$ is
even. Both summands vanish at each reciprocal fibre. The derivative
has multiplicity exactly $2M$ there, so $Z$ has multiplicity exactly
$2M+1$. Its degree is $v+1$ since $Q_C(0)\ne0$. This sharpens the pooled bound to
$$
                      (2M+1) R\le v+1.
$$
For $M=1$ this recovers the familiar global reciprocal triple
capacity of #673; it does not exclude a lone split pair. The
[arbitrary-rotation reflection](reflected-arbitrary-rotations.md)
makes a distinct conditional cut for fully split configurations.

## Strict controls and exact replay

* Below degree at actual Q3 $n=441$, $p=29$, $d=63$, one has $b=15$, $M=3$, $f=6$. The earlier additive Cauchy bound allows this candidate; the single short polynomial now needs multiplicity 3 at both descended roots, beyond its degree 4. At $13225,229,d=575$ the ordinary Euler budget permits the orbit but reflection excludes it (the orbit is inverse-stable).
* At $441,43$, conductors 9 and 63 could each fit the ordinary budget, but cannot coexist. At $3249,113$ the reciprocal bound allows either conductor 9 or 171 separately, but not both. These are global pointwise exclusions of pooled shapes, not verified active collisions.
* Above degree at $441,457$ the primitive conductor 441 has $f=21$, $M=7$, two inverse orbits would contribute $R=6$, and $v=63$. The previous pooled ordinary bound gives 48 versus 63; the new requirement is 84. At $3249,3257$ the primitive reciprocal pair passes the earlier budget but is excluded by the constant-row contradiction. For a strict improvement even over #84 and #657, at actual Q3
$n=14161=119^2$, $p=14633$, $d=14161$, one has $f=204$,
$M=17$, $v=833$, and proposed reciprocal union $R=24$.
The #84 budget gives $792\le832$, the un-symmetrized test gives
$816\le833$, the global reciprocal triple count passes, and the
short-gap budget gives $408\le472$. Symmetrization instead needs
$840\le834$ and excludes the pair. Full primitive gcds independently
confirm the exclusions.
* Over $\mathbb F_{179}$ the genuine harmonic row $H_{154}$ has a complete $M=3$ fibre above $y=103$, but not its inverse. This even-order $y$ is **not** a Yamamura odd-degree example; it controls the need for the reciprocal hypothesis.

Replay with CPython, SymPy and python-flint:

    python3 Yamamura/Research/check_reflected_euler_capacity.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py

The checker compares row gcds with integrated Euler jets, checks the reflected indices, and independently intersects the entire fibre in the original variable where roots of unity split. Lean proves the Euler-to-derivative step, characteristic-dependent multiplicity, pooled degree counting, and the reflection arithmetic. The harmonic and cyclotomic linkage is written above. The bound is about support, not leading units: the next unresolved step is to force an actual odd rational valuation or a nonsquare unit, particularly in the $M=1$ sector after the large-kernel possibilities are removed.
