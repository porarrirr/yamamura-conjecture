# A half-degree discriminant budget for actual reciprocal cancellations

Refs #1 ([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7564955655)),
#24/#171/#210/#455/#476/#478/#479. Mathematical research, exploration.
#455 uses a reciprocal resultant after sending the harmonic roots
to their \(n\)-th powers, for a different collision energy. Here
the actual **reciprocal root product** equals a half-degree ordinary
discriminant, which bounds the exact diagonal ideal of #478.
The comparison retains odd primitive content of actual harmonic
values, rather than replacing them by arbitrary congruence data.

## 1. Global transfer of the reciprocal resultant

For odd \(n>1\), put \(m=(n+1)/2,\ L=\operatorname{lcm}(1,\ldots,n)\),
\(A=LF_n,\ A^\vee=X^n A(X^{-1})\), and use \(P,D,Q,S\) of
#478:
\[
 A+XA^\vee=X^mP(Y),\quad XA^\vee-A=X^m U D(Y),\quad
 Y=X+X^{-1},\quad U=X-X^{-1},\quad
 S=P^2-(Y^2-4)D^2.
\]
In particular \(P'=mD\) and \(\Psi_n=X^{m-1}Q(Y)\).
Write \(a_0=L,\ a_n=L/n\) and denote the roots of \(A\) by
\(\alpha_i\). The integer reciprocal index is
\[
              \Pi=a_n^{n-1}\prod_{i<j}(1-\alpha_i\alpha_j).
\]
This symmetric product has individual degree at most \(n-1\);
the elementary symmetric expression has ordinary degree at
most \(n-1\) (subtract its lexicographic top monomial using
elementary symmetric polynomials and repeat). Clearing by
\(a_n^{n-1}\) therefore makes \(\Pi\) integral.

There are no roots of \(A\) in the closed unit disk:
\((1-X)F_n=1-\sum_{j=2}^n X^j/[j(j-1)]-X^{n+1}/n\);
the positive weights sum to 1, and equality on the unit
circle forces \(X^2=X^3=1\), hence \(X=1\), which is not a
root of \(F_n\). In particular \(A\) is separable since
\(A'=L\Psi_n\), and there are no reciprocal pairs in
characteristic zero. For clarity the even degree polynomial
\(A+XA^\vee\) has all roots simple on the unit circle: the
rational function \(XA^\vee/A\) is \(X\) times a finite
Blaschke product with zeros \(1/\overline{\alpha_i}\) in
the open disk. Its boundary argument has strictly positive
derivative (sum of positive Poisson kernels) and winding
number \(n+1\). It takes the value \(-1\) precisely in these
\(n+1\) simple points, excluding \(X=\pm1\). Thus \(P\) has
\(m\) simple real roots in \((-2,2)\).

There are exact global identities
\[
\begin{split}
 \operatorname{Res}(A,A^\vee)&=(-1)^nA(1)A(-1)\Pi^2,\\
 \operatorname{Disc}(P)&=2^{m-1}m^m|\Pi|,\\
 \operatorname{Disc}(S)&=\operatorname{Disc}(A)\big(4^{n-1}\Pi\big)^2 .
\end{split}
\]
The first follows by splitting the product over all ordered pairs
into diagonal and off-diagonal pairs. For the second, take the
resultant of \(A+XA^\vee\) and \(XA^\vee-A\). At a root of the
former the latter equals \(-2A\), giving
\(2^{n+1}a_0^2 A(1)A(-1)\Pi^2\). Using the trace forms instead,
the product of \(U\) over the reciprocal pairs of roots is
\(4A(1)A(-1)/a_0^2\) and the product of \(D\) is the square
of \(\operatorname{Res}(P,D)/a_0^{m-1}\). Equating gives
\(|\operatorname{Res}(P,D)|=2^{m-1}a_0|\Pi|\), then use \(P'=mD\)
and positivity of the real discriminant of \(P\).
For the third, the degree-\(n\) polynomial \(S\) has leading
coefficient \(4a_na_0\) and roots \(\alpha_i+\alpha_i^{-1}\), since
\(S(Y)=4A(X)A(X^{-1})\). The differences of these roots are
\((\alpha_i-\alpha_j)(1-1/(\alpha_i\alpha_j))\). Taking products
and using \(\prod_i\alpha_i=-a_0/a_n\) proves the identity.

## 2. Uniform diagonal budget at every odd prime not dividing n

Let \(p\nmid 2n\); work over a finite unramified extension
in which \(Q\) splits, normalizing \(v(p)=1\). Its trace roots
\(y\) have distinct reductions. Let
\(r_y=\min(v(P(y)),v(D(y)))\); by the local trace identity
this is the minimum reciprocal depth. Then
\[
           v_p(\operatorname{Disc}(P))\ \ge\ 2\sum_{Q(y)=0}r_y.
\]
The sum over geometric trace roots is the valuation of the
diagonal ideal norm index \(J\) of #478, with residue degrees
included. In particular at a prime-power degree the entire
odd-prime-to-\(n\) index satisfies **\(J^2\mid\operatorname{Disc}(P)\)**.

To see the bound without assuming \(p>n\), write
\(P=p^s P_0\) with \(P_0\) primitive; hence
\(v(\operatorname{Disc}(P))=s(2m-2)+v(\operatorname{Disc}(P_0))\).
At \(y\), \(P'=mD\) and
\((y^2-4)D'(y)=mP(y)-yD(y)\) imply that
\(P(y),P'(y),P''(y)\) are all in \(p^{r_y}\). Here \(y^2-4\)
is a unit and the derivative coefficient \(P''/2\) is integral
because \(p\) is odd; **no assumption \(p\nmid m\)**.
Thus for \(r_y>s\) the first three Taylor coefficients of
\(P_0(T+y)\) belong to \(p^{r_y-s}\).
Hensel-factor \(P_0\) into monic polynomials for its distinct
finite residue clusters and a primitive complementary factor
(the leading coefficient of \(P_0\) need not be a unit).
The complementary factors are units at that residue, so the
same first-three-coefficient divisibility holds in its monic
cluster factor \(M_y(T+y)\).

If the first three coefficients of a monic polynomial \(M\)
are in \(p^t\), multiplication by \(M'\) on the algebra
\(\mathcal O_K[T]/(M)\) has its first two rows zero modulo
\(p^t\), since \(M\equiv0\bmod T^3\) and
\(M'\equiv0\bmod T^2\) there. Its determinant is the
resultant (up to the discriminant sign), so the cluster
discriminant has valuation at least \(2t\).
Multiply the cluster discriminants: cross resultants
and the complementary discriminant are integral.
Finally the \(m-1\) trace roots give
\(\sum_y \min(r_y,s)\le(m-1)s\). This pays for the common
scalar and gives the claimed global bound.

## 3. Exact above-degree collision budget

Suppose \(p>n\), \(y=x+x^{-1}\) is a trace root of \(Q\),
and \(a=v(A(x)), b=v(A(x^{-1}))\) are both positive. Put
\(r=\min(a,b)\), \(s=v(P(y))\). Over the unramified field put
\(U(T)=\sqrt{T^2-4}\) on the disk around \(y\) with initial
value \(U(y)=x-x^{-1}\); this is an integral analytic unit
because \(p\) is odd. The two functions \(f_\pm=P\pm UD\)
give the two original reciprocal root branches, up to units.
Their exact differential identity is
\[
                  f_\pm'=\pm (mf_\pm-2LQ)/U.
\]
Each branch has an exact quadratic mod-\(p\) cluster at \(y\):
\(Q\) is separable and its first derivative is a unit.
At \(y\), the first derivative of each branch has the
valuation of its constant, so its two root displacements
have valuation respectively \(a/2\) or \(b/2\) (use the
two-term Newton side and odd residue characteristic).
The reciprocal product \(\Pi\) contributes, locally, the
sum of **four** cross-branch distances in the trace coordinate.
Indeed \(X+X^{-1}\) is étale on both disks, and the inverse
of a root from one disk lies in the other. The other factors
\((z_i-z_j)\) and \(z_i,z_j\) in the trace difference identity
are units across the two different disks. Thus the local
contribution is at least \(2r\), with equality when \(a\ne b\).
This particular trace cluster contributes **exactly**
\(a+b+4r\) to \(\operatorname{Disc}(S)\) if \(a\ne b\).

There is a sharper rule when \(a=b=r\). At a root \(y+t\)
of one branch the product of its differences from the
two roots of the other branch has valuation \(v(P(y+t))\),
by the unit times distinguished quadratic factorization.
If \(s=r\), this value is \(r\), because the higher
Taylor terms of \(P\) at displacement \(r/2\) are strictly
deeper. If \(s>r\), write \(q_1=Q'(y)\). The leading
quadratic equation at either branch gives
\(t^2\sim U(y)^2 D(y)/(Lq_1)\), where \(\sim\) denotes
equality of leading terms. Also
\(D''(y)\equiv-2 Lq_1/U(y)^2\bmod p\).
Hence the linear and cubic terms of \(P\) at this root have
sum with leading term \((2m/3)D(y)t\), nonzero; the
quadratic and higher terms are deeper. Here \(p>n\ge3\),
so 2,3 and \(m\) are units. If \(2s\ne3r\), the exact
local contribution to \(v_p(\Pi)\) is therefore
\[
                        2\min(s,3r/2).
\]
At equality \(2s=3r\), one of the two opposite leading
displacements may cancel, but **not both**: the two
motion terms have opposite nonzero leading coefficients.
The depth is at least \(3r\), with any excess in only one
of the two cross-branch matches.

All statements are local by trace residue, weighted by its
residue degree when folded over \(\mathbb Q_p\). The
identity in §1 adds all noncritical reciprocal collisions
too; those may create extra factors in \(\operatorname{Disc}(P)\)
and must not be counted as diagonal content. For \(p>n\)
the resulting budget is also
\(v_p(\operatorname{Disc}(S))-v_p(\operatorname{Disc}(A))
\ge4 v_p(J)\). In particular any marked prime \(p>n\) with
\(v_p(\operatorname{Disc}(P))\le1\) cannot have a diagonal
contribution. This constrains one of the two mechanisms in
#476/#478, but does not exclude a marked off-diagonal pair.

## Checks and next obligation

The exact replay checks the three global identities at sixteen
actual odd degrees and compares the full prime-to-2n trace-pencil
content against the half-degree discriminant exactly. It also checks
the local diagonal budget by precision
lifting. At actual \(n=21,p=41\), the balanced reciprocal
critical pair has depths \((1,1)\), \(s=1\), and contributes
2 to \(v_{41}(\Pi)\), hence 4 to the discriminant excess.
Two synthetic constant-only changes of \(F_{25}\), at
\(p=151\) and with the harmonic derivative unchanged,
test the other branches: \(c=16812\) has depths \((2,1)\)
and reciprocal contribution 2; \(c=5789\) has depths
\((1,1)\), \(s=2\), and reciprocal contribution exactly 3,
so the naive claim that **all** diagonal contributions to
the reciprocal index have valuation exactly \(2r\) is false.
The synthetic cases are not about the actual \(F_{25}\).

Run `python3 Yamamura/Research/check_reciprocal_discriminant_budget.py`
(python-flint 0.9.0) and `python3 scripts/verify.py`.
Lean checks the pair-difference and depth accounting algebra,
not the full p-adic cluster and resultant proof.

The next actual obligation is to bound the square part of the
half-degree trace discriminant at the eligible marked primes,
and separately exclude the off-diagonal signed content of #478.
The norm being square on all finite chosen local tests is not
a contradiction, and no universal prime witness is claimed.

## Lean verification status

`Yamamura.Research.ReciprocalDiscriminantBudget` compiles under Lean 4.36 and is kernel-checked: root transport denominator clearing `(x+x⁻¹−y−y⁻¹)xy = (x−y)(xy−1)` — the reciprocal diagonal pair identity, unequal-depth budget `a+b+4min = 6min + (max−min)`, and balanced leading-term cubic cancellation. Registered as graph node `reciprocal-discriminant-budget-input`. p-adic cluster and discriminant proofs remain unformalized.
