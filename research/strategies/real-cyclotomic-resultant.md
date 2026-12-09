# A half-degree integer resultant for odd Yamamura degrees

Ref. #1. Mathematical reduction with exact cross-checks. The compression and the post-elimination valuation step now have kernel-checked Lean 4.36 modules.

Put $n=2m+1>1$, $L=\operatorname{lcm}(1,\ldots,n)$, and
$A(X)=L F_n(X)=\sum_{i=0}^n a_iX^i$. The identity below works for every
integer polynomial $A$ of degree at most $n$.

Define the trace polynomials $T_0=2$, $T_1=Y$, and $T_{j+1}=YT_j-T_{j-1}$,
so $T_j(z+z^{-1})=z^j+z^{-j}$. Define the circular autocorrelation
$w_d=\sum_{0\le i,j\le n,\ i-j\equiv d\pmod n}a_i a_j$.
Set $S_m=1+\sum_{j=1}^m T_j$ and $R=w_0+\sum_{j=1}^m w_jT_j$.
Then, with the monic polynomial as the first resultant argument,
$$
\operatorname{Res}(1+X+\cdots+X^{n-1},A(X))=\operatorname{Res}(S_m(Y),R(Y)).
$$

Indeed, for $z^n=1$, multiplication gives
$A(z)A(z^{-1})=\sum_{d=0}^{n-1}w_dz^d=R(z+z^{-1})$, since $w_d=w_{n-d}$
for $1\le d<n$. For $z\ne1$ an $n$th root of unity, $S_m(z+z^{-1})=
z^{-m}(1+z+\cdots+z^{n-1})=0$. Two such $z$ give the same trace only
when they are reciprocal, as both satisfy $U^2-(z+z^{-1})U+1=0$.
There are $m$ reciprocal pairs, and $S_m$ is monic of degree $m$.
Taking the product over those pairs proves the identity, including
when $A$ has a common root with the geometric sum.

By [Cullinan–Gajek-Leonard (2025), equations (2)–(6)](https://math.colgate.edu/~integers/z39/z39.pdf),
for $n\equiv1\pmod4$ discriminant nonsquareness is equivalent to
$n\operatorname{Res}(S_m,R)$ not being an integer square. The denominator
$L^{n-1}$ is a square, and a rational square that is an integer is an integer
square. At a square degree the factor $n$ can also be dropped.

This uses a rank-$m$ multiplication matrix in $\mathbf Z[Y]/(S_m)$
rather than rank $2m$ in the original quotient. The identity commutes
with reduction modulo any integer, including prime powers. The real
cyclotomic factors of $S_m$ can be treated separately by multiplicativity.

## Reproduction and scope

Run the adjacent checker from the repository root:

```sh
node Yamamura/Research/real_cyclotomic_resultant.js
```

The checker uses exact BigInt arithmetic and checks every Bareiss division.
The compressed matrix uses traces and circular autocorrelation; the reference
matrix is formed by direct division by the original geometric sum. The
determinant routine is shared. V8 replay passed for all 25 odd degrees 3
through 51, 200 signed synthetic inputs, and 10 common-root cases.
For the 12 tested degrees 5,9,…,49, the resulting integer was nonsquare.
At degree 9 the computed resultant agrees with the published factorization.
No uniform nonsquare claim is made. `Yamamura.Research.TraceCyclotomic`, `Yamamura.Research.TraceNorm`, and `Yamamura.Research.TraceResultant` formalize the trace compression, including shared roots; `discr_mul_leadingCoeff_eq_trace` connects the signed odd-degree discriminant with the compressed resultant.

## A mod-$p^2$ certificate even when the resultant vanishes mod $p$

Suppose $n\equiv1\pmod4$, $p\nmid n$ is prime, and $M$ is the integer
multiplication matrix of $R$ in the power basis modulo $S_m$. Let $d$
be the nullity of $M$ mod $p$. It is also the degree of
$\gcd(\overline S_m,\overline R)$: writing $\overline S_m=G S'$ and
$\overline R=G R'$ with $S',R'$ coprime, the residue class of a polynomial
lies in the kernel precisely when it is a multiple of $S'$.

Work over $\mathbf Z_{(p)}$ and eliminate all possible unit pivots,
allowing row and column swaps. After $m-d$ pivots the matrix is block
upper triangular with units on the leading diagonal and a $d$ by $d$
lower-right block $B$ divisible by $p$ entrywise. Consequently
$$
   v_p(\det M) = d+v_p(\det(B/p)).
$$
All operations that produce $B\bmod p^2$ can be performed in
$\mathbf Z/p^2\mathbf Z$, since only units have been inverted. If $d$ is
odd and $B/p\bmod p$ is invertible, the resultant has valuation exactly
$d$. Because $p\nmid n$, and $L^{n-1}$ has even valuation, the
discriminant is nonsquare. Failure of this test says nothing about the
square class. This avoids a simple-root hypothesis and does not require
any roots to be rational over $\mathbf F_p$. The Lean module
`Yamamura.Research.ModP2Certificate` kernel-checks the valuation calculation
after the unit-pivot elimination: scaling a residual $d\times d$ block by $p$
adds exactly $d$ to the determinant valuation, and a block upper-triangular
matrix with unit pivot determinant and nonsingular scaled residual block has
valuation $d$. Formalizing the constructive elimination and nullity calculation
is still separate work.

Replay:

```sh
node Yamamura/Research/real_cyclotomic_resultant.js --valuation
```

All primes up to 10,000 were eligible for the search, except those
dividing the degree. It finds witnesses for 15 of the 20 degrees
5,9,…,81; each reported valuation was checked against the direct exact
resultant, not only against the compressed matrix. In particular:
(n,p,v) = (9,1531,1), (25,11,1), (81,109,1). No witness of this type
was found in range for n=29,37,41,49,73. A synthetic degree-21 matrix
at p=43 exercises nullity 3, verifies valuation 3 by exact determinant,
and rejects the companion synthetic case with a singular scaled block.

The test removes the need to factor the full integer resultant for
an individual witness. It does not supply a prime uniformly. The
remaining mathematical obligation is to force nonsquareness at all
remaining degrees, especially square degrees. Do not treat a bounded
prime search as a uniform result.
