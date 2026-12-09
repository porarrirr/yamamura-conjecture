# A half-degree integer resultant for odd Yamamura degrees

Ref. #1. Mathematical reduction with exact cross-checks; no Lean proof is claimed.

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
No uniform nonsquare claim is made. Lean and repository checks not run.

Next obligation: force a nonsquare uniformly for n ≡ 1 mod 4, especially
at square degrees. For a prime p not dividing n, if there is just one common
linear factor of S_m and R modulo p, the mod-p² calculation can be localized:
lift that root of S_m and test R there, because the complementary resultant
is a unit. Test and prove this odd-valuation criterion next; no claim is made
that a suitable p always exists.
