# Harmonic inverse-pair determinants: signs, depth hull and forced divisibility

Mathematical exploration for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871)
(odd-prime-witness and odd-composite-witness). Paper result and exact
controls only. No change to the route, fixed target, graph or verifier.

The depth-hull method itself is not new: compare
[#455](https://github.com/porarrirr/yamamura-conjecture/pull/455)
and the fibre moment minors of
[#836](https://github.com/porarrirr/yamamura-conjecture/pull/836).
Here the nodes are **all inverse pairs at once**, the signed weights are
the actual harmonic values divided by the derivative of the real
cyclotomic product, and the last determinant is exactly the full product
up to sign. New information is nonvanishing and the sign of **every**
determinant, its size, the exact corank in the second prime band and
a next-digit test. We rederive the integral used in
[#912](https://github.com/porarrirr/yamamura-conjecture/pull/912);
there is no reliance on the Sidon assertion or on its reduction modulo a prime.

## 1. Integer chain and main statements

Let $n=4r+1\ge5$, $m=2r$, $L=\operatorname{lcm}(1,\ldots,n)$,
$F=1+\sum_{k=1}^n X^k/k$, $A=LF$.
This includes every odd square $n\ge9$, with any number of prime factors.
For $1\le j\le m$ set $z_j=\exp(2\pi\mathrm i j/n)$ and
$u_j=z_j+z_j^{-1}$. The monic polynomial
$C(T)=\prod_i(T-u_i)$ satisfies
$$
 z^m C(z+z^{-1})=1+z+\cdots+z^{n-1}.
$$
Define $U(z+z^{-1})=A(z)A(z^{-1})$ as a Laurent polynomial identity,
and put $U_i=U(u_i)$. Both polynomials have integer coefficients:
$z^j+z^{-j}$ is generated from $2,T$ by $P_{j+1}=TP_j-P_{j-1}$.
Define
$$
 h_j=\sum_i\frac{u_i^jU_i}{C'(u_i)},\qquad
 D_s=\det(h_{a+b})_{0\le a,b<s}\quad(0\le s\le m),\qquad D_0=1 .
$$
By Lagrange interpolation $h_j$ is the coefficient of $T^{m-1}$
in $T^jU\bmod C$, so all the entries and determinants are integers.

**Theorem.**

1. $D_s>0$ for $s\le r$, and $\operatorname{sgn}D_s=(-1)^{s-r}$
   for $s>r$. In particular
   $D_m=(-1)^r\prod_i U_i=(-1)^r\prod_{d\mid n,\ d>1}
   \operatorname{Res}(\Phi_d,A)$.
2. For $p>n$ the lower convex hull of $(s,v_pD_s)$ has slopes
   $v_p A(z_i)+v_p A(z_i^{-1})$, one per geometric inverse pair.
   Neither linear splitting nor a distinct-depth assumption is needed.
3. Put $M=\prod_{n/2<p<n}p$ and let $\mathcal B$ consist of primes
   $n/3<p<n/2$ with $p^2>n$. For $p\in\mathcal B$, write
   $D=n-2p$, $R=2s\bmod D$ (least nonnegative) and
   $b_{s,p}=\lfloor\min(R+1,D-R)/2\rfloor$.
   The corank of the $s$-matrix modulo $p$ is **exactly** $b_{s,p}$
   for $s\le r$. For $p\mid M$ it is $\min(s,m-s)$ at every size.
   Section 6 goes one digit further; corank is not generally valuation.
4. Write $S_{s,p}$ for the sum of the $s$ smallest slopes at $p>n$.
   In particular, at the middle size,
   $$
   \prod_{p>n}p^{S_{r,p}}
    \ \mid\ \frac{D_r}{M^r\prod_{p\in\mathcal B}p^{b_{r,p}}},
   \qquad
   \log\frac{D_r}{M^r\prod_{p\in\mathcal B}p^{b_{r,p}}}
      \le (41/144+o(1))n^2.
   $$
   This controls only a particular excess of the depths. It does **not**
   show that $\sum_i v_p U_i$ is odd for some prime. Section 7
   gives actual strict-Q3 examples separating these issues.

## 2. The harmonic integral and strict Loewner minors

For $u=z+z^{-1}$, $|z|=1$, let
$$
 w(t)=1-t^n,\quad B(t)=\int_0^1\frac{w(v)}{1-vt}\,dv,\qquad
 W(u)=\left|1+\int_0^1 w(t)\frac z{1-tz}\,dt\right|^2.
$$
This is independent of the choice of the conjugate. At $z^n=1$ the
geometric sum gives $W(u)=|F(z)|^2$. Even at $z=1$ the integrand
is bounded by $\sum_{j=0}^{n-1}t^j$, so $B(t)\le H_n$ and
$W\le(1+H_n)^2$, where $H_k=\sum_{j=1}^k 1/j$. Also
$$
 g_t(u)=\Re\frac z{1-tz}=\frac{u/2-t}{1-tu+t^2}
 \ge -\frac1{1+t}.
$$
Indeed its derivative in $u$ is positive for $0<t<1$. Since
$1/(1+t)\le1-t/2$ on $[0,1]$, the real part in the definition of
$W$ is strictly larger than $1/4$ and $W>1/16$.

The identity
$$
 \Re\frac1{(1-tz)(1-v\bar z)}
   =\frac{1+tg_t(u)+vg_v(u)}{1-tv}
$$
gives, after integration,
$$
 W(u)=c+\int_0^1 2w(t)(1+tB(t))g_t(u)\,dt,\qquad
 c=1+\int_0^1 w(t) B(t)\,dt.
$$
The bounded estimates above justify the double integrals. Set
$\lambda=t+t^{-1}>2$ and
$d\rho=w(t)(1+tB(t))(1-t^2)t^{-2}\,dt$. Then
$$
 \frac{W(u)-W(v)}{u-v}
    =\int_0^1\frac{d\rho}{(\lambda-u)(\lambda-v)}.
$$
Here and for divided differences below the arguments are **strictly
less than 2**. This follows from
$g_t(u)=(1-t^2)/(2t^2(\lambda-u))-1/(2t)$, subtracting
**before** integrating (the separated terms need not be integrable at
zero). The two denominators offset $t^{-2}$ at zero; at one they
stay bounded away from zero. This is an interpolating function, not
an assertion about differentiating the critical Laurent polynomial $U$.

In particular every square minor of these divided differences between
two disjoint, increasingly ordered node lists is strictly positive.
Expand the determinant under the integral and symmetrize the samples:
one obtains the product of the two Cauchy determinants
$\det(1/(\lambda_j-u_i))$ and $\det(1/(\lambda_j-v_i))$
integrated over ordered samples. For distinct ordered $\lambda_j$ the
Cauchy formula gives the same nonzero sign in both determinants.
The measure has positive density on every interior interval. Each
term is integrable by the same two-denominator bound. This strict
positivity in characteristic zero is **not** a local unit assertion.

## 3. All signs, including the reciprocal half

Write $D_s(V)$ for the same determinant with $V_i$ instead of $U_i$;
in particular $D_s=L^{2s}D_s(W)$, using $W_i=W(u_i)$.
For a polynomial $P$ of degree at most $m-2$, interpolation gives
$$
 \sum_i\frac{P(u_i)}{C'(u_i)}=0,\qquad
 \sum_i\frac{P(u_i)}{(\lambda-u_i)C'(u_i)}
       =\frac{P(\lambda)}{C(\lambda)}.
$$
Consequently
$$
 \sum_i\frac{P(u_i)W_i}{C'(u_i)}
       =\int_0^1\frac{P(\lambda)}{C(\lambda)}\,d\rho.
$$
The subtraction occurs inside the integral as above; the rational
factor is $O(\lambda^{-2})$ at infinity. For nonzero real squares
$P=Q^2$, $\deg Q\le r-1$, this is strictly positive. Thus
$D_s(W)>0$ for $s\le r$.

For $s>r$ put $\ell=m-s<r$. The full matrix factors as a Vandermonde,
the diagonal of $W_i/C'(u_i)$ and the transpose Vandermonde. Hence
$D_m(W)=(-1)^r\prod_i W_i$. The complementary principal minor identity gives
$$
 D_s(W)=D_m(W)\,D_\ell(1/W).
$$
Indeed the bottom $\ell$ indices of the inverse matrix use the highest
$\ell$ coefficients of the interpolation polynomials
$C(T)/((T-u_i)C'(u_i))$. In reverse order, after multiplication by
$C'(u_i)$ they are monic polynomials in $u_i$ of degrees $0,\ldots,\ell-1$.
The basis change and reversal occur on both sides, so no sign is introduced.

Here is a finite proof that $D_\ell(-1/W)>0$ when $0<\ell<r$.
Match the integral for $W$ at all nodes and at $-2,-1,1$ by a
finite positive quadrature for the vector of functions $g_t$.
These functions extend continuously to $t=0,1$ at all those arguments.
On each member of a finite partition the normalized integral lies in
the convex hull of the image of the closed subinterval: approximate by
convex sums and use compactness of that convex hull (affine dependence
reduces every sum to at most one more point than the dimension).
Choose the partition to include at least $m+1$ pairwise separated
closed interior intervals of positive mass, treating the gaps as other
members. At least $m+1$ distinct interior samples result.
Since $g_0(u)=u/2$ and $g_1(u)=-1/2$ there, this gives a rational interpolant
$$
 \widetilde W(u)=a+b u+\sum_{j=1}^k c_j/(\lambda_j-u),
 \qquad b\ge0,\quad c_j>0,\quad \lambda_j>2,\quad k\ge m+1
$$
after merging duplicates. For nonreal arguments its imaginary part has
the strict sign of the argument's imaginary part. On each real pole-free
interval its derivative is positive. Its zeros are therefore real and
simple; at least $k-1$ lie between successive poles, and there are
none in $[-2,2]$ because $\widetilde W(-2)>0$. At most one is negative.

Taking the **negative** reciprocal gives
$$
 \widetilde V=-1/\widetilde W
  =a'+b'u+\sum_j c'_j/(\eta_j-u),\qquad
 c'_j=1/\widetilde W'(\eta_j)>0,\quad b'\ge0.
$$
The poles $\eta_j$ are precisely the zeros just described. The
polynomial part follows by expansion at infinity: $b'=0$ unless
$a=b=0$, when $b'=1/\sum_j c_j$. For $\deg P\le2\ell-2$
the affine part times $P$ has degree $\le m-2$ and contributes zero.
The remaining functional is
$\sum_j c'_j P(\eta_j)/C(\eta_j)$. It is positive on nonzero squares of
that degree, since $m$ is even, $|\eta_j|>2$, and there are at least
$m$ distinct poles. This proves the assertion. The case $\ell=0$
needs only the full determinant. The sign of $D_s$ is therefore
$(-1)^{r+\ell}=(-1)^{s-r}$.

## 4. The depth polygon and what it actually counts

Fix $p>n$ and split the $n$-th roots in a finite unramified extension
of $\mathbf Q_p$ (lift the distinct finite-field roots), with $v(p)=1$.
For distinct inverse pairs, $u_i-u_j=(z_i-z_j)(1-1/(z_i z_j))$ is
a unit since the roots reduce injectively. So every $C'(u_i)$ is a unit.
Sort $d_i=v(U_i)=v(A(z_i))+v(A(z_i^{-1}))$ increasingly and set
$S_{s,p}=\sum_{i\le s}d_i$. Cauchy–Binet gives
$$
 D_s=\sum_{|I|=s}\ \prod_{i<j\in I}(u_i-u_j)^2
                    \prod_{i\in I}\frac{U_i}{C'(u_i)} .
$$
Each summand has precisely the sum of its selected depths. Therefore
$v_pD_s\ge S_{s,p}$ with equality at $s=0,m$ and at every strict gap
$d_s<d_{s+1}$, by uniqueness of the minimizing subset. The partial sums
are convex, and any convex minorant lies below the chords joining these
touched vertices. These chords are exactly the partial-sum polygon.
At ties the inequality can be strict, e.g. $(n,p,s)=(21,631,1)$
gives $0<1$.

In particular
$$
 S_{s,p}=\sum_{j\ge1}\big(\#\{i:d_i\ge j\}-(m-s)\big)_+ .
$$
The length of the terminal string of $p$-divisible determinants is the
number of positive-depth pairs: the last zero ordinate is touched.
Thus $p\mid\gcd(D_m,D_{m-1})$ iff at least two distinct inverse pairs
have positive depth. One positive-depth pair can still have even depth.
At the central size, even very deep contacts on at most half the pairs
make **zero** contribution to $S_{r,p}$.

## 5. Exact coranks below the degree

At $n/2<p<n$, $A\bmod p$ is the monomial $(L/p)X^p$, so $U$ is
constant modulo $p$ on the nodes. Here $p\nmid n$. Interpolation gives
$h_0,\ldots,h_{m-2}\equiv0$ and $h_{m-1}\not\equiv0$.
For $s\le r$ the matrix is zero. At larger sizes the last $2s-m$
rows and columns form an invertible anti-triangular block, with all
other entries zero. This proves the first-band corank.

For $p\in\mathcal B$ put $d=m-p$, $D=2d+1=n-2p$.
Here $p$ is odd, $p\nmid n$, and $p>2d+1$. The restriction $p^2>n$
is automatic for $n\ge9$ in this open band; it excludes $n=5,p=2$.
For $0<s\le r$ replace the row monomials by
$$
 Q_i(z+z^{-1})=(z^{i+1}+z^{-i})/(z+1),\qquad 0\le i<s .
$$
These are monic of degree $i$ by the alternating finite sum, so this
preserves determinant and rank. Let $[z^a]_n$ denote the coefficient
at $a\bmod n$ after folding modulo $z^n-1$. With $u=z+z^{-1}$ the
new $i,j$ entry is exactly
$$
 [z^{m-i}]_n\, U(u)(u-2)u^j .
$$
Indeed differentiating the identity for $C$ at $z^n=1,\ z\ne1$ gives
$1/C'(u)=(u-2)(z^m+z^{-m})/n$. Multiplication by $Q_i$
replaces the two powers by $z^{m-i}+z^{i-m}$. Sum over the pairs,
include $z=1$ with zero contribution and use Fourier orthogonality.

The columns parametrize all symmetric Laurent polynomials $f$ supported
in $[-s,s]$ with $f(1)=0$, since $f=(u-2)P(u)$ with $\deg P<s$.
Set $c_p=L/p$. Modulo $p$,
$$
 A(z)\equiv c_p(z^p+z^{2p}/2),\qquad
 U\equiv c_p^2\big(5/4+(z^p+z^{-p})/2\big).
$$
By symmetry the frequencies tested are $m-s+1,\ldots,m+s$;
none meets the support of $f$. Thus the constant term of $U$
drops out, and the kernel equations on the coefficients $f_j$ are
$$
 f_j+f_{j-D}=0\qquad(d-s+1\le j\le d+s).
$$
There is no hidden wrap: all indices lie in $[-m,m]$ since
$d<r$ and $s\le r$. Coefficients outside $[-s,s]$ are zero.

Here is the exact dimension count. In each residue class modulo $D$,
the coefficients in $[-s,s]$ alternate; all interior edges are tested
since $[-s+D,s]\subseteq[d-s+1,d+s]$ when nonempty.
A chain is free of a boundary zero iff its top index is $s-x$ and
its bottom is $-s+y$, with $0\le x,y\le d$. Indeed a bottom
$-s+y$ is forced to vanish for $y\ge d+1$ (the tested equation
at the bottom itself), and similarly a top $s-x$ for $x\ge d+1$
(the equation one step above). Write $2s=hD+R$, $0\le R<D$.
Since $0\le x+y\le2d=D-1$, the free chains are in bijection with
$x+y=R$ in this range: the top minus bottom is then precisely $hD$.
This argument also covers $2s<D$, when some residue classes are absent.
The number of free chains is $t=\min(R+1,D-R)$, each of length $h+1$.

Reflection interchanges $x,y$. If $h$ is odd then $R$ is odd, there
are $t/2$ reflected pairs, and all chain sums vanish. If $h$ is even,
then $R$ is even. There is one self-reflected chain with an allowed
alternating vector; the symmetric dimension is $(t+1)/2$ before imposing
$f(1)=0$. The self-reflected vector has nonzero sum, so this last
condition costs exactly one dimension. In both cases the answer is
$\lfloor t/2\rfloor$, including $R=0$ and $R=D-1$ where it is zero.
Size zero is immediate.

Corank $b$ forces valuation **at least** $b$ by elementary elimination
over the local integers. For $s>r$, adjoining one row and one column
can reduce corank by at most one, giving the further lower bound
$\max(0,b_{r,p}-(s-r))$. We make no general equality claim there.

## 6. A next-digit criterion in the full-corank subband

Let $p\in\mathcal B$, $1\le s\le r$ and $d=m-p\ge2s$.
Then $b_{s,p}=s$. Define
$$
 J_s(d)=\det_{0\le i,j<s}
  \int_0^1 t^{d-2}(1-t)^2(1+t)(t+t^{-1})^{i+j}\,dt .
$$
The entries are $p$-integral and
$$
 \frac{D_s}{p^s}\equiv(c_p^2/2)^s J_s(d)\pmod p.
$$

To see this, the cyclic coefficient at $1\le a<n$ of the unscaled
$F(z)F(z^{-1})$ is exactly
$$
 [z^a]_n\, F(z)F(z^{-1})
 =\left(\frac1a+\frac1{n-a}\right)(1+H_a+H_{n-a}-H_n).
$$
The terms involving the constant supply $1/a+1/(n-a)$; use partial
fractions on each of the two sums of $1/(k(k+b))$ with $b=a,n-a$.
Since $h_j=[z^{m-1}]_n Uu^j-[z^m]_n Uu^j$
(by the mixed formula at $i=0$ and symmetry about $m+1/2$),
only coefficients with $m-2s+1\le a\le m+2s$ occur. Both $a,n-a$
are strictly between $p$ and $2p$ since $d\ge2s$ and $p>2d+1$.
Thus $p(1+H_a+H_{n-a}-H_n)\equiv1+1-3/2=1/2$.
For $a=m-e$ the remaining factor reduces to
$1/(d-e)+1/(d+1+e)$ modulo $p$. In the coefficient difference
for $h_j$, sum over the symmetric powers of $u^j$:
the four shifted reciprocal terms integrate to
$t^{d-2}(1-t)^2(1+t)(t+t^{-1})^j$.
This gives the displayed congruence entrywise after dividing by $p$.

The integral is a positive Gram determinant. Its entries have denominators
dividing $T_d=\operatorname{lcm}(1,\ldots,d+2s)$, with $d+2s<p$.
The Vandermonde integral of Section 8 (with $m=d$, $B=0$ in the
integral only) gives $0<J_s(d)\le1$. Thus for every fixed odd
$d\ge2s$ and primes $p>\max(2d+1,T_d^s)$, $n=2(p+d)+1$
has $v_p(D_s)=s$. This is a determinant family, **not** a claim
that infinitely many such degrees are squares.

More explicitly put $x=2d+1$ and
$E(a_0,\ldots,a_k)=\prod_{j=0}^k((d-j)(d+1+j))^{a_j}$.
Direct expansion gives
$$
 J_1=\frac{2x}{E(1,1)},\qquad
 J_2=\frac{864 x^2}{E(2,1,2,1)},\qquad
 J_3=\frac{518400 x^3(109x^4-2810x^2+14221)}{E(3,3,2,3,2,1)} .
$$
For a reproducible algebraic check, the moment of degree $j$ is
$\sum_{k=0}^j\binom jk J_1(d-j+2k)$ by integration.
After multiplying the size-$s$ identity by
$(\prod_{i=-5}^{6}(d+i))^s$, both sides have degree at most
$11s\le33$. The exact checker verifies 34 distinct inputs for each.
Consequently **all** admissible $s=1,2$ in this subband have
$v_p(D_s)=s$. For $s=3$ the excess condition is precisely
$$
 v_p(D_3)>3\quad\Longleftrightarrow\quad
 p\mid 109n^4-2810n^2+14221,
$$
since $x\equiv n\bmod p$.

## 7. Why these digits do not decide the target

Already $(n,p,s)=(13,5,2)$ gives corank one but $v_5(D_2)=2$.
Here are two strict third-binary-quartile odd squares in the subband
of Section 6 with corank three **and valuation four**. For the digits
only, let $D'_3$ use $A'=pF$ instead of $LF$; then
$D_3=c_p^6D'_3$ with $c_p$ a unit.

| square root | $p$ | $D'_3/p^4\bmod p$ | quadratic character of the full product |
| ---: | ---: | ---: | ---: |
| 649 | 168499 | 42935 | $-1$ |
| 1351 | 815623 | 134768 | $+1$ |

The digits use the coefficient formula above, computing $pH_t\bmod p^2$
as $H_{\lfloor t/p\rfloor}+pH_{t\bmod p}$ because each complete
nonmultiple block sums to zero after scaling. The full product reduces
to $(c_p/2)^{n-1}(2^n+1)/3$ modulo $p$ by multiplying the Band-2
polynomial at all nonidentity roots (raising to $p$ permutes them).
Its character is therefore that of $3(2^n+1)$. Both are units, of
opposite quadratic status. The examples are not asserted to be residual
roots; in particular a negative character at such a prime excludes
residuality. The same corank and the same valuation excess in an
auxiliary determinant do not determine even this local square test.

## 8. Heights of both halves and the prime-band saving

For $0<s\le r$, expand the Gram determinant in Section 3 by
continuous Cauchy–Binet. With $\lambda=t+t^{-1}$,
$C(\lambda)=t^{-m}(1-t^n)/(1-t)$ and
$|\lambda_i-\lambda_j|=|t_i-t_j|(1-t_i t_j)/(t_i t_j)$, one gets
$$
 \frac{D_s}{L^{2s}}=\frac1{s!}\int_{[0,1]^s}
 \prod_i t_i^{m-2s}(1-t_i)^2(1+t_i)(1+t_iB(t_i))
 \prod_{i<j}(t_i-t_j)^2(1-t_it_j)^2\,d^st.
$$
Since $B(t)\le1/(1-t)$, the weight after $t_i^{m-2s}$
is at most $1-t_i^2$. Dropping factors bounded by one gives
$$
 0< D_s/L^{2s}
 \le\det_{0\le i,j<s}\frac1{m-2s+i+j+1}
 \le\prod_{i=0}^{s-1}\frac1{(2i+1)\binom{2i}i^2}.
$$
The last inequality drops the remaining powers $t_i^{m-2s}$ in
the integral; the product is the ordinary Hilbert determinant by the
Cauchy formula. Its logarithm is $-s^2\log4+O(s\log(s+1))$.

For completeness there is a comparable reciprocal bound. With
$\ell=m-s<r$ and $s>r$,
$$
 |D_s|\le L^{2s}(1+H_n)^{2m}K_\ell,\quad K_0=1,\qquad
 K_\ell=\frac{64^\ell\ell^\ell16^{\ell-1}}
 {\ell!\,4^{\max(\ell-2,0)^2}}\quad(\ell\ge1).
$$
Indeed Section 3 gives
$$
 b'+\sum_j\frac{c'_j}{\eta_j^2-1}
 =\frac{\widetilde V(1)-\widetilde V(-1)}2\le8,
$$
because $\widetilde W$ matches $W>1/16$ there.
Write $\eta_j=t_j+t_j^{-1}$, $0<|t_j|<1$. At most one $t_j$ is
negative. Each Gram weight is
$$
 \frac{c'_j}{C(\eta_j)}
  =\frac{c'_j}{\eta_j^2}t_j^{m-2}(1+t_j^2)^2
     \frac{1-t_j}{1-t_j^n}
 \le 8\,\frac{c'_j}{\eta_j^2}t_j^{m-2}.
$$
Thus the total mass before the powers of $t_j$ is bounded by $64$.
In Cauchy–Binet the powers left are $t_j^{m-2\ell}\le1$.
For $k$ positive samples the squared Vandermonde is at most
$k^k4^{-(k-1)^2}$ for $k\ge1$: use Hadamard with constant column one
and the monic shifted Chebyshev polynomials
$2^{1-2i}T_i(2t-1)$ for $1\le i<k$, where $T_i(\cos x)=\cos(ix)$.
The other factors $(1-t_i t_j)^2$ for positive samples are at most
one. A single negative sample costs at most $16$ per cross interaction
$(t_i-t_j)^2(1-t_it_j)^2$. This gives $K_\ell$ upon expanding over
ordered samples and dividing by $\ell!$ (the empty positive
Vandermonde equals one).

In particular, with $c_s=\min(s,m-s)$, uniformly over the chain
$$
 \log(|D_s|/M^{c_s})\le (2s-c_s/2)n-c_s^2\log4+o(n^2)
$$
by the prime number theorem $\log L=n+o(n)$, $\log M=n/2+o(n)$.
At $s=r$ this is $(3/8-\log2/8+o(1))n^2$.
The first-band and second-band primes are disjoint, and neither meets
$p>n$, so the divisibility in Section 1 follows from Sections 4–5.

To check the further middle-size saving explicitly, for
$D=n-2p$ and $s=r$, $2r=(n-1)/2$ implies
$$
 b_{r,p}=\left\lfloor\frac{1+\operatorname{dist}(n,2D\mathbf Z)}4\right\rfloor.
$$
In fact $n=2hD+2R+1$, so the two candidate distances are $2R+1$ and
$2D-2R-1$. By the prime number theorem and Riemann approximation,
$$
 \begin{aligned}
 \lim_{n\to\infty}\frac1{n^2}\sum_{p\in\mathcal B} b_{r,p}\log p
 &=\frac14\int_{1/3}^{1/2}\operatorname{dist}(1,2(1-2x)\mathbf Z)\,dx\\
 &=\frac1{16}\int_{3/2}^\infty\frac{\|y\|}{y^3}\,dy\\
 &=\frac1{32}\sum_{k=2}^\infty\frac1k
    \left(\frac1{(2k-1)^2}+\frac1{(2k+1)^2}\right)
 =\frac{13}{144}-\frac{\log2}{8}.
 \end{aligned}
$$
Here $\|y\|$ is distance to the nearest integer and
$y=1/(2(1-2x))$. The integrand on the first line extends continuously
by zero at $x=1/2$; rounding costs $O(\sum_{p<n}\log p)=O(n)$.
Integrate over $[k-1/2,k+1/2]$ to get the series. For the last equality
use partial fractions: after extracting $1/16$ the summand becomes
$1/k-1/(2k-1)-1/(2k+1)+1/(2k-1)^2-1/(2k+1)^2$.
From $k=1$ this sums to $2-2\log2$, and the omitted first term is $5/9$.
Subtracting the saving leaves $41/144$, as claimed.

## 9. Exact controls and open obligation

Run from the repository root, Python 3.12.16, standard library only:

~~~sh
python3 Yamamura/Research/check_harmonic_loewner.py
~~~

For $n=5,9,\ldots,81$ this checks 400 integral moments against integer
remainders and 440 signed determinants against bounds and divisibilities.
The last determinant is independently computed by multiplication by $A$
in the ordinary degree-$(n-1)$ quotient. For the moment check one may
integrate a monomial times $1+tB(t)$ exactly: for $1\le a<n$,
$$
 \int_0^1 t^{a-1}(1+tB(t))\,dt
 = (1+H_a)/a-(H_n-H_a)/(n-a),
$$
by the geometric series and telescoping. The script checks 2,800
first-band and 436 second-band ranks (313 positive second-band
coranks, 53 cases $R=0$ and 70 cases $R=D-1$), and 52 full-corank
first digits. Seven tested positive second-band coranks are strict
lower bounds rather than exact valuations.

For every split prime $n<p\le10000$ in this grid (1,295 pairs), the
script lifts the roots to precision $v_p(D_m)+1$, computes 15,470
inverse-pair depths, checks 16,765 ordinates and 2,608 forced vertex
equalities. Five ordinates are strictly high at ties. At $(n,p)=(61,733)$
the two positive inverse-pair depths are $1,1$. The script also checks the
three rational identities of Section 6 and both second digits in Section 7.
These are arithmetic controls, not a Lean verification or a claim
about all primes by computation.

The unresolved step is to force an odd valuation of the full product
for **every** residual degree, or find a different square-class
obstruction. The determinant bound can only charge depths above
the threshold in Section 4. Neither a nonzero real minor nor exact
rank loss below the degree prevents all the supported primes above
the degree from having one even-depth pair or two depth-one pairs.
Dividing out the forced factors improves the size bound, not this parity step.
