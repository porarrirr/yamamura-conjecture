# Fourth powers and the distribution of half-depths in odd square degrees

Mathematical proof candidate for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The [mod-8 theorem](../../Yamamura/Research/DyadicDiscriminantMod8.lean)
leaves the third dyadic quarter. Here one more digit forces two nontrivial
fourth-power tests in its lower half, without hypotheses on the locations
of the contacts. This complements the high-row case of
[#910](https://github.com/porarrirr/yamamura-conjecture/pull/910).
There is an extension to higher digits in §4. Only the quantitative
estimate in §3 assumes GRH.

## 1. The sixteenth residue

Let $m\ge3$ be odd, $n=m^2$, $k=\lfloor\log_2 n\rfloor$, $M=2^k$.
Assume $3M/2<n<7M/4$. Thus $n\ge25$, $k\ge4$. Write
$$
 L=\mathrm{lcm}(1,\ldots,n),\quad A=L F_n,\quad
 R_d=\mathrm{Res}(\Phi_d,A),\quad
 W=\prod_{d\mid n,\ d>1}R_d=\prod_{x^n=1,\ x\ne1} A(x).
$$
All resultants in this product are positive, by separability and conjugate
pairing. The [conductor identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
identifies the squareclass of $W$ with that of the discriminant. We have
$$
 W\equiv
 \begin{cases}
 9\pmod {16} & 12M/8<n<13M/8,\\
 1\pmod {16} & 13M/8<n<14M/8.
 \end{cases}                                                     \tag{1}
$$

Indeed put $y=x^{M/8}$, permuting the roots, and $b=\lfloor8n/M\rfloor$.
Modulo 16 the unit $M x^{-M} F_n(x)$ agrees with
$$
 V(y)=1+2(y^{-4}+y^4/3)+4(y^{-6}+y^{-2}/3+y^2/5)
   +8(y^{-7}+y^{-5}+y^{-3}+y^{-1}+y+y^3+\mathbf1_{b=13}y^5).
$$
The term $M$ from the constant coefficient vanishes. The scalar
$(L/M)^{n-1}$ is 1 modulo 16, and the roots in inverse pairs multiply to 1.
Use this displayed Laurent polynomial with its exact rational coefficients,
and let $P(y)=V(y)V(y^{-1})-1$. Its coefficients are all divisible by 4
in $\mathbb Z_{(2)}$. Its constant coefficient $c$ satisfies
$c\equiv 4+4/9+3\cdot16\equiv24\pmod{32}$. All its nonconstant frequencies
have absolute value less than $n$. Hence
$$
 W\equiv1+\sum_{\{y,y^{-1}\},\ y\ne1}P(y)
      =1+\frac{nc-P(1)}2\pmod{16}.
$$
The equality uses the exact sum over all roots before division.
$V(1)\equiv13,5\pmod{16}$ for $b=12,13$ respectively.
Thus $P(1)\equiv8,24\pmod{32}$, proving (1).

For use with separate conductors, write $\epsilon_d=0$ if $3\nmid d$,
and $\epsilon_d=\mu(d/3)\bmod2$ otherwise. Then
$$
 R_d\equiv 1+4\epsilon_d \pmod8.                                  \tag{2}
$$
In fact with $z=x^{M/4}$ the inverse pair is
$1+4(z^3+z^{-3}+z^4+z^{-4})\pmod8$, as in the
[dyadic pair calculation](fixed-prime-pair-removal.md) and
[#935](https://github.com/porarrirr/yamamura-conjecture/pull/935).
The scalar has even exponent. The sum of the pair digits is the sum of
two Ramanujan sums $c_d(3)+c_d(4)$, which equals
$2\mu(d)+3\mathbf1_{3\mid d}\mu(d/3)$ by Möbius inversion
(with the second term omitted unless $3\mid d$).

## 2. A family of forced prime supports

Suppose $12M/8<n<13M/8$ and $W=T^2$ with $T>0$. An odd integer is
$3$ or $5\pmod8$ precisely when its square is $9\pmod{16}$.
For every subset $J$ of the conductors in $W$ satisfying
$\sum_{d\in J}\epsilon_d=0\pmod2$, let
$$
 H_J=\prod_{d\in J} R_d,\qquad D_J=\operatorname{sf}(T H_J)
$$
where $\operatorname{sf}$ denotes positive squarefree part. Then
$$
 \left(\frac{2}{D_J}\right)=-1,\qquad
 D_J=\prod_{p:\;v_p(W)/2+\sum_{d\in J}v_p(R_d)\ {\rm odd}}p .     \tag{3}
$$
In particular **each** $D_J>1$. This follows directly from (1)–(2)
and the supplementary law for 2. Equivalently no $W H_J^2$ is a fourth power.

Here is the simultaneous constraint. Use the binary mask space
$V=\{j:\sum_d\epsilon_d j_d=0\}$ and define
$r_p(j)=\sum_d j_d v_p(R_d)\bmod2$ on $V$.
For **any** finite set of primes whose $r_p$ are linearly independent
in $V^*$, solve $r_p(j)=v_p(W)/2\bmod2$ simultaneously on that set.
The resulting $D_J$ avoids all these primes and still has a prime
$3$ or $5\pmod8$. Section 3 gives a quantitative lower bound on the
logarithmic mass outside the set. For $3\nmid m$ all masks are allowed.

For a prime $m=q\ge5$ write $R=R_q$, $S=R_{q^2}$.
The two supports $D_+=\operatorname{sf}(T)$ and
$D_-=\operatorname{sf}(TS)$ are precisely the primes with
$v_p(R)+v_p(S)\equiv2\pmod4$ and
$v_p(R)-v_p(S)\equiv2\pmod4$ respectively.
Every common odd contact occurs in exactly one support, so the other
support avoids it. This also works when both layers are individually
squares, in which case the supports coincide and there is no common odd
contact. No restriction on the order of 2 or 3 modulo $q$, the CM row
order or the number of contacts at a prime is needed.

## 3. Size of these supports under Dirichlet GRH

Let $a\ge1$, $2^{a+1}\mid n-1$, $W=U^{2^a}$ with $U$ a positive
integer, and $D=\operatorname{sf}(U H_J)>1$. Here $J$ is arbitrary.
At an odd prime $p$ with $n/2<p^j<n$ the reduction of $A$ is
$C X^{p^j}$, $C=L/p^j$ a unit. Since $\Phi_d(0)=1$ and $\varphi(d)$
is even, $R_d\equiv C^{\varphi(d)}\pmod p$ for all $d>1$, even if
$p\mid d$. Therefore $U/C^{(n-1)/2^a}$ reduces to a $2^a$-th root
of unity. If $p\equiv1\pmod {2^{a+1}}$, this root and the power of
$C$ are squares, and $(D/p)=1$.

Under RH and Dirichlet GRH, this implies
$$
 \log D\ \ge\ \frac{m}{5\cdot2^{1/4}\,2^a}
                -2(a+1)\log2-\frac95 .                            \tag{4}
$$
In particular §2 applies with $a=1$ to every allowed mask.

For detail, use the smoothed explicit formula as in
[#910, §4](https://github.com/porarrirr/yamamura-conjecture/blob/087e056cedcc9b04fda250dfd45309be06b36924/research/strategies/cm-fourth-depth.md)
and [Grenié–Molteni, §2](https://arxiv.org/abs/1312.4463).
Set $K=\mathbb Q(\zeta_{2^{a+1}})$, $N=2^a$ and $B=K(\sqrt D)$.
Since $D$ is odd squarefree and $>1$, the quadratic field ramifies at
an odd prime, so $[B:\mathbb Q]=2N$. Both fields are abelian. Put
$x=n/\sqrt2$, $h=\log2/4$,
$$
 w(u)=(u/x)^{-1/2}(2h-|\log(u/x)|)_+/(4h^2),\qquad
 F(s)=\left(\frac{\sinh(h(s-1/2))}{h(s-1/2)}\right)^2 .
$$
The Mellin transform is $x^sF(s)$, with $F(1)\ge1$ and $0\le w\le4$.
In the weighted prime power sum for $2\psi_K-\psi_B$ all odd terms
vanish. Indeed primes in the band by a power are units for $D$.
If $p^j\equiv1\bmod2^{a+1}$, then $j$ is even or
$p\equiv1\bmod2^{a+1}$, so $(D/p)^j=1$. If the congruence fails
both coefficients vanish. The possible power of 2 costs at most
$8N\log2$, by expanding the Dirichlet factors.

The logarithmic derivatives give a pole term $xF(1)$. The $N$
common Dirichlet factors enter with coefficient $+1$, the other $N$
with $-1$. The trivial zeros contribute at most $4N$ since for each
factor $\sum_{j\ge0} x^{-j}F(-j)\le 2^{1/4}/(1-2/n)<2$.
On GRH the remaining sum is bounded by
$\sqrt x\sum_{\rho_B} F(\rho_B)$ with $\rho_B=1/2+i\gamma$.
The inequality $\operatorname{sinc}^2(u)\le3/(3+u^2)$ follows from
Euler's sine product for $|u|<\pi$ and the trivial bound otherwise.
As $10h>\sqrt3$, the completed entire zeta function gives
$$
 \sum_{\rho_B}F(\rho_B)
 \le\sum_{\rho_B}\frac{100}{100+\gamma^2}
 =10\frac{\xi'_B}{\xi_B}(10.5)
 \le 5\log\Delta_B+2.1+5.2N .
$$
The equality pairs zeros about the central line. In the last bound
$B$ is totally imaginary, $\Gamma'/\Gamma(10.5)\le\log10.5$
and $\zeta'_B/\zeta_B(10.5)\le0$.
Since $n\ge25$ and $N\ge2$ we get
$\sqrt x\le5\log\Delta_B+9N$, where $\Delta_B$ is the absolute
discriminant. Among its $2N$ characters exactly $N$ use the
quadratic twist, and their conductors divide $2^{a+1}D$. The
conductor-discriminant formula gives
$\log\Delta_B\le2N(a+1)\log2+N\log D$, proving (4).

## 4. One remaining binary prefix at each precision

Let $t=v_2(n-1)$ and $2\le r\le\min(t+1,k-1)$. There is a sequence
of integers $b_2=6$, $b_{r+1}\in\{2b_r,2b_r+1\}$ independent of $m$
such that
$$
 W\equiv1\pmod{2^{r+1}}
 \quad\Longleftrightarrow\quad
 \left\lfloor 2^r n/M\right\rfloor=b_r .                           \tag{5}
$$
For example $b_r=13\cdot2^{r-3}$ for $3\le r\le12$,
but $b_{13}=13313$.

To prove this put $b=\lfloor 2^r n/M\rfloor$, $y=x^{M/2^r}$,
$$
 V_{r,b}(Y)=\sum_{i=1}^b \frac{2^r}{i}Y^{i-2^r},
 \qquad C_{r,b}=[Y^0]\log V_{r,b}(Y),\qquad
 E_{r,b}=C_{r,b}-\log V_{r,b}(1).
$$
The logarithm is the convergent 2-adic series on $1+2\mathbb Z_2$,
also used coefficientwise on $1+2\mathbb Z_2[Y,Y^{-1}]$ and in
the ring of integers of the local cyclotomic field. The term at $i=2^r$
is 1, and all other coefficients are even. Writing $U=V_{r,b}-1$,
we have $C_{r,b}\in4\mathbb Z_2$. The linear term has no constant
coefficient, the constant coefficient of $U^2$ counts opposite
frequencies twice, and $j-v_2(j)\ge2$ for $j\ge3$.

We claim
$$
 \log W\equiv nC_{r,b}-\log V_{r,b}(1)
          \equiv E_{r,b}\pmod{2^{r+1}} .                           \tag{6}
$$
Indeed $M x^{-M}F_n(x)\equiv V_{r,b}(y)\bmod 2^{r+1}$ because $k>r$.
The roots multiply to 1 and $(L/M)^{n-1}\equiv1\bmod2^{t+2}$
by squaring odd units. The second congruence uses $t+2\ge r+1$.

For the first congruence in (6), we must rule out contributions to
the sum over all $n$-th roots from nonzero multiples of $n$ in the
logarithm. Consider a monomial in $U^j/j$ and write $d_i\ge1$ for
the valuations of its $j$ numerator factors, $d=\max_i d_i\le r$.
If it contributes modulo $2^{r+1}$, then
$d+j-1\le\sum_i d_i\le r+v_2(j)$. Its frequency has absolute
value $<j2^r$ and is divisible by $2^{r-d}$. A nonzero multiple of
the odd number $n$ with this divisibility has absolute value at least
$$
 n2^{r-d}\ \ge\ 3\cdot 2^r\cdot2^{j-1-v_2(j)}
        \ \ge\ j2^r ,
$$
since $k\ge r+1$, $2^{v_2(j)}\le j$ and $3\cdot2^{j-1}\ge j^2$.
This proves the claim by summing over all roots and removing $y=1$.

At $r=2$, $E_{2,6}\equiv0\pmod8$, for example by (1) and (6)
at $n=25$. When lifting a prefix $b$ to $2b$ or $2b+1$, the even
indices in $V_{r+1}$ give exactly $V_{r,b}(Y^2)$. All odd-index
coefficients are multiples of $2^{r+1}$. Thus both new $E$ values
reduce to the old one modulo $2^{r+1}$. The two lifts differ by
$2^{r+1}$ modulo $2^{r+2}$, because the extra odd-index term
changes the logarithm by $2^{r+1}$ times a single nonconstant
monomial at this precision. Exactly one child of a zero prefix
lifts to zero at the next precision. Finally $W\equiv1\pmod4$,
so $v_2(\log W)=v_2(W-1)$, proving (5).

If the prefix differs from $b_r$ and $W$ is a square, write
$W=U^{2^a}$ with $a$ maximal and $U$ a positive integer. This is
possible since $W\ne1$. An odd $2^a$-th power is $1\bmod 2^{a+2}$,
so $1\le a\le r-2$ and $2^{a+1}\mid n-1$. Then
$D=\operatorname{sf}(U)>1$ satisfies (4) under the indicated GRH.
When $a=r-2$, $U\equiv3$ or $5\pmod8$ by repeated squaring,
and the entire family (3) works with $v_p(W)/2^a$ in place of
$v_p(W)/2$ and $U$ in place of $T$. For the upper half of the third
quarter the first new example is $27M/16<n<28M/16$, $k\ge5$.
There $W\equiv17\pmod{32}$, so even a fourth power must have a
nontrivial fourth-root squareclass.

## 5. Checks and limitation

Run `python3 Yamamura/Research/check_dyadic_depth.py` with Python
3.12.16, standard library. The script evaluates both children at
each step through $r=13$. Terms with $j>2r$ in the logarithm
vanish at the required precision since $j-v_2(j)\ge j/2$.
Separately, for each odd $3\le m\le51$ in the third quarter, it
uses the actual cleared coefficients to compute the determinant of
multiplication on each ring $(\mathbb Z/2^{r+1})[X]/(X^d-1)$,
$d\mid n$, with $r=\min(13,t+1,k-1)$. A cyclic shift makes the
matrix the identity modulo 2, so ordinary elimination has unit
pivots. Dividing by the products at proper divisors gives every
$R_d$. The checks cover (1), (2) and every eligible precision in
(5) up to 13 for these roots.

| $m$ | $W$ residue | modulus | conductors $d>1$ |
|---:|---:|---:|---:|
| 5 | 9 | 16 | 2 |
| 7 | 25 | 32 | 2 |
| 21 | 17 | 32 | 8 |
| 29 | 1 | 32 | 2 |
| 41 | 1 | 64 | 2 |

The first unresolved step even for (1)'s lower half is to exclude the
simultaneous supports in (3) for the actual harmonic coefficients of
each residual root. A prime with $v_p(W)=2\bmod4$ has **even**
valuation. This argument does not imply that $W$ is nonsquare, and
(5) has a precision limit depending on $n$. The proofs and computations
here are independent of the selected route and have no Lean dependency
on the referenced open PRs.
