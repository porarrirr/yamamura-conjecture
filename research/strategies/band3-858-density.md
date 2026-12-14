# Complementary 858 sign: a fixed-field source of third-band witnesses

Refs [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870),
[#871](https://github.com/porarrirr/yamamura-conjecture/issues/871),
[#215](https://github.com/porarrirr/yamamura-conjecture/pull/215),
[#643](https://github.com/porarrirr/yamamura-conjecture/pull/643),
and [the actual third-band reduction](band3-inert-window.md).
The sign exclusion below is formalized. The fixed-field construction and
its asymptotic count are **paper arguments only**. They use neither GRH
nor abc. They do not produce a prime for an arbitrary prescribed root.

## The Lean result, valid at all third-band heights

For $p>13$ prime, $n=2j+1$ and $3^n=1\bmod p$, put
$u=3^{j+1}$ and $T_n=11(4u+3)$ in $\mathbf F_p$.
Write $R_n=\operatorname{Res}(G_n,2X^2+3X+6)$. Then
$$
 R_n=0\bmod p\quad\Longrightarrow\quad
 T_n=858y^2\quad\text{for some }y\ne0.
$$
Indeed $u^2=3$, $u^n=1$, and $v=u^{j+1}$ satisfies $v^2=u$.
Scale the Lucas trace by $s=-2u$ and put $t=3/(2u)$, so that
$s^2=12$, $st=-3$. The normalized trace $C_i$ satisfies
$C_0=2,C_1=t,C_{i+2}=tC_{i+1}-C_i$. From
$11R_n=6^n+2^n-s^n C_n=2^n(2+C_n)$ a zero gives $C_n=-2$.
The chord identity gives $4=(2-t)S_j^2$. Also
$$
 T_n(2-t)=\frac{11(4u+3)(4u-3)}{2u}
 =\frac{11(16u^2-9)}{2u}=\frac{858}{4u}.
$$
Hence $y=S_j/(4v)$ works.

`Yamamura/Research/Band3Norm858.lean` proves this as
`third_zero_858` and `third_zero_858_iff`.
In particular if $n=m^2$ is odd, $3p^e\le n<4p^e$ with $e\ge1$,
$T_n$ is a nonresidue and 858 is a square, then $R_n$ cannot vanish.
The norm test and the integral resultant bridge give an actual negative
sign, nonsquare discriminant and (for $m\ge3$) the full symmetric group.
No split type and no coprimality between $m$ and $p$ are required.
`third_norm_858_multiple` allows the two norm tests $3^d=1$ and
$T_d$ nonresidue at any divisor $d\mid n$ since $n/d$ is odd.

## A single fixed Frobenius class (paper)

Let
$$
 a=\sqrt3,\quad b=\sqrt{13},\quad
 w^2=11(4+a),\quad w'=11b/w,\quad
 K=\mathbf Q(a,b,w),\quad B=\mathbf Q(i,\sqrt{22}),\quad
 M=\mathbf Q(\zeta_5,\sqrt[5]{3}).
$$
The factor 11 **inside** $w^2$ is important: $\chi_p(22)=1$ alone
does not imply $\chi_p(11)=1$.

1. Over $F=\mathbf Q(a)$ the norms of $11(4+a)$ and $11(4+a)/13$
   are $11^2\cdot13$ and $11^2/13$, both nonsquares. Thus neither
   is a square in $F$. Squaring $x+yb$ for $x,y\in F$ shows $11(4+a)$
   is not a square in $F(b)$ either. Hence $[K:\mathbf Q]=8$.
   Since $(w')^2=11(4-a)$, $K$ is the splitting field of
   $(X^2-44)^2-363$; indeed $a=w^2/11-4$ and $b=ww'/11$.
   The map $z$ negating $w,w'$ and fixing $a,b$ is central: it generates
   the normal order-two kernel of restriction to $F(b)$. It is also a
   commutator. The automorphisms interchanging $w,w'$ and fixing $w$
   while negating $w'$ have commutator $z$; they lift respectively the
   changes of sign of $a$ and $b$ in the displayed presentation.
   Thus every quadratic subfield is in $F(b)$, with squareclasses
   $3,13,39$.
2. The quadratic subfields of $B$ have squareclasses $-1,22,-22$.
   The intersection $B\cap K$ is therefore trivial, giving degree 32
   and a direct product for $KB$. Its quadratic subfields have classes
   spanned by $3,13,-1,22$ (a character to $\{\pm1\}$ is the product
   of the restrictions to the factors). In particular $\sqrt5\notin KB$.
3. Eisenstein at 3 gives degree 5 for $\sqrt[5]{3}$, coprime to the
   cyclotomic degree 4, so $M$ is Galois of degree 20. Its subgroup
   fixing $\mathbf Q(\zeta_5)$ has order 5. The Galois intersection
   $M\cap KB$ has degree dividing 4, so this order-five subgroup acts
   trivially on it. Any nontrivial subfield of the cyclic quartic
   $\mathbf Q(\zeta_5)$ contains $\sqrt5$. Thus $M\cap KB=\mathbf Q$.

It follows that $KBM$ is Galois of degree $640$ and its group is the
direct product of the three groups. In particular the central element
$$
 \sigma=(z,\ \text{complex conjugation on }B,\ 1_M)
$$
exists and its conjugacy class has size one. For every unramified
$p>13$ with this Frobenius, $p\equiv3\bmod4$, $3,13,22$ are squares
modulo $p$, and **both** $11(4\pm\sqrt3)$ are nonsquares: reduce
$w^p=-w,(w')^p=-w'$ at a prime above $p$. The identity on $M$ gives
$p\equiv1\bmod5$ and 3 a fifth power. In the cyclic group
$\mathbf F_p^\times$ being both a square and a fifth power implies
being a tenth power. Therefore
$$
 d=(p-1)/10\ \text{is odd},\qquad 3^d=1\bmod p.
$$
Now $u=3^{(d+1)/2}$ has $u^2=3$ and odd order, so
$T_d=11u(4+u)$ is a nonresidue. Moreover $858=3\cdot13\cdot22$
is a square. These are exactly the inputs to the multiple-index rule.

## Roots in every sufficiently large strict-Q3 block (paper)

Take $m=19d$; it is odd, $d\mid m^2$, and
$\sqrt3 < m/p=(19/10)(1-1/p)<2$ for $p>13$.
Thus this family uses **exponent two**, not exponent one.
By the ordinary fixed-field
[Chebotarev asymptotic, Thorner–Zaman §1.1](https://arxiv.org/pdf/1803.02823#page=1),
the primes of this class have counting function
$\pi_\sigma(x)\sim\operatorname{Li}(x)/640$.
This is a relative density among primes, not a positive density of roots
among all integers.

Let $X=2^{j/2}$, $A=(10/19)\sqrt{3/2}$ and $B_0=(10/19)\sqrt{7/4}$.
Strict Q3 at level $j$ corresponds to
$1+AX<p<1+B_0X$ (endpoint equality is impossible for large $j$
since $m^2$ is odd). The endpoints have a fixed positive relative gap.
Subtracting the two fixed-field asymptotics gives
$$
 \#\{p\text{ in this class and interval}\}
 \sim \frac{(B_0-A)X}{640\log X}.
$$
Distinct selected primes give distinct roots. This constructs many
actual third-band witnesses in each sufficiently large block but does
not claim that these roots are residual or that they exhaust the block.

## Replay

```sh
python3 Yamamura/Research/check_band3_858.py
lake build Yamamura.Research.Band3Norm858
lake env leanchecker --verbose Yamamura.Research.Band3Norm858
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

With Python 3.12.16 (standard library) exhaustive sieving at
$13<p<10^6$ gives **124** primes satisfying the listed congruence
and character tests, **41** giving strict Q3. The actual $R_n$ is checked
by independent binary powering in the quadratic algebra, not inferred
from a comparison of the two signs. At $(m,p,e)=(524385,541,4)$
the two signs are both negative and $R_n$ vanishes. At
$(1289,525913,1)$ the two signs are also both negative but $R_n$
is a nonresidue. These distinguish necessity from sufficiency.
The finite computations do not prove the density statement.
