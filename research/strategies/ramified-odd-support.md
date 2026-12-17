# Which ramified layers can actually carry odd valuations?

Mathematical research for [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The statements below concern the polynomial with constant term 1. The local
calculation gives a smaller necessary condition for cancellation and also
produces families where cancellation provably fails.

Let $m\ge3$ be odd, $n=m^2$, $L=\mathrm{lcm}(1,\ldots,n)$,
$H_n(X)=\sum_{i=1}^n X^i/i$, $F_n=1+H_n$, $A=LF_n$ and
$G=(X^n-1)/(X-1)$. For $d\mid n$, $d>1$, let
$$
 R_d=\mathrm{Res}(\Phi_d,A),\qquad W=\prod_d R_d.
$$
Each norm is odd by the monomial at 2 and positive by complex conjugation.
An odd valuation of $W$ suffices for the symmetric group by
[the conductor theorem](../../Yamamura/Research/TruncatedLogConductorProduct.lean)
and [the Galois criterion](../../Yamamura/Research/OddSquareGalois.lean).
Call $(d,P)$ an odd contact if $v_P(A(\zeta_d))$ is odd, using integral
normalization at a finite prime of $\mathbb Q(\zeta_d)$. Its residue
degree is $f_P$. Define
$$
 a_p=\sum_{(d,P)\ {\rm odd},\,P\mid p} f_P,\qquad
 B=\prod_p p^{\lfloor a_p/2\rfloor}.
$$

* §§1–3 give an explicit criterion for excluding entire ramified layers
  from $a_p$. When all layers pass, a necessary condition for square $W$
  in the third quarter is $B\ge\prod_{1<r\mid\mathrm{rad}(m)}(2r-1)$.
  The general case has a correction with exponent at most two per
  exceptional prime and radical. The prime 3 never needs correction.
* §4 gives $v_p(W)=p^{v_p(n)}$ in specific base-31 and base-37 intervals
  without an upper bound on $v_p(n)$. §5 simultaneously forces this for
  29 distinct ramified primes with no second-band prime up to any
  prescribed finite cutoff. These are pointwise witnesses on stated
  families. There is no assumption that the full residual set is nonempty.

## 1. Test at the cofactor

Fix $p\mid m$, write $k=v_p(n)\ge2$, $N=n/p^k$,
$E=\lfloor\log_p N\rfloor$, $e=E+k$ and $U=p^e F_n$.
The global multiplier $L/p^e$ is a local unit. Let $z^N=1$ in an
unramified extension, $h=\mathrm{ord}(z)$, and normalize $v(p)=1$.
A Frobenius orbit is called deep here exactly when
$$
                   v(U(z))>E+1+[h>1].                              \tag{1}
$$
This definition concerns the first possible change of the leading term
at *any* ramified level. It is decided by the following two congruences.
The inverse in $y^{1/p}$ is the inverse of the $p$-power map on $N$-th
roots of unity. Put $y=z^{p^k}$.

$$
\begin{aligned}
 U(1)&\equiv p^E H_N(1) &&\pmod {p^{E+2}},\\
 U(z)&\equiv p^E\left(p^k+H_N(y)+
       \frac{p^2 N}{1-y}\sum_{s=1}^{p-1}\frac{(y^{1/p})^s}{s^2}\right)
       &&\pmod {p^{E+3}}\qquad (z\ne1).
\end{aligned}                                                       \tag{2}
$$
Here $H_N$ with denominators divisible by $p$ is always scaled before
reduction. For fixed $N$, the tests are independent of the even height
$k\ge4$ up to Frobenius. At $k=2$ the displayed constant must be kept.

**Proof.** The terms with $p^k\mid i$ give $p^E H_N(y)$. In the
remaining terms group $i=t+jp^k$, $0<t<p^k$, $0\le j<N$.
Put $t=p^\ell s$ with $p\nmid s$, $b=p^{k-\ell}$. The contribution
is $p^E z^t$ times
$$
                       b\sum_{j=0}^{N-1}\frac{y^j}{s+bj}.
$$
For $y\ne1$, multiplying the last expression by $1-y$ gives exactly
$$
       \frac{b^2 N}{s^2}+
       \frac{b^3(1-y)}{s^2}\sum_{j=0}^{N-1}\frac{j^2 y^j}{s+bj}.     \tag{3}
$$
Use $\sum y^j=0$, $(1-y)\sum j y^j=-N$ and the expansion of
$1/(s+bj)$ with the quadratic remainder retained. The identity is
`row_identity` in [Lean](../../Yamamura/Research/RamifiedOddSupport.lean)
over a commutative ring. Only $\ell=k-1$ contributes modulo $p^{E+3}$.
Here $s$ runs from 1 to $p-1$. At 1 the only possible extra term
modulo $p^{E+2}$ is $p^{E+1}N\sum_{s=1}^{p-1}1/s$, which vanishes.
This proves (2).

For any primitive $p^i$-th root $\xi$ with $1\le i\le k$, passage
from $z$ to $z\xi$ multiplies each of those remaining rows by $\xi^t$.
At $z\ne1$ each row has valuation at least $E+2$ by (3).
At 1 it has valuation at least $E+1$. Since $\xi^t-1$ has positive
valuation whenever nonzero,
$$
              v(U(z\xi)-U(z))>E+1+[h>1].
$$
Consequently outside (1) the ratio $A(z\xi)/A(z)$ lies in $1+\mathfrak m$
and is a local square by Hensel. In integral normalization the valuation
at height $i$ is $\varphi(p^i)v(U(z))$, always even. This argument
applies also to a contact of positive depth at the tame level.

For later use, if the orbit at 1 **is** deep, the top level has odd
integral valuation. In fact for $\xi$ primitive of order $p^k$ put
$\pi=\xi^{p^{k-1}}-1$. In the difference at 1 all terms with
$\ell<k-1$ vanish after division by $p^{E+1}\pi$ and reduction,
since $v(\pi)=1/(p-1)<1$. Each $s$ with $\ell=k-1$ contributes $N$
as $(\xi^{p^{k-1}s}-1)/\pi$ reduces to $s$. The total $(p-1)N$ is a
unit. Thus the top integral valuation is
$\varphi(p^k)(E+1)+p^{k-1}$.

These local thresholds agree with
[#384](https://github.com/porarrirr/yamamura-conjecture/blob/81ed6a3c4ddc61ca39f72954255d22c63eacc3e2/research/strategies/ramified-fiber-depth-parity.md)
and [#396](https://github.com/porarrirr/yamamura-conjecture/blob/83d63c10ad1a150de76e7cc1458219950bcbab12/research/strategies/ramified-third-digit-squareclass.md).
We use only the uniform square-ratio range and the identity case.
Formula (2) lets one check that range without forming the high layers.

### The prime 3

For $p=3$ the reduction is a unit times $X^{3^e}$ or
$X^{3^e}(1-X^{3^e})$. Only 1 can be a zero. The elementary harmonic
tree of [#12](https://github.com/porarrirr/yamamura-conjecture/blob/4cc5a282cfe954c6d1e7aecd994b51cdff9872d2/research/strategies/singular_cyclotomic_valuations.md)
gives $v_3(H_N(1))\le1$. Indeed a nonpositive valuation at $j$ forces a
negative one at $3j,3j+1,3j+2$ by separating multiples of 3.
Exact valuations at $1,2,6,7,8,21,22,23,66,67,68$ are respectively
$0,1,0,1,0,0,1,0,0,0,0$. Thus (2) excludes (1) and $a_3=0$.
For $3\nmid m$ the same reduction shows $3\nmid W$.

## 2. A bound using odd places, with a correction for deep orbits

In this section assume $3M/2<n<7M/4$ with $M$ the largest power of
two below $n$. Group the conductors into $\mathcal D_r$ with common
radical $r>1$. Assign each deep orbit of §1 to the unique radical
$r=p\,\mathrm{rad}(h)$ of its **ramified** layers. Put
$$
 \gamma_{p,r}=
 \begin{cases}
  0 &\text{if there is no such orbit},\\
  1 &\text{if there are such orbits and all have degree one},\\
  2 &\text{otherwise}.
 \end{cases}
 \quad
 D_r=\prod_{p:\gamma_{p,r}>0}p,\quad b_r=r/D_r,\quad
 Q_r=\prod_p p^{\gamma_{p,r}} .
$$
Primes outside $m$ are assigned zero. The following inequalities use
the same $B$ for all blocks. If $W$ is square, then
$$
 \boxed{\quad B\ge\prod_r(2b_r-1),\qquad
            B\prod_r Q_r\ge\prod_r(2r-1).\quad}                     \tag{4}
$$

**Local symbols.** Fix $r$ and put $b=b_r$. If $b>1$, every odd
contact in the block lies away from primes dividing $b$ by §1.
For every $1\le a<b$ we claim
$$
    \prod_{d\in\mathcal D_r}\ \prod_{P:\,v_P(A(\zeta_d))\ {\rm odd}}
    \chi_P(1-\bar\zeta_d^{(d/b)a})=-1,                              \tag{5}
$$
where $\chi_P$ is the quadratic character of the residue field.
Unlike the unit assumption, (1) permits rational primes dividing both
the degree and the block norms.

Apply quadratic Hilbert reciprocity to $A(\zeta_d)$ and
$1-\zeta_d^{(d/b)a}$. The dyadic calculation of
[#689, §1](https://github.com/porarrirr/yamamura-conjecture/blob/9d9db3af3603a3fa27f7a629ce87507d82922b43/research/strategies/cyclotomic-uniformizer-reciprocity.md)
uses only that $w=\bar\zeta_d^{(d/b)a}$ is nontrivial. In detail the
unit pairing over an unramified dyadic field is the trace pairing of
$\lambda(u)=\overline{(u^2/\sigma(u)-1)/2}$, with $\sigma$ Frobenius.
Here $\lambda(A)=c+x^M+x^{-M}$ at $x=\bar\zeta_d$,
$c=(L/M-1)/2\bmod2$, and $\lambda(1-\zeta_d^{(d/b)a})=w/(1+w)$.
The latter adds to 1 on inversion. Summing over the primitive roots
in characteristic two gives exponent $c\varphi(d)/2+\mu(d)$ modulo 2.
Over the block this is odd because $\sum\varphi(d)=\prod_{q\mid r}
(q^{2v_q(m)}-1)$ is divisible by 8 and only $d=r$ has nonzero Möbius value.

At odd places where the second argument is a unit, the usual tame
symbol gives precisely the factors in (5). Otherwise the order of
$\zeta_d^{(d/b)a}$ is a prime $p\mid b$. For $d=h p^i$, locally
$\zeta_d=z\xi$ with tame order $h$. By §1 replace $A(z\xi)$ by $A(z)$
in the symbol. To see independence of $i$, write $A(z)=p^t u$ with $u$
a unit in the unramified field. With $\rho=1-\xi$, the residue of
$p/\rho^{\varphi(p^i)}$ is $-1$ since it is the product of the units
modulo $p^i$ reduced modulo $p$, by the cyclotomic product and Wilson's
theorem. Thus the first argument has even valuation and unit character
$\chi((-1)^t\bar u)$ independently of $i$. The second has odd valuation
$p^{i-1}$. The resulting symbol is that same character. For fixed $h$
the same set of tame orbits is present for $i=1,\ldots,2v_p(m)$ by
total ramification of the $p$-part. All these characters cancel. This
proves (5), even at nonzero shallow depths.

Let $K_r$ be the product of the residue fields of the odd contacts in
this block, of cardinality $V_r$. There is at least one contact for
$b>1$. If $b=1$ and $r$ is mixed, take the probe of order $r$ in the
same reciprocity argument. Its second argument is a unit at every odd
place by $\Phi_r(1)=1$, so the dyadic sign still forces a contact.
For $b=1$ and $r=p$, the identity orbit is deep and §1 supplies one.
In all cases $V_r>1$.

**Counting.** The block norm is 1 modulo 8. Indeed, with $y=x^{M/4}$
for a primitive $d$-th root $x$, the terms at $jM/4$, $1\le j\le6$,
give $M F_n(x)/y^4\equiv1+2(y^{-2}-y^2)+4(y^{-3}+y^{-1}+y)$ modulo 8.
Multiplying with the inverse-root expression gives
$1+4(y^3+y^{-3}+y^4+y^{-4})$. The odd scaling factor squares to 1.
Over each primary part of the block the sum of cubes and the sum of
fourth powers of the nonidentity roots are both $-1$. Thus the two
sums are equal over the block and cancel modulo 2. Removing square
factors shows $V_r\equiv1\bmod8$.

For $b>1$ the projected roots of order $b$ retain that order in every
factor. Write $u_i$ for their simultaneous $i$-th powers and $\chi$ for
the product of characters. By (5) distinct differences have sign $-1$.
Reversal gives $\chi(-1)=1$, doubling the exponent gives sign $+1$ for
sums of distinct labels, and $\chi(2)=(2/V_r)=1$ covers equal labels.
Here and below the symbol with denominator $V_r$ is Jacobi. For
$w=\pm u_i$ write $\epsilon(w)=\pm1$. Differences of distinct $w,w'$
have sign $-\epsilon(w)\epsilon(w')$. Delete 1 and send the remaining
points to $(w-1)^{-1}$, defined coordinatewise. All new differences
have sign $-1$. For a fixed multiplier $c'$ with negative sign, the
map $(u,v)\mapsto u-c'v$ on these transformed points is injective since
a collision equates two differences of opposite sign unless both vanish.
This is the finite argument of [#1035, §3](https://github.com/porarrirr/yamamura-conjecture/blob/76b1bb67084b68285f4042ca36c1b8b8fa9328af/research/strategies/odd-contact-cost.md).
In particular $V_r\ge(2b-1)^2$, also true for $b=1$.

We next have $Q_r^2 V_r\ge(2r-1)^2$. This is immediate if $D_r=1$,
if $b=1$ (then $V_r\ge9$), or if any exponent is 2 (then $Q_r\ge3D_r$).
In the remaining case $D_r>1$, $b>1$ and all exceptional orbits have
degree one. Every $p\mid D_r$ satisfies $p\ge2b+1$, since the tame
order of its exceptional orbit is a multiple of $b$. We show
$V_r>(2b-1)^2$. Two fields suffice since each contains a root of order
$b$. For one field in characteristic $p\mid D_r$, the contact must
lie over a deep orbit by §1, so the field has prime cardinality.
For one field in any other characteristic the projected order is
actually $r$ since no contact is above a prime of $b$. Its size is
at least $2r+1\ge2(2b+1)b+1$. Equality is thus impossible. But
$V_r\equiv1\bmod 8b$ and $(2b-1)^2\equiv1\bmod 8b$. The next allowed
value is $(2b+1)^2$. This proves the stronger inequality.

Finally $a_p\equiv v_p(W)\bmod 2$, so $W$ square makes
$B^2=\prod_r V_r$. Multiplication proves both bounds (4).

## 3. A computable replacement for the gcd multiplicity at every prime

Write $g_p=\deg\gcd(G,A)\bmod p$ and $C=\prod_p p^{\lfloor g_p/2\rfloor}$.
For $p\mid m$ let $F_p$ sum the degrees of the deep orbits, including
the identity if deep. Let $T_p$ be the degree of the gcd of $A$ with
$(X^N-1)/(X-1)$ modulo $p$. Put
$$
 C_*=\prod_{p\nmid m}p^{\lfloor g_p/2\rfloor}
     \prod_{p\mid m}
      p^{\lfloor (T_p+kF_p)/2\rfloor+\sum_r\gamma_{p,r}} .
$$
Then, with no square assumption,
$$
                       B\prod_r Q_r\mid C_*\mid C.                   \tag{6}
$$
In particular $C_*<\prod_r(2r-1)$ suffices for a witness under the
interval hypothesis of §2.

At $p\nmid m$ the simple roots of $G$ count all positive-depth places.
At $p\mid m$, $a_p\le T_p+kF_p$ since only deep orbits can contribute
at the $k$ positive heights. Let $D$ be the sum of the degrees of
all tame orbits of positive depth including 1 if applicable. We have
$T_p,F_p,\sum_r\gamma_{p,r}\le D$. In the original reduced gcd each
such orbit contributes at least $(p^k-1)$ times its degree. Indeed
$G$ has multiplicity $p^k-[h=1]$ and $A\bmod p$ is a polynomial in
$X^{p^e}$. Now $k+3\le p^k-1$ proves (6).
For $m=117$, $g_3=80$ but $T_3=F_3=0$. The factor $3^{40}$ is
removed entirely. No upper bound on $C_*$ for all residual roots is known.

## 4. Exact odd valuations in the sixth, seventh and ninth bands

This section and §5 do not require the dyadic interval unless specified.
Let $p$ be an odd prime, $k=v_p(n)$ possibly zero, $e=\lfloor\log_p n\rfloor
\ge2$. Write $j,b$ for the first two base-$p$ digits of $n$.
Thus $n/p^e\in[j+b/p,j+(b+1)/p)$. Assume one of these rows, with $D\mid n$.

| $p$ | $j$ | $D$ | $x$ | $[x]\bmod p^2$ | $H_j([x])/p\bmod p$ | $c$ | excluded $b$ |
|---:|---:|---:|---:|---:|---:|---:|---|
| 31 | 6 | 15 | 14 | 448 | 20 | 1 | none |
| 31 | 7 | 15 | 7 | 844 | 27 | 15 | none |
| 37 | 9 | 3 | 26 | 581 | 27 | 27 | 10 |

For **all** such heights and every $d\mid n$, $d>1$, one has
$$
 v_p(R_d)=
 \begin{cases}
 \varphi(p^i)&d=Dp^i,\ 0\le i\le k,\\
 0&\text{otherwise}.
 \end{cases}
 \qquad v_p(W)=p^k.                                                 \tag{7}
$$
If $D\nmid n$ the corresponding prime is a unit in $W$.
For example $m=465$ gives $v_{31}(W)=961$, and $m=111$ gives
$v_{37}(W)=1369$. Both are in the third quarter. The degree-nine
cofactor case of 37 is already in
[#329](https://github.com/porarrirr/yamamura-conjecture/blob/c5a14d42a8502388750f97b244a3bc07acb34ad9/research/strategies/p37-tower-discriminant.md).
The unramified rows at 31 are from
[#107](https://github.com/porarrirr/yamamura-conjecture/blob/c81ddddb425e8b03b9d6ddfb63abeb56eee0b7f2/research/strategies/p31_cubic_linear_orbits.md).
Here the cofactor is arbitrary subject to the displayed conditions.
Compare the two-digit method in [#379](https://github.com/porarrirr/yamamura-conjecture/blob/0552ed2866c0a850ca3696c50839437235241f51/research/strategies/ramified-single-coordinate-rows-47-67-73.md)
and the second-band proof in [#937](https://github.com/porarrirr/yamamura-conjecture/blob/95c46248b7889ca4651ab42fd5fa3e28496b5bb4/research/strategies/ramified-band-contact.md).

**Proof.** The nonzero roots of $H_j$ of odd order consist solely of
$x$ of order $D$. For a direct check, after removing $X$ and the leading
coefficient the three factorizations in the order of the table are
$$
\begin{aligned}
 &(X+17)(X^4+9X^3+19X^2+20X+4),\\
 &(X+24)(X^2+30X+12)(X^3+4X^2+2X+18),\\
 &(X+17)(X+23)(X+11)^2(X^4+27X^3+X^2+29X+27).
\end{aligned}
$$
The corresponding orders are $(15,76960)$, $(15,960,29790)$ and
$(36,12,3,312360)$. The double factor at 37 gives a **single** tame
root. Multiplicity in this reduction does not multiply its depth.

Modulo $p$, $U$ is $H_j(X^{p^e})$. The unique possible tame contact
is the Teichmüller lift $[x]$, fixed by Frobenius. For the second digit
keep the coefficients with denominator valuation $e$ or $e-1$.
As $e\ge2$ the constant vanishes at this precision. Thus
$$
 U([x])/p\equiv c+x^jH_b(x)\pmod p,\qquad
 c=H_j([x])/p+\left(\sum_{i=0}^{j-1}x^i\right)H_{p-1}(x)\pmod p .       \tag{8}
$$
Here $H_0=0$. In the table $[x]\equiv x^p\bmod p^2$.
The right side vanishes precisely at the excluded digits, as verified
by the finite sums in the script. Outside them the depth is one.
If $k>0$, §1 shows every ramified lift has depth one with $v(p)=1$.
If $k=0$ there are no further levels. Taking norms gives (7).

## 5. Simultaneous ramification while the second band is absent

Here is a single family with 29 independent odd valuation rows.
Fix **any** bound $Y\ge 997$. There is a set of odd $m$ of positive
lower natural density, depending on $Y$, with the following properties.

1. The square $n=m^2$ is in the strict third quarter and there is no
   $5\le p\le Y$, $p$ prime, $e\ge1$ with $2p^e\le n<3p^e$.
2. Every prime $p$ in the following table divides $m$ and satisfies
   $v_p(W)=p^{v_p(n)}$. Its only odd coordinate among the individual
   $R_d$ is $d=D$. Thus the 29 indicated norms are independent in
   $\mathbb Q^\times/\mathbb Q^{\times2}$ and the **full** $W$ has
   odd valuation at all 29 primes. In particular the symmetric-group
   conclusion holds at each of these roots.
3. Alternatively, the 17 rows with prime $D$ may be independently
   switched between (7) and $p\nmid W$, retaining ramification at all
   29 primes and the witness at 461. The other rows in this version
   are unspecified. Every assignment has positive lower density.

| $p$ | $D$ | $x$ | $c$ |
|---:|---:|---:|---:|
| 31 | 15 | 14 | 1 |
| 137 | 17 | 38 | 44 |
| 151 | 75 | 34 | 83 |
| 179 | 89 | 16 | 54 |
| 181 | 3 | 132 | 10 |
| 199 | 9 | 58 | 128 |
| 227 | 113 | 92 | 162 |
| 313 | 39 | 302 | 272 |
| 317 | 79 | 31 | 199 |
| 337 | 7 | 79 | 207 |
| 347 | 173 | 82 | 90 |
| 431 | 215 | 277 | 348 |
| 439 | 73 | 256 | 57 |
| 461 | 115 | 202 | 301 |
| 479 | 239 | 422 | 418 |
| 503 | 251 | 469 | 138 |
| 509 | 127 | 82 | 139 |
| 563 | 281 | 13 | 172 |
| 571 | 285 | 568 | 429 |
| 587 | 293 | 144 | 555 |
| 631 | 105 | 395 | 67 |
| 659 | 329 | 391 | 491 |
| 701 | 175 | 484 | 80 |
| 773 | 193 | 24 | 167 |
| 839 | 419 | 9 | 556 |
| 853 | 213 | 143 | 107 |
| 941 | 235 | 204 | 201 |
| 983 | 491 | 562 | 830 |
| 997 | 83 | 798 | 233 |

For each row use $j=6$, $b=0$. The script factors $H_6$ over
$\mathbb F_p$ and checks every irreducible factor. In a degree-$f$
factor a nonzero root has odd order exactly when its power by the
odd part of $p^f-1$ is 1. Only $X-x$ passes, and (8) gives the
nonzero $c$ shown. Thus the proof of (7) applies unchanged. The row
with $p=31$ is the first case of §4. As the $D$ are distinct, the
parity submatrix is the identity. The table is a finite certificate,
with no assumption about the density of such primes.

For the simultaneous on-state, require $m$ to be an odd multiple of
the lcm of all $p,D$. For switching, require $m$ to be an odd multiple
of all $p$, of $115$ and of the selected prime orders, and require it
to be 1 modulo each omitted prime order. The prime orders are distinct,
coprime to 115, and disjoint from the set of all row primes.
The Chinese remainder theorem therefore gives an arithmetic progression
in either construction.

It remains to meet all leading-digit constraints on that progression.
Choose $c_0=6+1/4000$. For every $p$ in the table,
$6<c_0<6+1/p$. It lies in $(6,7)$, the dyadic target, and its leading
base-5 digit is 1. At all primes $p\ge7$ its leading digit is 6.
These are finitely many open conditions when only primes up to $Y$
are included. Choose a small interval $(u,v)$ about $c_0$ and a
neighbourhood of zero in the torus with coordinates
$$
                        t\,\log 2/\log p\bmod1
                  \qquad (5\le p\le Y,\ p\ {\rm prime}).
$$
For any positive integer return time $t$ in this neighbourhood, every
$n\in 2^t(u,v)$ retains these conditions. Indeed dividing by the
corresponding integer powers of $p$ changes each normalized mantissa
by a factor arbitrarily close to 1. The dyadic condition is unchanged.

Return times have bounded gaps. The closure of the integer multiples
of the translation vector is compact and covered by translates of
the neighbourhood by integer multiples. A finite subcover gives a
return within a fixed distance of each integer. No independence of
logarithms is required. For every large $X$, choose a return just
below $\log_2(X^2/v)$ within this bounded gap. The interval
$2^{t/2}(\sqrt u,\sqrt v)$ lies below $X$ and has length at least
a positive constant times $X$. Counting the progression proves the
density claim. The lower bound can depend on $Y$ and the assignment.
It gives no conclusion on the density of roots passing the entire
second-band test.

One can also let the cutoff grow on a sequence. Take
$Q=\lceil 10^6\log Y\rceil$ and partition the torus into boxes of side
$1/Q$. Among the first $Q^{\pi(Y)}+1$ multiples of the translation
vector times $\lceil Y\rceil$, two occupy the same box. Hence we
can choose $\lceil Y\rceil\le t\le\lceil Y\rceil Q^{\pi(Y)}$ with
every coordinate within $1/Q$ of zero. Each factor differs from 1 by
at most $\exp(10^{-6})-1$. For example $(6.0002,6.0003)$ works for
$(u,v)$ uniformly. Now the interval for $m$ grows without bound.
By the prime number theorem these choices satisfy
$$
       \log\log m\ \le\ (1+o(1))\frac{Y\log\log Y}{\log Y}.
$$
In particular the witnesses persist beyond every fixed prefix length
of the second-band test. The construction is silent about the larger
prime bases at the same $m$.

### A concrete square beyond the certified prefix

The [integer certificate](../../Yamamura/Research/check_ramified_odd_example.py)
constructs an odd square $n=m^2$ of 69,630 bits with $m$ of 34,815 bits.
For this example the second band contains primes, but **none** up to
1,783,162 gives a nonsquare test. The smallest second-band witness is
$(q,e)=(1\,783\,163,3353)$. Thus this root is outside the residual set.
The first two digits in base 983 are $(6,0)$ and $v_{983}(m)=1$.
Equation (7) gives $v_{983}(W)=966\,289$. Its contributions at
$491,491\cdot983,491\cdot983^2$ are $1,982,965\,306$ respectively.

Set $p=983$, $A_0=p\cdot491^2$, $U_0=p^{7004}$,
$H=6U_0+\lfloor U_0/2048\rfloor$, $\delta=2^{69500}$. For all 133,897
primes $5\le q\le1\,783\,163$ the interval $[H-\delta,H+\delta]$
crosses neither a power of $q$ nor a second-band boundary. The code
certifies these inequalities with integers. For the 4,163 primes in the
band let $J$ be the lcm of 2 and $(q-1)/\gcd(q-1,A_0)$. It is coprime
to $A_0$. Choose the largest $m=A_0 z$ below $\sqrt H$ (allow equality)
such that $m\equiv1\bmod J$ and $z\equiv1\bmod p$. The script checks
the interval, all band symbols by Fermat reduction, and the order and
second-digit tests at 983 independently. For this last test
$$
 H_6(X)=164X(X+421)(X^4+170X^3+682X^2+899X+962)\pmod {983}.
$$
The quartic is irreducible and has no odd-order root. The linear root
562 has order 491 and $c=830$. This computation avoids constructing $W$.

## 6. Reproduction and open issue

[RamifiedOddSupport.lean](../../Yamamura/Research/RamifiedOddSupport.lean)
checks (3), its first moment and the finite tail tests for the second
and third rows of §4. The local interpretation and the arithmetic
claims (1)–(8), apart from this algebra, are paper arguments.
In particular the 29-row certificate is computational.

With CPython 3.12.16, python-flint 0.9.0, Lean and Mathlib 4.36.0, run

~~~sh
python3 Yamamura/Research/check_ramified_odd_support.py
python3 Yamamura/Research/check_ramified_odd_example.py
lake build Yamamura.Research.RamifiedOddSupport
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/wild.json
~~~

The [script](../../Yamamura/Research/check_ramified_odd_support.py)
compares (2) and the row divisibilities directly in the full nonidentity
quotient at 109 triples. It uses odd primes through 37, $N=u^2$ with
$1\le u\le17$ odd and prime to $p$, $k\in\{2,4\}$, $p^k N\le250000$.
It checks the original reduced gcd at $m=111,465,117$, giving degrees
1369, 961, 80 respectively. It verifies all digits in §4 and selects
the first eligible prime per order in §5 by scanning primes 7 through
1000. The density statement is proved by the interval argument, not
by that finite search.

The first remaining task is a pointwise bound on the odd contacts
that survive (2), or a witness outside these families at each residual
root. A prime with no nontrivial tame contact and only a shallow
identity contact can now be omitted from (6), regardless of its
ramification height. The unrestricted root criterion is open.
