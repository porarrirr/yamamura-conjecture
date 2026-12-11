# Harmonic trace forms and a test using only proper minors

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7638487248), exploration at `target`. Mathematical research. This is a paper argument. [Lean](../../Yamamura/Research/HarmonicTrace.lean) checks the derivative of the specified polynomial, the residue transfer with splitting hypotheses and the critical weight identity. The local and global quadratic form arguments below remain to be formalized.

## Statement

Let $n>1$ be an odd square, $M$ its largest power of two from below, and $3M/2<n<7M/4$ (strict Q3). Set $m=n-1$, $F=F_n$, $G=F'=1+X+\cdots+X^{n-1}$, $L=\operatorname{lcm}(1,\ldots,n)$, $A=LF$, $R=\operatorname{Res}(G,A)$ and $D=\operatorname{disc}(F)$. Define two integral Hankel matrices, indexed from 0 to $m-1$, by
$$
B_k(i,j)=[X^0]\big(X^{i+j}(1-X)^k A\bmod (X^n-1)\big),
\qquad U=B_2,\quad V=B_1 .
$$

For $B=U,V$ let $C_B$ be the odd part of the gcd of the entries in the last column of $\operatorname{adj}(B)$. Its prime divisors are **exactly** the odd primes of corank at least two. For any nonsingular rational hyperplane restriction $H$ of $B$, put
$$
P_B(H)=\prod_{p\mid C_B}\epsilon_p(H)(\det H,-1)_p ,
$$
where $\epsilon$ denotes the Hasse invariant, the product of Hilbert symbols over unordered pairs of diagonal entries.

**Necessary conditions for a square.** If $D$ is square then for every pair of such restrictions
$$
P_U(H_U)=-1,\qquad P_V(H_V)=+1.
$$
In particular an odd number of odd primes must have a nonsplit even-dimensional second residue for $U$. Each divides $R$ and has corank at least two. This includes primes dividing $n$. The test uses only proper minors and needs no prime factorization. Even with nontrivial collision content, changing the hyperplane can disprove squareness.

More precisely the equation for **all** restrictions of a given $B$ is equivalent to the conjunction of

* $D$ square in $\mathbb Q_p$ at every $p\mid C_B$,
* the product of the actual $\epsilon_p(B)$ there being the prescribed sign.

Thus one can state exactly which information this test loses. At simple contacts outside that set it retains only one aggregate sign per form.

## Why these forms come from the endpoint

Let $E=\mathbb Q[X]/F$ with coordinate $\alpha$, and $K=\mathbb Q[X]/G$ with coordinate $z$. The latter is the product of the nontrivial cyclotomic layers. Modulo 2, $MF(z)$ is $z^M$, so $F$ and $G$ are coprime and both algebras are étale. Write $T_b(y)=\operatorname{Tr}_K(by^2)$ and $Q_w(x)=\operatorname{Tr}_E(w(\alpha)x^2)$. Over the rationals,
$$
U\simeq T_{A(z)},\qquad V\simeq T_{(1-z)A(z)} .
$$
Indeed summing a cyclic polynomial over all $n$ roots gives $n$ times its constant coefficient. The root 1 contributes zero, $n$ is square and $1-z$ is invertible in $K$. The power basis discriminant of $G$ is $n^{n-2}$ since $8\mid m$. Taking determinants gives $\det U=nR$, $\det V=R$, using $N_K(1-z)=n$ and the factor $n^{-m}$ in the Gram determinant. Also $D=nL^{-m}R$. All three determinants have the same squareclass.

For $w=1,1-X$ and $\deg P\le n-2$, sum the residues of $wP^2/(FG)$. The numerator has degree at most $2n-3$. The derivative relation gives
$$
\sum_{F(a)=0}\frac{w(a)P(a)^2}{G(a)^2}
=-\sum_{G(t)=0}\frac{w(t)P(t)^2}{F(t)G'(t)} .
$$
The map $P\mapsto P(\alpha)/G(\alpha)$ identifies these polynomials with the trace-zero subspace by interpolation and injectivity. Its $Q_w$-orthogonal line is spanned by $1/w(\alpha)$, of norm $n$ or $F'(1)/F(1)=n/F(1)$. Since $G'(z)z(z-1)=n$ and $z=(z^{(n+1)/2})^2$, the two identities of rational forms are
$$
Q_1\simeq\langle n\rangle\perp L^{-1}V,\qquad
Q_{1-X}\simeq\langle n/F(1)\rangle\perp L^{-1}U.
$$
This step uses the exact derivative. Contacts alone as in #691 do not give this transfer. The determinant test itself can also be proved directly on $K$.

## The two dyadic signs

We use the classical Hilbert symbol formulas and product formula (Serre, *A Course in Arithmetic*, Chapters III–IV). Both forms have $m/2$ negative directions at infinity by complex conjugate pairs, so both real signs are positive. At 2 the algebra of $G$ is unramified, $1-z$ a unit, and both lattices unimodular. Put $x=z^{M/4}$ and $b=MF(z)z^{-M}$. Keeping just denominators of 2-adic valuation at least $v_2(M)-2$ gives
$$
b\equiv1+2(x^{-2}-x^2)+4(x^{-3}+x^{-1}+x)\pmod 8.
$$
In particular
$$
b(z)b(z^{-1})\equiv1+4(x^3+x^{-3}+x^4+x^{-4})\pmod8 .
$$
Multiply over inverse pairs. The sums of $x^3$ and $x^4$ over all nonidentity roots are each $-1$, so the norm is 1 modulo 8. The factors $z^M$ and $(L/M)^m$ in the norm do not change this. Thus both determinants are dyadic squares. Replacing $A$ by $b$ preserves both Hasse signs since $z$ is a square and scaling a rank-$m$ form of determinant $d$ by $c$ changes its sign by $(c,c)^{\binom m2}(c,d)^{m-1}=1$ here.

For clarity, for a unimodular odd lattice with bilinear form $B$, choose a characteristic vector $v$ satisfying $B(v,y)\equiv B(y,y)\pmod2$. Its norm modulo 8 is independent of the lift by expansion at $v+2t$. Such lattices diagonalize over $\mathbb Z_2$. Indeed split off unit lines until the remainder is even, then split that remainder into unimodular planes by unit off-diagonal entries. For an odd line $e$ and an even plane with basis $a,b$ paired to a unit, split off $e+a$. The orthogonal projection of $b$ to the complement has odd norm, giving three odd lines. In a diagonal basis the characteristic norm is the sum of the units. Writing them as $(-1)^{e_i}5^{d_i}$ modulo 8 with binary exponents, both exponent sums are even by the determinant. The sum of the units is $-2\sum e_i$ modulo 8. The unit Hilbert formula gives sign $(-1)^{\binom{\sum e_i}{2}}$, hence $+1$ for characteristic norm 0 and $-1$ for 4 modulo 8.

For a trace form with unit coefficient $c$, the characteristic vector reduces to $1/\sqrt{c}$ modulo 2 by invariance of residue trace under Frobenius. The residue trace pairing is perfect, so the vector is nonzero and the lattice is odd.

* For $U$ take 1 in the normalized form. The characteristic norm is $\sum b(z)\equiv m-12\equiv4$.
* For $V$ write $z=u^2$ within the $n$-th roots and take $(1-u)^{-1}$. Its norm is $\sum_{u\ne1}(1+u)b(u^2)/(1-u)$. Put $J(r)=\sum_{u\ne1}(1+u)u^r/(1-u)$. Inversion gives $J(0)=0$, and differencing gives $J(r)=2r-n$ for $1\le r<n$, extended periodically. The coefficient of 2 contributes $2[J(-M)-J(M)]=4n-8M\equiv4$. The coefficient of 4 contributes $4[J(-3M/2)+J(-M/2)+J(M/2)]\equiv4$, so the norm is 0 modulo 8.

Consequently $\epsilon_2(U)=-1$ and $\epsilon_2(V)=+1$. By reciprocity the products over **all odd primes** are respectively $-1,+1$ unconditionally.

## What survives at odd primes

Over $\mathbb Z_p$ for odd $p$, diagonalize as $p^{e_i}u_i$ with units $u_i$. Let $r$ count odd exponents and $d_1,d_0$ be the products of units in the odd and even blocks. For $r>0$ the tame Hilbert formula gives
$$
\epsilon_p(B)=\chi_p\left((-1)^{\binom r2}d_0^r d_1^{r-1}\right).
$$
For $r=0$ the sign is positive. If $D$ is square then $r$ is even, $d_0$ and $d_1$ agree modulo squares, and the sign is $\chi_p((-1)^{r/2}d_1)$. A negative sign is precisely a nonsplit second residue, the finite-field form with entries $\bar u_i$ for odd $e_i$. In particular corank at most one forces positive sign under the square hypothesis.

For $p\nmid n$, factor $G$ modulo $p$. For each irreducible $h$ let $e_h$ be the valuation of $A$ on that unramified component, and $b_h$ the residue of $p^{-e_h}A$ there. Let $J$ be the product of the $h$ at odd depth. Then
$$
r=\deg J,\qquad
d_1(U)\sim\operatorname{disc}(J)\prod_{h\mid J} N(b_h),\qquad
d_1(V)\sim J(1)d_1(U)
$$
modulo squares. Indeed this is the determinant of the finite-field trace pairing twisted by the leading units, with cross-resultants squared. The quotient of the signs under the square hypothesis recovers the $1-z$ probe of #689, while the individual signs retain leading units. If every positive depth is odd, $d_0(U)\sim\operatorname{disc}(G/J)\operatorname{Res}(G/J,A)$, so one may use the regular complement alone under that hypothesis.

For **all** primes the functional $\ell(y)=[X^0](1-X)y\bmod(X^n-1)$ descends to the quotient by $G$. Its pairing is unimodular by the determinant computation for $V$ with $A=1$. Thus the radical of $B_k$ modulo $p$ is the kernel of multiplication by $(1-X)^{k-1}A$ in $\mathbb F_p[X]/G$. With $g=\gcd(G,(1-X)^{k-1}A)$, the kernel consists of multiples of $G/g$, of dimension $\deg g$. In particular corank at least two implies $p\mid R$, even at degree primes. If corank is one, the null line is generated by the monic polynomial $G/g$ of degree $m-1$. Its last coordinate is 1. The symmetric adjugate is then a nonzero scalar times the outer square of this vector, so its last column is nonzero. At corank zero the adjugate is invertible, and at corank at least two it vanishes. This proves the exact support assertion for $C_B$ without any separability assumption in characteristic $p$.

## Proper restrictions and the exact limit of the test

For $a=\det H$, orthogonal splitting gives
$$
\epsilon_p(B)=\epsilon_p(H)(a,\det B/a)_p
=\epsilon_p(H)(a,-1)_p(a,D)_p .
$$
Under squareness the last symbol is 1. Removing primes of corank at most one from the odd product now proves the necessary conditions.

Conversely suppose $P_B(H)$ is constant for all nonsingular rational hyperplanes. At any odd $p\mid C_B$, $B$ represents all nonzero local squareclasses. Indeed after scaling coordinates by powers of $p$ one of the two valuation parities has at least three entries. A ternary unit form is isotropic modulo $p$ by intersecting two translates of scaled sets of squares (each of size $(p+1)/2$), then isotropic over $\mathbb Q_p$ by Hensel. It splits off a hyperbolic plane. Taking the orthogonal complement of a vector of norm $t$ gives $a\sim D/t$. By weak approximation on the vector coordinates one can thus vary the class of $a$ freely at one prime while fixing it at all other primes dividing $C_B$. Squareclasses are open. Constancy forces $(a,D)_p$ trivial in $a$, i.e. $D$ locally square by the tame formula. The displayed identity proves the claimed equivalence in both directions.

There is also a direct escape criterion. If the collision places are locally square but their actual sign product is wrong, there must be an odd prime **outside** $C_B$ of corank one with $v_p(D)$ odd. This follows from the unconditional product and the odd-place formula. For $p\nmid n$ it comes from a single linear contact, hence a split prime at that contact's conductor.

## Reproduction and outstanding obligation

Run `python3 research/strategies/harmonic_trace.py` (Python 3.14.5, standard library). This checks just the two small strict-Q3 controls 25 and 49. It computes the final adjugate column by back substitution on the first $m-1$ rows, without the last diagonal entry. For the sign checks it omits index $m-1$, 2 or 4, respectively, in the original zero-based basis. For leading determinants $D_0=1,D_1,\ldots,D_{m-1}$ of a restriction, the diagonal pivots $D_i/D_{i-1}$ give
$$
\epsilon_p(H)=\prod_{i=1}^{m-1}(D_{i-1},-D_i)_p .
$$
The script requires nonzero pivots. It computes a restricted Hilbert product by writing $a=gu,b=gv$ with $g=\gcd(a,b)>0$, then using $(a,b)=(u,v)(g,-uv)$. The coprime pair uses Jacobi symbols on the parts supported on $C_B$, extracted by gcd. The remaining pair strictly decreases in absolute product if $g>1$.

| $n$ | form | $C_B$ | products in order | required |
| --- | --- | ---: | --- | --- |
| 25 | $U$ | 31 | $-,+,+$ | $-$ |
| 25 | $V$ | 31 | $+,+,-$ | $+$ |
| 49 | $U$ | 1 | $+,+,+$ | $-$ |
| 49 | $V$ | 1 | $+,+,+$ | $+$ |

At 25 the first restriction passes both tests, but variation detects the nonsquare at 31. At 49 the empty collision support contradicts the $U$ sign. These controls do not establish a new degree range.

The first unresolved step for this approach is to exclude, for the actual harmonic coefficients, simultaneous local squares on the collision support with total collision signs $(-,+)$, or force an odd valuation elsewhere even when those conditions hold. In particular varying hyperplanes alone cannot remove this case. No universal exclusion or final Galois theorem is asserted.

## A signed count of isolated primitive double roots

There is a second application **without a square hypothesis**. Here we allow full determinants. It connects to [#692](https://github.com/porarrirr/yamamura-conjecture/pull/692) and also handles composite odd squares in strict Q3. Put
$$
S=C_U\,\left|\operatorname{Res}(G/\Phi_n,A)\right|\,T ,
$$
where $T$ is any positive odd exclusion multiplier. This integer is odd. Set $\eta_U=-1,\eta_V=1$ and
$$
b_B=\eta_B\prod_{p\mid S}\epsilon_p(B) .
$$
For each prime $p\nmid 2S$ with $v_p(R)$ odd, there is a **unique** common root $a$ of $A$ and $G$ modulo $p$. It has order $n$, $p\equiv1\pmod n$, and
$$
F\bmod p=(X-a)^2 f_p
$$
with $f_p$ separable and $f_p(a)\ne0$. Write $s_p$ for the sign of Frobenius permuting the roots of $f_p$ (equivalently $(-1)^{n-2-\#\text{ irreducible factors of }f_p}$). Then, over exactly these primes,
$$
b_U=\prod_p \chi_p(2L(1-a))s_p,\qquad
b_V=\prod_p \chi_p(2L)s_p .
$$
Thus a negative product forces an odd number of isolated primitive double roots with the specified residual factorization parity. Each gives odd rational discriminant valuation. No prime factorization of $S$ or $R$ is required to compute the products.

Indeed every common root outside the excluded layers must come from $\Phi_n$. At $p\mid n$, writing $n=p^j d$ with $p\nmid d$, the reduction of $\Phi_n$ is $\Phi_d^{\varphi(p^j)}$. If $d>1$ the lower layer $d$ already excludes such a prime. If $d=1$, the layer $p$ does so since $j\ge2$. Outside degree primes the corank criterion for $U$ gives a single linear factor and $G$ is separable. Its primitive root forces $p>n$, so reducing $F$ is legitimate. The derivative shows there is exactly one double root and all other roots are simple. Primes outside $2S$ with even valuation of $R$ have positive signs for both forms, since $V$ has corank at most that of $U$.

For an odd valuation here $r=1$, so the sign is $\chi_p(d_0)$, independent of the leading unit at the contact. Write $h=G/(X-a)$. Its discriminant is square since $\operatorname{disc}(G)=h(a)^2\operatorname{disc}(h)$, and $L^{n-2}$ contributes the class of $L$ since the complement has odd dimension. The regular complement for $U$ gives $\chi_p(L\operatorname{Res}(h,F))$, and for $V$ it gives the additional factor $\chi_p(1-a)$ since $h(1)=n/(1-a)$. With $l=n-2\equiv7\pmod8$, $c=1/n$ and $f=f_p$,
$$
h=2f+(X-a)f',\qquad
\operatorname{Res}(h,F)=h(a)^2\operatorname{Res}(h,f),\qquad
\operatorname{Res}(h,f)=-c f(a)\operatorname{disc}(f).
$$
For the last equality evaluate $h$ at the $l$ roots of $f$ and use $(-1)^{l(l-1)/2}=-1$. Since $2f(a)=G'(a)=n/(a(a-1))$ and $a$ is square, the character of $-cf(a)$ is $\chi_p(2(1-a))$. Frobenius acts on the Vandermonde by $s_p$, proving the formulas with the scale $L$ included.

The separate full-form part of the same script checks the dyadic signs by rational pivots and computes $b_U,b_V$ for $n=q^2$, using $G/\Phi_n=\Phi_q$. The lower determinant has absolute value $|\operatorname{Res}(\Phi_q,A)|$ by the same cyclic pairing. The two choices of collision content in the script agree in support here since only $q$ could differ, and $A\bmod q=(L/n)X^n$ gives no contact. With $T=1$ the signs are $(-,-)$ at 25 and $(+,+)$ at 49. With $T=4572551\cdot19970551\cdot343274051$ from #692 the $U$ sign at 25 is still negative. Thus some other isolated prime has $s_p=-\chi_p(2L(1-a))$. This does not assert that the prime differs from the one forced existentially in #692.

For a direct cross-check the three excluded primes in that order have $(a,s_p)$ equal to $(3927128,-1),(8021851,+1),(112442697,-1)$. Each has depth one and the local $(U,V)$ signs are $(-,+),(-,-),(+,+)$. Reproduce using Python 3.14.5 and SymPy 1.14.0 from the repository root.

```python
from math import lcm
import sympy as s
from research.strategies.harmonic_trace import eliminate, hasse, jacobi, moments
x = s.Symbol('x')
L = lcm(*range(1, 26))
for p in (4572551, 19970551, 343274051):
    F = s.Poly(1 + sum(pow(i, -1, p)*x**i for i in range(1, 26)), x, modulus=p)
    g = F.gcd(F.diff())
    a = int(-g.nth(0)) % p
    assert g.degree() == 1 and pow(a, 25, p) == 1 and pow(a, 5, p) != 1
    sign = jacobi(int(F.exquo(g*g).discriminant()), p)
    print(p, a, sign)
    for k in (2, 1):
        d = eliminate(moments(25, k), range(24))[0]
        assert d[-1] % p == 0 and d[-1] % (p*p) != 0
        assert hasse(d, p) == sign * jacobi(2*L*(1-a)**(k-1), p)
```

This signed count may be positive even in the presence of isolated odd valuations. A universal proof would have to control cancellation in these products or detect other odd valuations.
