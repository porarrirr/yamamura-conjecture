# A multiplicative Sidon theorem for the actual harmonic critical values

[Issue #870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [issue #871](https://github.com/porarrirr/yamamura-conjecture/issues/871),
exploration for `odd-prime-witness` and `odd-composite-witness`.
This result is about the **specified polynomial**, not an example
with perturbed coefficients. Its scope is all odd degrees, including
composite square roots. It is a characteristic-zero nonvanishing
statement, not a proof of nonsquare discriminant.

## 1. Statement

Let $n\ge3$ be odd, $F=1+\sum_{k=1}^n X^k/k$,
$L=\operatorname{lcm}(1,\ldots,n)$, $A=LF$, and
$\mu_n=\{z\in\mathbf C:z^n=1\}$.

**Theorem.** For $a,b,c,d\in\mu_n$, with repetitions allowed,
$$
 F(a)F(b)=F(c)F(d)
 \quad\Longleftrightarrow\quad
 \{a,b\}=\{c,d\}\quad\text{as multisets}.
$$
In particular all nontrivial ordered quotients $F(a)/F(b)$,
$a\ne b$, are distinct. Every two-by-two minor on distinct rows
and distinct columns of $(F(\zeta^{i+j}))_{i,j\bmod n}$ is nonzero,
where $\zeta=\exp(2\pi i/n)$.

More precisely, for different unordered pairs with $ab=cd$, some
$r=2^j$, $0\le j<\lceil\log_2 n\rceil$, satisfies
$$
 \left|F(a^r)F(b^r)-F(c^r)F(d^r)\right|
 \ \ge\ \frac{1}{48 n^2 (1+H_n)^2},\qquad
 H_n=\sum_{k=1}^n 1/k.                                      \tag{1}
$$
In fact at least $\varphi(n)/\lceil\log_2 n\rceil$ distinct
Galois automorphisms give this bound: begin at each unit multiplier
and count at most $\lceil\log_2 n\rceil$ preimages of any successful
multiplier.

## 2. The harmonic input: strictly ordered absolute values

Use the exact identity at $z\in\mu_n$
$$
 F(z)=1+\int_0^1 (1-t^n)\frac{z}{1-tz}\,dt .
$$
Indeed the integrand is $\sum_{k=1}^n t^{k-1}z^k$, including its
continuous extension at $t=1,z=1$. All single and double integrals
below multiply the kernels by these same weights before integrating;
the weighted kernels are bounded by $n$ and $n^2$, respectively.
There is no singular endpoint contribution.

Write $u=\Re z$, $D_t(u)=1-2tu+t^2$ and
$C_t(u)=\Re(z/(1-tz))=(u-t)/D_t(u)$. For $0\le t<1$ and $u>v$ in $[-1,1]$,
$$
 C_t(u)-C_t(v)
 =\frac{(1-t^2)(u-v)}{D_t(u)D_t(v)}
 \ \ge\ \frac{1-t}{(1+t)^3}(u-v).                           \tag{2}
$$
Also $P_t(u)=\Re(1/(1-tz))=1+t C_t(u)$. The double term when
expanding $|F(z)|^2$ uses, for $s,t<1$,
$$
 \Re\frac{1}{(1-tz)(1-s\bar z)}
 =\frac{P_t(u)+P_s(u)-1}{1-st}.
$$
Thus this kernel is nondecreasing in $u$, and the single term
is strictly increasing. In particular if $u=\Re z>v=\Re w$ then
$$
 |F(z)|^2-|F(w)|^2
 \ge 2(u-v)\int_0^1\frac{(1-t)^2}{8}\,dt=(u-v)/12,           \tag{3}
$$
using $1-t^n\ge1-t$ in (2). For every $z$ we also have
$$
 \Re F(z)\ge 1-\int_0^1\frac{1-t^n}{1+t}\,dt
 > 1-\int_0^1(1-t/2)\,dt=1/4,
$$
by $C_t(-1)=-1/(1+t)$ and $1/(1+t)\le1-t/2$ on $[0,1]$.
Equal real parts of points on the unit circle give equal moduli
by conjugation. This proves the strict ordering without approximating
a truncated logarithm by an infinite series.

## 3. First-band reduction and a dyadic separation

For the theorem choose a prime $p$ in $(n/2,n)$: take 2 if $n=3$,
otherwise use Bertrand's postulate at $(n-1)/2$. Reduction at any
prime over $p$ sends $A(X)$ to $(L/p)X^p$ with unit coefficient.
Since $p\nmid n$, the roots of $X^n-1$ remain pairwise distinct
(reduce its split factorization and use separability). Hence equality
of the two products forces $(ab)^p=(cd)^p$ and so $ab=cd$ already
over $\mathbf C$.

Assume now $ab=cd$ and that the two unordered pairs differ.
Use additive exponents $a=\zeta^A,b=\zeta^B,c=\zeta^C,d=\zeta^D$
in $\mathbf Z/n$ (here the exponent $A$ is not the polynomial).
Since $2$ is invertible there,
$$
 A=u+h,\quad C=u-h,\quad B=v-h,\quad D=v+h,
 \qquad u=(A+C)/2,\quad v=(B+D)/2,\quad h=(A-C)/2.
$$
We have $u\ne v$ and $h\ne0$; either failure gives equal unordered
pairs. For a residue $x$, write $S(x)=\sin(2\pi x/n)$.

If $u,v$ are both nonzero, take their representatives in $[0,n)$.
The binary expansions of $u/n$ and $v/n$ differ in one of their first
$\lceil\log_2 n\rceil$ digits: otherwise both numbers lie in the same
half-open interval of length at most $1/n$, impossible. Neither
fraction is dyadic because $n$ is odd. The digit at position $j+1$
records which half of $[0,1)$ contains the fractional part after
multiplication by $2^j$. Thus for $r=2^j$ at a differing digit,
$S(ru),S(rv)$ have opposite signs. This argument takes the fractional
part at each step, so includes wraparound. If $u$ or $v$ is zero take
$r=1$; exactly one of $S(ru),S(rv)$ then vanishes. In all cases
$S(rh)\ne0$ because $r$ is a unit and $n$ odd.

Now
$$
 \Re(a^r)-\Re(c^r)=-2 S(ru)S(rh),\qquad
 \Re(b^r)-\Re(d^r)=+2 S(rv)S(rh).
$$
These two differences are weakly of one sign, at least one strictly.
Hence (3) strictly orders the absolute values of the two products,
contradicting equality after applying the Galois automorphism
$\zeta\mapsto\zeta^r$. For (1), a nonzero $|S(x)|$ is at least
$\sin(\pi/n)\ge2/n$. One real-part gap is therefore at least $8/n^2$.
The squared product moduli differ by at least $(8/n^2)/(12\cdot16)$
by (3) and the $1/4$ bound. Divide by the sum of the product moduli,
at most $2(1+H_n)^2$, and use the reverse triangle inequality.

For distinct rows and columns, equality of the unordered pairs
underlying a two-by-two minor forces the rows or the columns to
coincide, proving the minor assertion. In particular for $x\ne y$
in $\mu_n$ and $s\in\mu_n\setminus\{1\}$,
$$
 \Theta_s(x,y)=A(x)A(y/s)-A(y)A(x/s)\ne0.                   \tag{4}
$$
Even the orientation $s=xy\ne1$ is covered: (4) there is the
difference $|A(x)|^2-|A(y)|^2$, nonzero by (3) since $y\ne x,x^{-1}$.

## 4. What this preserves when one derivative equation is omitted

Fix a prime $p>n$ and choose a place of $\mathbf Q(\mu_n)$ above it.
Use the same symbols for roots and reductions. Suppose a polynomial
$B$ of degree $n$ over the residue field has the **same constant and
leading coefficients** as $A$ and satisfies $B'(w)=0$ at all
$w\in\mu_n\setminus\{1,s\}$ for one $s\ne1$.
Here $A'=LG$, $G=(X^n-1)/(X-1)$. Thus $(B-A)'$ has degree at most
$n-2$ and is a scalar multiple of $G/(X-s)$. Since
$$
 \frac{G(X)}{X-s}=\sum_{k=1}^{n-1}\frac{1-s^{-k}}{1-s}X^{k-1},
$$
integration, using $p>n$ and the common constant coefficient, gives
$B-A=c(F(X)-F(X/s))/(1-s)$. In particular if $B(x)=B(y)=0$ at
distinct roots then $\Theta_s(x,y)$ vanishes modulo this place:
the columns of the corresponding two homogeneous equations in
$L,c/(1-s)$ have zero determinant, since $L$ is a unit.

Consequently at primes avoiding the nonzero integer
$N_{\mathbf Q(\mu_n)/\mathbf Q}\Theta_s(x,y)$ such an omission
cannot yield two contacts. A uniform sufficient cutoff is
$p>[2L^2(1+H_n)^2]^{\varphi(n)}$, by the triangle inequality at
every embedding. This is a **large-prime exclusion for a perturbed
family**, not an improvement on the elementary size bound for
a prime dividing an actual lower-layer norm. The actual polynomial
has every derivative equation, but at a potential contact prime
the nonzero minors may still all vanish after reduction.
No parity conclusion follows from (4) by itself.

## 5. Reproducible controls

Run `python3 Yamamura/Research/check_harmonic_sidon.py` with Python
3.12.16, standard library. For every odd $3\le n\le49$ it verifies
all 10,724 unordered products (count summed over the degrees) by
exact integer convolution and reduction modulo $\Phi_n$. This test
does not assume the binary comparison. Separately it checks the
folded cosine ordering for all 739,600 ordered triples $(u,v,h)$
with $u\ne v$, $h\ne0$ in these degrees, and 19,600 derivative
evaluations with $c=1$, one for each $(s,w)$ of nonidentity roots
over the smallest prime $p\equiv1\bmod n$. These computations are
controls, not the universal proof.

## 6. Lean boundary

Theorem `Yamamura.Research.HarmonicSidon.harmonic_sidon` in
[HarmonicSidonBridge.lean](../../Yamamura/Research/HarmonicSidonBridge.lean)
states the equivalence of §1, over $\mathbf C$ with the actual
`Yamamura.truncatedLog`, for all odd $n\ge3$. Its
`minor_ne_zero` proves (4) for $F$ (without the harmless factor $L^2$).
The same file proves exponent-sum equality by Bertrand and specialization
of a cleared polynomial to an algebraic closure in positive characteristic,
and Galois propagation by the cyclotomic minimal polynomial.

[HarmonicRadial.lean](../../Yamamura/Research/HarmonicRadial.lean) proves
the integral identity, positivity and strict ordering of the squared
absolute values. [HarmonicSidon.lean](../../Yamamura/Research/HarmonicSidon.lean)
proves binary separation and the folded-distance comparison on the cycle.
The numerical constants in (1)–(3), the count of successful automorphisms
and the perturbation argument in §4 are on paper only. No statement here
asserts that the complex minor is a unit at every prime.

```sh
lake build Yamamura.Research.HarmonicSidonBridge
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/sidon-report.json
```
