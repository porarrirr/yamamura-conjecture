# Short coefficient matrices and the order of a prime in a harmonic resultant

[Prime roots, #870](https://github.com/porarrirr/yamamura-conjecture/issues/870) ·
[Composite roots, #871](https://github.com/porarrirr/yamamura-conjecture/issues/871) ·
[Lean](../../Yamamura/Research/WeightedHarmonicOrbits.lean) ·
[Finite checks](../../Yamamura/Research/check_weighted_harmonic_orbits.py)

## 1. Results and scope

Write $L_n=\operatorname{lcm}(1,\dots,n)$, $H_j(X)=\sum_{i=1}^j X^i/i$,
$F_n=1+H_n$, and $R_d(n)=\operatorname{Res}(\Phi_d,L_nF_n)$.

* For every odd prime $q$ and every prime $p\le q^2$ dividing the
  **lower** resultant $R_q(q^2)$, we have $p\ne q$ and
  $$
  f=\operatorname{ord}_q(p),\qquad
  f^5 < 324 j (1+\lfloor\log_2 j\rfloor)^6 (q-1)^3,\qquad
  j=\lfloor q^2/p^{\lfloor\log_p(q^2)\rfloor}\rfloor. \tag{1}
  $$
  In particular $f\ll q^{4/5}(\log q)^{6/5}$. This includes even valuations.
* At $m=bq$, for fixed odd $b\ge3$ and prime $q>b$, split the conductors
  into the nontrivial divisors of $b^2$ and all remaining divisors of $m^2$.
  For any fixed $0<\eta<1/8$, the primes $p\le m^2$ dividing **both**
  products, except for a set of total log weight
  $O_{b,\eta}(q^{1-2\eta/3+o(1)})$, satisfy
  $$
      q^{1/2-\eta}<\operatorname{ord}_q(p)<q^{3/4+\eta}. \tag{2}
  $$
  Every retained prime divides some $R_{qe}(m^2)$ with $e\mid b^2$ and
  divides no $R_{q^2 e'}(m^2)$. Section 6 gives a version with $b$ growing.

These are unconditional **paper arguments** for each specified root, with
no zero hypotheses. The bounds restrict primes through the degree.
They leave open cancellation above it and do not imply that the
discriminant is nonsquare at a residual root.

The starting points are
[#983 §6](https://github.com/porarrirr/yamamura-conjecture/blob/19c88f0e54a67a2dcc6f8869df04c2bb3720cc4f/research/strategies/dilated-harmonic-roots.md)
and [#980 §§3–4](https://github.com/porarrirr/yamamura-conjecture/blob/b09c40e6a302397c0f37b53483b5ba50bac5db0f/research/strategies/mixed-cofactor-cut.md).
The former gives the exponents $8/9+\epsilon$ in (1) and $5/6+\epsilon$
at the upper end of (2). The change here is to charge an increase in
the exponent of $Z=X^j$ against the **decrease** of one logarithm exponent.
The resulting uniform degree bound allows a growing number of logarithms
with only squarefree products. For background on auxiliary polynomials see
[Ghosh and Ward](https://doi.org/10.1093/imrn/rnt227). The argument below
counts geometric zeros for $1\le j<p$.

## 2. A weighted auxiliary polynomial

Work over an algebraic closure $K$ of $\mathbb F_p$.
Let $a_1,\ldots,a_k$ be distinct positive integers, $R=\sum_i a_i$,
$k\ge2$, $T=2^k$, $D=T/4$, $A=RD+1$, $B=R$. Suppose
$$
                    R T^2\le j<p. \tag{3}
$$
Let $s$ be the size of any set of $x\ne0$ with $x^{a_i}\ne1$ and
$P_i(x)=H_j(x^{a_i})=0$ for every $i$. We claim
$$
                         s T\le9jR. \tag{4}
$$

Use the $ABT$ monomials $X^uZ^v\prod_{i\in I}Y_i$ with $0\le u<A$,
$0\le v<B$, $I\subseteq\{1,\ldots,k\}$. Put
$\lambda=\prod_i(1-X^{a_i})$ and take the derivation
$$
 \mathcal D=X\lambda\partial_X+j Z\lambda\partial_Z+
 \sum_i a_i X^{a_i}\!\left(\prod_{h\ne i}(1-X^{a_h})\right)
                         (1-Z^{a_i})\partial_{Y_i}.
$$
After substituting $Z=X^j,\ Y_i=P_i(X)$ it becomes $X\lambda\,d/dX$ by
$(1-X)H'_j=1-X^j$. Its cost in $X$-degree is at most $R$. Give
$X,Z,Y_i$ weights $0,1,a_i$, respectively. Each derivative term has
coefficient weight at most the weight of the differentiated variable.
Thus **every iterate** of each starting monomial has weight at most
$B-1+R$, even when the number of differentiations is much larger than $k$.

Require $(\mathcal D^t P)(X,Z,0)=0$ identically for $0\le t<D$.
The number of scalar linear conditions is at most
$$
 D(A+DR)(B+R)=2DR(2DR+1)<4DR(DR+1)=ABT.
$$
Take a nontrivial solution. By §3 its substitution $\Psi$ is nonzero.
At each of the $s$ points the first $D$ iterates vanish, starting with
order zero. Since $X\lambda$ is a unit there and $D<p$, multiplicity is
at least $D$ (a smaller positive multiplicity drops by one on each step).
Hence $sD\le\deg\Psi\le RD+j(2R-1)$. Using $T=4D\le j$ gives (4).

## 3. Why the short columns are independent

This is the squarefree version of the differential argument of
[#983 §6](https://github.com/porarrirr/yamamura-conjecture/blob/19c88f0e54a67a2dcc6f8869df04c2bb3720cc4f/research/strategies/dilated-harmonic-roots.md).
We include details because $k$ varies. For any positive $A$ assume
$$
              T(A-1)+R T(T-1)/2<j<p. \tag{5}
$$
For the $A$ of §2 the left side is $R(3T^2/4-T/2)$, so (3) suffices.
We claim that the columns
$$
 \left([X^r]\,X^u\prod_{i\in I}P_i(X)\right)_{0\le r<j},
      \quad 0\le u<A,\quad I\subseteq\{1,\ldots,k\}
$$
are independent over $K$. This also proves independence of the substituted
family in §2. In any nonzero relation remove the lowest power of $X^j$
coming from $Z$ and reduce modulo $X^j$.

Suppose a nonzero linear combination $G(X,Y)$ of the short monomials
vanishes after substitution modulo $X^j$. Write $E$ for substitution of
the $P_i$. With
$$
 \nabla=X\lambda\partial_X+
 \sum_i a_i X^{a_i}\!\left(\prod_{h\ne i}(1-X^{a_h})\right)\partial_{Y_i}
$$
we have $E(\nabla G)\equiv X\lambda(EG)'\pmod{X^j}$. The discarded
terms are divisible by $X^{a_i j}$. Since $X\,d/dX$ preserves the ideal
$(X^j)$, every iterated row still vanishes after substitution modulo $X^j$.
The operator preserves the space of multilinear polynomials over $K(X)$.

Use the squarefree $Y$ monomials as columns in order of decreasing degree.
Take the first $r$ successive independent rows starting with $G$, stopping
before the first dependence over $K(X)$. The row space is stable under
$\nabla$ by the product rule. Row $i$, starting at zero, has coefficient
degrees at most $A-1+iR$. Thus each maximal minor has degree at most
$M=r(A-1)+Rr(r-1)/2<j<p$. Multiply the matrix by the inverse of its
pivot submatrix, whose determinant is $\Delta\ne0$. In the resulting
last row $Q$ the leading entry is 1 at the last pivot. All coefficients
are ratios of minors with denominator $\Delta$. The row $\nabla Q$
is supported strictly to the right of the last pivot, since partial
derivatives in the $Y_i$ lower total degree. Stability forces $\nabla Q=0$.

Let $Q_s$ be the top homogeneous part in $Y$. Its coefficients have
zero derivative in $X$, hence are constants. Indeed a reduced fraction
of numerator and denominator degrees $<p$ with zero derivative has
each of its two terms dividing its own derivative, so both are constant
for a nonzero fraction. If $s>0$, the next equation reads
$$
 \partial_X Q_{s-1}
    =-\sum_i \frac{a_i X^{a_i-1}}{1-X^{a_i}}\partial_{Y_i} Q_s .
$$
A rational derivative has zero residue at every finite pole, as seen in
its Laurent series. In any nontrivial constant combination of the displayed
fractions, the largest active $a_i$ contributes a simple pole of nonzero
residue at a primitive $a_i$-th root, and all smaller terms are regular.
Here $a_i<p$ by (5). Coefficient by coefficient, all the partial derivatives
of $Q_s$ must vanish, impossible for a nonconstant multilinear polynomial.
Thus $Q=1$. The adjugate formula expresses $\Delta$ as a polynomial
linear combination of the original rows. This implies $X^j\mid\Delta$,
contradicting $\deg\Delta<j$. This proves (5)'s claim.

## 4. A zero of order $eq$

Take a prime $q>2$, $1\le e<q$ odd, and suppose $H_j$ vanishes at a primitive
$eq$-th root $\zeta$ in characteristic $p$ with $p\nmid eq$.
Put $f=\operatorname{ord}_q(p)$, $h=(q-1)/f$, $H=2eh$.
For $e=1$ and $j<q$ take $H=h$ instead. We show
$$
 f^5<324 j (1+\lfloor\log_2 j\rfloor)^6 (H f)^3. \tag{6}
$$
In particular, the orbit length used here need only be $f$ even if
$\operatorname{ord}_{eq}(p)>f$.

The Frobenius conjugates of $\zeta$ are zeros, so $f\le j-1$ after
removing the root zero. Take the largest integer $k\ge0$ with
$k^2 H4^k\le j$. When $k<2$, $j<64H$ and $f^2\le j^2<64jH^3$,
enough for (6). Otherwise $k\le\log_2 j$.

There are at most $h\varphi(e)$ cosets of $\langle p\rangle$ in
$(\mathbb Z/eq)^\times$. Among $1,\ldots,2khe$ there are $2kh\varphi(e)$
integers coprime to $e$, and we discard at most $2khe/q$ divisible
by $q$. At least $kh\varphi(e)$ remain, since $2e/q\le\varphi(e)$
for odd $e$.
In the improved case $e=1,\ j<q$, $k^2 h\le j\le q-1$ gives
$kh\le q-1$, so the first $kh$ integers already suffice.
Choose $k$ distinct integers $a_i\le kH$ in one coset.
Then $R\le k^2H$ and (3) holds.

Let $v$ invert $a_1$ modulo $eq$, $u=\zeta^v$. Each $u^{a_i}$ is a
Frobenius conjugate of $\zeta$. Use the first $f$ Frobenius images of $u$
as distinct points for (4). We get
$fT\le9j k^2 H$. Squaring, using $j<(k+1)^2H(2T)^2$ on one factor
of $j$, and multiplying by $f^3$ gives
$$
                    f^5 <324 j(k+1)^6(Hf)^3.
$$
This proves (6).

## 5. Lower conductor and a pointwise alternative

For $p\le n$, write $p^c\le n<p^{c+1}$, $j=\lfloor n/p^c\rfloor$.
Then $1\le j<p$, and $L_nF_n$ reduces modulo $p$ to a unit times
$H_j(X)^{p^c}$. Only indices divisible by $p^c$ survive.
A monic first entry of the resultant allows the degree drop.
Thus $p\mid R_d(n)$ with $p\nmid d$ gives a zero of $H_j$ of order $d$.
For $n=q^2$, $d=q$, $p=q$ gives a monomial, coprime to $\Phi_q$.
Otherwise $j<q$ (use $j<p$ below $q$, and $j\le q^2/p$ above it).
Now (6) proves (1).

Here is a consequence for the two actual layers. Write $q-1=2^a r$
with $r$ an odd prime, and assume
$$
 r^5>324 q^4(1+\lfloor\log_2 q\rfloor)^6. \tag{7}
$$
There is **no prime $p\le q^2$ with odd valuation in both layers**.
Indeed, (1) forces the lower order $f$ to be a power of two.
Odd valuation in $R_q$ requires $f$ odd. To see this, filter the
$p$-primary cokernel of multiplication by $L_n F_n$ on
$\mathbb Z[X]/(\Phi_q)$ by powers of $p$. Its successive dimensions
over $\mathbb F_p$ sum to the valuation of the determinant and are
multiples of $f$, since all irreducible factors of $\Phi_q$ have degree
$f$. The determinant is nonzero by the
[binary reduction](../../Yamamura/Research/ActualBinaryResultant.lean).
Hence $f=1$. Divisibility of $R_{q^2}$ would give
$\operatorname{ord}_{q^2}(p)\le j-1<q$, forcing it to be 1 as well,
since reduction modulo $q$ has kernel of order $q$. This is impossible
for $p\le q^2$.

In particular, suppose also $q\equiv2\bmod3$ and
$2\cdot3^c\le q^2<3^{c+1}$ for some $c\ge1$.
Both resultants are $2\bmod3$: the reduced polynomial is a scalar
times $(X(1-X))^{3^c}$, the degrees are even, and
$\Phi_q(1)=\Phi_{q^2}(1)=q$. Both integers are positive by conjugate
pairing. If the discriminant is square, the two layers have equal
valuation parities by the
[full product identity](../../Yamamura/Research/TruncatedLogConductorProduct.lean).
They must then share **a prime $p>q^2$ congruent to $2\bmod3$ with
odd valuation in both**. Thus in this subcase the possibility that the
two layers are separately square is also excluded. No infinitude of
primes of this shape is assumed.

## 6. The cut at $m=bq$

Let $3\le b<q$ be odd, $n=b^2q^2$, $U=\prod_{1<d\mid b^2}R_d(n)$,
$V=\prod_{q\mid d\mid n}R_d(n)$. Primes have weight $\log p$ counted
once, with no restriction on multiplicity. Discard $p\mid bq$, of
weight at most $\log(bq)$. Write $L=1+\lfloor\log_2 n\rfloor$ and
$\tau$ for the divisor function. The following estimates hold for
$b^2<q$, $1\le F,G\le q$.

**Small orders.** Primes $p\le n$ dividing $U$ with $f\le F$ have weight
$$
            \ll L \tau(q-1)b^2 (q F)^{2/3}. \tag{8}
$$
For completeness use the short resultant argument of
[#980 §3](https://github.com/porarrirr/yamamura-conjecture/blob/b09c40e6a302397c0f37b53483b5ba50bac5db0f/research/strategies/mixed-cofactor-cut.md).
Put $J=(qF)^{1/3}$. Up to $n/J$ there are at most
$F\tau(q-1)$ allowed classes modulo $q$, each contributing at most
$1+n/(qJ)$ integers. Above $n/J$, $j<J$ and each prime divides
$\operatorname{Res}(1+\cdots+X^{b^2-1},j!H_j)$ for its $j$.
This integer is nonzero: for $j>1$, $(1-X)H_j/X$ is 1 minus a
positive weighted sum of all $X^i$ for $1\le i\le j$ with total
weight 1. Equality on the unit circle forces $X=1$, where $H_j$ is
positive. For $j=1$ it is immediate. The logarithm of the absolute
resultant is $O(b^2 j\log(2j))$ by bounding each complex value.
Summing proves (8).

**Conductors divisible by $q^2$.** All primes $p\le n$ in this part of
$V$ have weight
$$
                 \ll L\tau(q-1) b^{4/3}q^{2/3}. \tag{9}
$$
Use the product count of
[#966 §3](https://github.com/porarrirr/yamamura-conjecture/blob/2f315afb73873f83237e7e792b9e85cd86d7923a/research/strategies/large-conductor-support.md).
For $g=\operatorname{ord}_{q^2}(p)$ we have $g<\min(p,n/p)$, hence $g<bq$.
For fixed $g\mid q(q-1)$ there are at most $g$ solutions to
$z^g=1\bmod q^2$ by cyclicity. Thus the number $N_g$ of such primes
is at most $b^2+g$. The distinct unordered products of two primes,
allowing equality, are also in these classes, so
$N_g^2\le2(b^4q^2/g+g)$. Split at $g=b^{4/3}q^{2/3}$ and sum.

**Large orders in the remaining conductors.** For $p\mid R_{qe}(n)$,
$e\mid b^2$, formula (6) gives
$$
 f^5 < 2592\,j L^6 b^6 q^3,\qquad
 f\ll b^{7/5}q^{4/5}L^{6/5},\qquad
 p\le 2592\,b^8 q^5 L^6/f^5.
$$
Here $j< bq$ follows from $j<p$ and $j\le n/p$.
For each $f\mid q-1$ there are at most $f$ classes, regardless of $e$.
The primes with $f\ge G$ in this union have weight
$$
       \ll L\tau(q-1)
           \left(b^8 q^4 L^6/G^4 + b^{7/5}q^{4/5}L^{6/5}\right). \tag{10}
$$

For fixed $b$, (8)–(10) with $F=q^{1/2-\eta}, G=q^{3/4+\eta}$
give (2), since $\tau(q-1)=q^{o(1)}$. More generally take
$F=q^{1/2-\eta}/b^{3/2}$ and $G=b^{7/4}q^{3/4+\eta}$.
When $b\le q^{1/7-\epsilon}$ with fixed $0<\epsilon<1/7$ and
$0<\eta<\min(1/8,7\epsilon/4)$, the discarded weight is $o(bq)$
uniformly and $G=o(q)$. Thus if $q-1$ has no divisor in $(F,G)$,
the entire common weight through the degree is $o(m)$. For common
**odd** valuations only odd divisors need be tested by the same
cokernel argument as in §5. This conclusion does not itself supply
a lower bound for the common weight.

Under the two band hypotheses of
[#980 §2](https://github.com/porarrirr/yamamura-conjecture/blob/b09c40e6a302397c0f37b53483b5ba50bac5db0f/research/strategies/mixed-cofactor-cut.md)
at $\lfloor cm\rfloor$ for fixed $c>0$, a square discriminant would
require at least $(c\log 3-o(1))m$ of common odd weight above the degree
or in the retained range. The two band hypotheses are additional inputs
only to this last implication.

## 7. Verification and remaining obligations

The [Lean module](../../Yamamura/Research/WeightedHarmonicOrbits.lean)
proves the weight and horizontal bounds for the actual iterated
derivation, the kernel construction, substitution and multiplicity
argument, the reduction to the columns of §3 and the parameter
calculation. In particular **orbit_bound** uses one zero and a list of
field endomorphisms, with the stated rank, powers, distinctness and
scale inequalities as inputs. The proof of (5)'s rank claim, coset
selection, the application to resultants and §§5–6 are on paper.

Reproduce with Lean 4.36.0, the pinned Mathlib and CPython 3.12.16.

~~~sh
lake build Yamamura.Research.WeightedHarmonicOrbits
python3 Yamamura/Research/check_weighted_harmonic_orbits.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/weighted-audit.json
~~~

The [control script](../../Yamamura/Research/check_weighted_harmonic_orbits.py)
checks the following finite claims by integer arithmetic.

* For all pairs from $1,\ldots,7$ and triples from $1,\ldots,6$, at
  the first integer $j$ satisfying (5) and at $j=RT^2$, with $p$ the
  first prime above $j$, all 82 matrices have full column rank.
  They have 8,552 columns in total and at most 248 each.
* For all odd primes $q\le53$ and all primes $p\le q^2$, the 2,140
  polynomial gcds over $\mathbb F_p$ with $\Phi_q$ give five nontrivial
  contacts, all of order $f=1$. These small cases do not exercise a
  large order cutoff.
* For $r=521586584707347\cdot2^{175}+1$ and $q=2^{32}r+1$,
  $r$ and $q$ are prime. Indeed $5^{(r-1)/2}=-1\bmod r$ forces
  every prime factor of $r$ to exceed $2^{175}>\sqrt r$.
  Likewise $2^{q-1}=1\bmod q$ and $\gcd(2^{2^{32}}-1,q)=1$ force
  every prime factor of $q$ to exceed $r>\sqrt q$.
  This 512-bit degree has $6\cdot2^{509}\le q^2<7\cdot2^{509}$ and
  $2\cdot3^{322}\le q^2<3^{323}$. It meets (7) while
  $r^{16}<6^8 q^{15}$, so the explicit sixteenth-power test of #983
  alone would allow $f=r$.

For clarity this example is **outside the residual set**. At the four
second-band primes in the table the two resultant characters are
computed from the symbols of $(2^q+1)/3$ and $(2^{q^2}+1)/(2^q+1)$.
Indeed for $p>3$ the reduced polynomial is a scalar times
$(X(1+X/2))^{p^c}$. Taking each product over the corresponding roots
gives the displayed symbols, since the degrees are even and
$\Phi_q(-2)=(2^q+1)/3$, $\Phi_{q^2}(-2)=(2^{q^2}+1)/(2^q+1)$.

| $p$ | $c$ | lower | upper |
| ---: | ---: | ---: | ---: |
| 13 | 138 | $-1$ | $-1$ |
| 37 | 98 | $+1$ | $+1$ |
| 79 | 81 | $-1$ | $+1$ |
| 401 | 59 | $+1$ | $-1$ |

The first open arithmetic step is to preclude all common odd
valuations concentrating above the degree in §5, or above it and
in the middle range of §6. For prime roots outside the extra conditions
in §5, simultaneous squareness of the individual layers also remains open.
