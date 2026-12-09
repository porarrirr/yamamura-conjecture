# One reciprocal resultant bounds all-depth collision energy

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1)
([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7555386513)),
[#373](https://github.com/porarrirr/yamamura-conjecture/pull/373),
[#397](https://github.com/porarrirr/yamamura-conjecture/pull/397),
[#402](https://github.com/porarrirr/yamamura-conjecture/pull/402),
[#422](https://github.com/porarrirr/yamamura-conjecture/pull/422),
[#441](https://github.com/porarrirr/yamamura-conjecture/pull/441),
[#451](https://github.com/porarrirr/yamamura-conjecture/pull/451) and
[#453](https://github.com/porarrirr/yamamura-conjecture/pull/453).
Mathematical research, target/exploration.

The second compound in #441 can control **every layer of every
collision**, without constructing the larger compounds for larger
geometric root counts. Here the estimate is exact on its Hensel
quadratic blocks, and the global expression is computed through a
reciprocal resultant of two degree-\(n\) polynomials. This applies to
fully split primes (no relative defect is needed). A separate transform
by the derivative produces the **exact** isolated-prime sector and
the complete above-degree layers from a degree-n characteristic
polynomial, without the possible excess of the reciprocal product.
These are sufficient criteria and does not prove existence of an odd witness for all
remaining degrees.

## 1. Two degree-n resultants instead of all exterior powers

Fix odd \(n>1\) and put
\[
 F_n(X)=1+\sum_{k=1}^n X^k/k,\quad
 P(X)=nF_n(X),\quad
 G_n(X)=\frac{X^n-1}{X-1},\quad
 R=\operatorname{Res}(P,G_n).
\]
The sign of the resultant is immaterial here. Let \(r_1,\ldots,r_n\)
be the roots of \(P\), with multiplicity, in characteristic zero, and
\(u_i=r_i^n\). Define
\[
 T(U)=\prod_i (U-u_i)=\operatorname{Res}_X(P(X),U-X^n),
 \quad T^\#(U)=U^n T(1/U),\quad
 E_2=\prod_{i<j}(1-u_i u_j).
\]
Then exactly
\[
           E_2^2=\frac{\operatorname{Res}(T,T^\#)}
                                {\operatorname{Res}(T,1-U^2)}.        \tag{1}
\]
Indeed numerator is the product over all ordered pairs of labels, its
diagonal is the denominator, and every unordered off-diagonal pair
occurs twice. This includes coincident roots without merging labels.
All these are rational with denominators supported at \(p\le n\),
since \(P\) is monic and \(p\)-integral for \(p>n\). There is no exterior
matrix to form: equivalently \(T\) is the characteristic polynomial
of the \(n\)-th power of the \(n\)-by-\(n\) companion of \(P\).

Each root of \(F_n\) has complex absolute value strictly greater than
one. For a self-contained proof, write \(F_n=\sum a_j X^j\); here
\(a_0=a_1=1>a_2>\cdots>a_n>0\). At a zero \(r\), multiplication by
\(1-r\) gives
\(a_0=\sum_{j=1}^n(a_{j-1}-a_j)r^j+a_n r^{n+1}\).
If \(|r|<1\) the triangle inequality is strict; for \(|r|=1\) equality
forces \(r^n=r^{n+1}=1\) because the last two weights are positive.
But \(r=1\) is not a zero. Thus (1) has nonzero numerator and denominator,
and \(R\ne0\).

## 2. Exact all-depth local estimates at every p > n

Normalize valuations by \(v(p)=1\) and extend to a finite unramified
extension of \(\mathbb Q_p\) that contains the \(n\)-th roots of unity.
List **all geometric** nonidentity \(n\)-th roots \(z_i\) for which
\(P(z_i)\) vanishes modulo \(p\), using one label for each distinct root.
Let \(a_i=v(P(z_i))>0\) and \(b_\ell=\#\{i:a_i\ge\ell\}\).
In particular a Frobenius orbit of residue degree \(f\) has \(f\)
labels of the same depth; no linear splitting assumption is needed.

At \(z_i\), \(P'=nG_n\) vanishes exactly, and
\(P''(z_i)=n^2 z_i^{n-1}/(z_i-1)\) is a unit. Thus the reduction has
precisely the double root \(\bar z_i\). Coprime monic Hensel lifting
gives a degree-two factor \(Q_i\) with that reduction and complementary
factor \(H_i\) whose value at \(z_i\) is a unit. The factors for all
selected labels are jointly disjoint. In coordinates \(X=z_i(1+x)\)
write their monic versions as
\[
 Q_i(z_i(1+x))=z_i^2(x^2+c_{1i}x+c_{0i}).
\]
Evaluating \(P=Q_iH_i\) and its derivative gives
\[
 v(c_{0i})=a_i,\qquad
 c_{1i}=-z_i c_{0i} H_i'(z_i)/H_i(z_i),\qquad v(c_{1i})\ge a_i .
\]
Both roots of each normalized quadratic lie in the maximal ideal
after allowing a ramified splitting extension, by monicity and the
reduction \(x^2\).

### Self-pair: exact except at one residue

The two roots in a single block have product
\(z_i^2(1-c_{1i}+c_{0i})\). Their pair contributes exactly
\(v(c_{0i}-c_{1i})\) to \(v(E_2)\), since \(n\) is a unit and
\(v((1+y)^n-1)=v(y)\) for \(v(y)>0\). This is at least \(a_i\).
Moreover reduction of \(P=Q_iH_i\) near \(z_i\) gives
\(H_i'/H_i=P'''/(3P'')\) modulo \(p\). Direct differentiation of \(G_n\)
shows
\[
   1+z_i H_i'(z_i)/H_i(z_i)
       \equiv \frac{n z_i-(n+2)}{3(z_i-1)}\pmod p .
\]
Thus the self-pair contributes **exactly \(a_i\)** except potentially at
the single residue \(z_i\equiv(n+2)/n\), where it contributes more.

### Cross pair: exact leading term and exact test for excess

For a pair of blocks write their normalized quadratics as
\(x^2+bx+c\), \(x^2+Bx+C\), and let
\[
 K=1-B+C,\quad \Delta_0=C-Kc,\quad \Delta_1=-B+2C-Kb .
\]
The four cross terms contribute the valuation of
\[
                 D_{ij}=\Delta_0^2-b\Delta_0\Delta_1+c\Delta_1^2.  \tag{2}
\]
To verify, for a root \(x\) of the first block and a root \(y\) of the second,
\((r_i r_j)^n-1=((1+x)(1+y))^n-1\) because \((z_i z_j)^n=1\);
raising to the \(n\)-th power does not change the valuation of
\((1+x)(1+y)-1\). The product over the two \(y\)'s is
\((1+x)^2[(-x/(1+x))^2+B(-x/(1+x))+C]\).
This equals \(Kx^2+(-B+2C)x+C\); evaluating at the two \(x\)'s makes
it the product of \(\Delta_1 x+\Delta_0\), yielding (2).
No choice between the two algebraic roots is needed.

If \(m=\min(a_i,a_j)\) then \(v(\Delta_0),v(\Delta_1)\ge m\).
In (2) the last two terms have valuation at least \(3m>2m\);
\(\Delta_0\equiv C-c\pmod {p^{m+1}}\) as \(K-1\) has valuation
at least \(a_j\). Thus **the cross contribution is at least \(2m\),
and equals \(2m\) if and only if \(C\not\equiv c\pmod {p^{m+1}}\)**.
In particular it is exact for unequal depths. At equal depths the
only source of extra cross valuation is a match of the first
nonzero normalized quadratic constant terms. This is a local
pair identity, not an assertion that distinct critical values
always have different leading digits.

All other roots of \(P\) are also integral here, so the remaining
pair factors in \(E_2\) have nonnegative valuation. They can add
extra contributions even if neither root is a selected critical
root. Thus
\[
 \begin{split}
  v_p(R)&=\sum_i a_i,\\
  v_p(E_2)&\ge \sum_i a_i+2\sum_{i<j}\min(a_i,a_j)
             =\sum_{\ell\ge1} b_\ell^2 .
 \end{split}                                                       \tag{3}
\]
For \(R\) use the monic resultant with \(G_n\) and its simple roots.
The energy on the right is precisely the actual tame self-tensor
of the whole harmonic quotient (CRT across the actual conductor
factors, or equivalently the \(f\)-weighted unramified orbit layers
in #373/#397). Thus one compound, the \(b=1,J=1\) instance of #441,
bounds **all** those tensor valuations and all cross-cut parts,
rather than testing only a first layer or building a certificate
for each possible count.

## 3. Collision-only divisibility and a private-sector criterion

For a nonzero rational number integral away from primes \(\le n\),
write \((\cdot)_{>n}\) for the positive integer recording just the
valuations at primes \(>n\). Set
\[
       B_{\rm coll}=(E_2)_{>n}/(R)_{>n}.
\]
This is an integer by (3). At each \(p>n\),
\[
       v_p(B_{\rm coll})\ge2\sum_{i<j}\min(a_i,a_j)
                            \ge 2\sum_{i\ne i_{\max}}a_i .          \tag{4}
\]
For the last inequality consume the pairs with one deepest label.
At a prime with \(v_p(R)>v_p(B_{\rm coll})\) there is therefore a
unique deepest geometric label; it has residue degree one.
At any prime dividing \((R)_{>n}\) but not \(B_{\rm coll}\) there is
only one geometric label in *all* layers. This is an actual
private split-prime sector. If the discriminant were square
at the given odd square degree, its depths here would all be
even.

All of \(B_{\rm coll}^2\) can be computed using (1) and \((R)_{>n}^2\).
Starting with \((R)_{>n}\), repeatedly divide by the gcd with that
fixed integer until coprime. Call the result \(W\).
If \(W\) is nonsquare, some \(p>n\) has odd full critical valuation
and there is exactly one geometric root at it. For odd squares
this is an actual discriminant witness: the factors of \(n\) and
the rational leading normalizations at \(p>n\) are units, and the
global sign is positive. This uses two degree-\(n\) resultants for
(1), a single critical resultant and integer gcds; there is no
factorization of large numerators or exponential exterior matrix.
It need not outperform an exact harmonic Smith computation.

A simple exclusion solely from \(p\mid E_2\) could not distinguish
one coordinate from many. The **normalized quotient** in (4)
does, and retains the entire depth rather than only a support
flag. It can overestimate collisions because of the exceptional
self-pair, matched cross constants or noncritical pair factors.
For example at actual \(n=9,p=13\) there is no critical zero at all
but \(v_{13}(E_2)=1\). This is a precise obstruction to claiming
that the raw compound determinant is literally the exact
critical Smith energy. There is no established uniform upper on
\(B_{\rm coll}\)'s size that would yield nonsquareness pointwise,
and even removing all collisions leaves possibly even depths
at genuinely private split roots. No new solved degree or
formal endpoint is claimed.


## 4. An exact replacement: the derivative power polynomial

There is a better transform if the purpose of (4) is to identify
true collisions, not to examine interaction among the root products.
With the same companion matrix (C_P) of (P), put
[
 Q(Y)=detigl(YI-G_n(C_P)igr)=prod_{i=1}^n (Y-eta_i),
 qquad eta_i=G_n(r_i).
]
This is a degree-(n) characteristic polynomial over (mathbb Q);
all denominators are supported at (ple n). Its constant term in
absolute value is (|R|). At (p>n) the ordinary roots of (P)
outside the critical quadratic blocks all give (p)-adic **units**
(eta_i). This follows because a root of (Pmod p) not in the list
of §2 is not a root of (G_nmod p), including the root 1 if present.

For a selected block of depth (a>0), let (x) be either normalized
quadratic root. Its valuation is (a/2): if it were smaller, (x^2)
would be uniquely smallest in the equation; if greater, the constant
would be, as the linear coefficient has valuation at least (a).
Since (G_n) has a simple root at (z_i), its linear term in the
translated variable has unit coefficient, and all higher terms have
greater valuation. Thus the positive slopes in absolute value of the
Newton polygon of (Q) are **exactly two copies of (a_i/2) for each
geometric label**, including all unramified degree weights. In particular:

* A prime (p>n) has at least two genuine geometric labels precisely
  when it divides every one of the first four coefficients
  (Q_0,Q_1,Q_2,Q_3), since this tests multiplicity at least four of
  the zero root of (Qmod p).
* Consequently the gcd of the four coefficient numerators, stripped
  through (n), gives the **exact** collision prime support. Saturating
  ((R)_{>n}) by this gcd retains exactly the private split-prime
  sector, with no accidental exclusions. Unlike (4), it doesn't
  measure the specific reciprocal cross-pair excess. The same support
  alone can also be obtained from univariate subresultants of \(P,G_n\);
  the extra datum here is the full depth polygon.
* The entire actual Smith profile of the critical quotient at (p>n)
  is obtained by taking half of each positive slope's multiplicity
  and doubling its absolute value. It does not require computing
  the individual (R_d), prime ideals, or a local Smith matrix.

### An exact content instead of a collision upper bound

Define a polynomial with rational coefficients
[
 mathcal S(Z)=operatorname{Res}_Y
       igl(Q(Y),(-Z)^n Q(-Y/Z)igr)
      =prod_{i,j}(eta_i+Zeta_j).
]
The right side includes all ordered pairs and is nonzero
((eta_i
e0) in characteristic zero). After clearing its
denominators with primes (le n), take the coefficient gcd and
keep its (p>n) part. Gauss multiplicativity of the minimum
coefficient valuation follows by scaling to valuation zero in a
finite splitting extension and reducing over its residue field.
At one pair the minimum is (min(v_p(eta_i),v_p(eta_j))); the
zero valuations add nothing. Hence the valuation of the retained
content is exactly
[
 sum_{i,j}min(v_p(eta_i),v_p(eta_j))
   =2sum_{ellge1} b_ell^2 .
]
In particular this content is the **square of the exact above-degree
Smith energy**. It is not necessary to construct this symbolic
degree-(n^2) polynomial to recover that integer.

### Whole above-degree squareclass without factoring or Smith

Here is a direct algorithm using the coefficients (Q_j). Strip
primes through (n) from the absolute numerators and keep zeros
separately. Find a basis of pairwise coprime integers (w>1),
with nonnegative exponent vectors (the gcd-free technique used for
actual conductor norms in #422) expressing each nonzero stripped
numerator as a product of powers of the basis elements. To construct it,
repeatedly replace any two distinct noncoprime bases (x,y) by
(x/g,y/g,g), (g=gcd(x,y)), distribute their exponent vectors, delete
ones and merge identical bases. Each split decreases the product of
the distinct current bases by a factor at least two; this terminates
without integer factorization. Every (pmid w) has coefficient
valuation vector equal to the exponent vector for (w), multiplied by
(v_p(w)). Thus use one ordinary rational Newton polygon per basis
element, ignoring zero coefficients.

List each positive absolute slope (
ho) of a basis polygon
half as often as its segment length, in decreasing order. This is
possible because any (pmid w) scales the same polygon and has the
paired slopes proved above. For the (j)-th entry multiply
(w^{2
ho}) into output factor (s_j), padding with ones.
This is an **integer**, computed by integer root and powering:
(2
ho,v_p(w)) is an exact nonnegative integer for every (pmid w),
so the reduced denominator of (2
ho) divides each exponent in (w).
The resulting factors satisfy (s_{j+1}mid s_j), and their valuations
are the actual above-degree geometric depths in descending order.
Thus (prod_j s_j=(R)_{>n}). With (j=0) the deepest entry, the exact
above-degree energy is (prod_j s_j^{2j+1}) (the (j)-th label is
the minimum in (2j+1) ordered pairs), and the alternating quotient
of even (j) factors by odd (j) factors is an integer of the same
squareclass as ((R)_{>n}), as in #402–#410. The new point is
recovering **all of these exact data** from a derivative characteristic
polynomial and rational Newton polygons, not replacing the known
parity compression itself. The coefficient matrices grow with (n);
this is not a feasible computation at arbitrary enormous degrees.

This exact selector still leaves a hard problem: there is no universal
proof that the genuine isolated sector has an odd depth, nor that
the collided sector must give an odd total valuation if it doesn't.
The transformation gives exact quantities with which those
alternatives can be attacked. It cannot justify treating even
split depths as impossible.

## Replay

- `python3 Yamamura/Research/check_compound_depth_energy.py` (Python
  3.12 / SymPy 1.14): exact tame Hensel factors, Newton-trace power
  polynomials, independent reciprocal resultants and cross-resultant
  identities, full rational factorization-free private-sector test at
  hard \(n=25\). Above degree \(p=31\) gives two nonconjugate roots 2,4
  of depth one, raw exponent two and compound exponent four. At
  \(p=751\) the sole root 80 has depth one, raw and compound exponents
  one; it survives the exact quotient. The n=1089,p=2179 control
  is fully split but not in the hard quarter, and checks local blocks
  rather than the full rational determinant. At actual n=165,p=353
  the root 185 has depth one but its self-pair contributes depth two,
  verifying the distinguished-root exception. Independent exact rational
  derivative transforms and gcd-basis reconstructions at n=9,25,49,
  modular Newton comparisons with direct Hensel lift depths, and
  symbolic Gauss-content controls. The known #433 nonsplit cell
  n=21,p=41 has one irreducible quadratic critical factor and the
  complete geometric depth list [1,1]. The exact n=25 selector also retains
  p=751 and deletes the shared p=31, without factoring either norm.
- `lake exe cache get`, `python3 -m unittest discover -s tests`,
  `python3 scripts/verify.py`. Lean kernel scope: the general
  symmetric product identity, the exact rooted quadratic cross term,
  distinguished-numerator identity, finite common-layer minima, and
  exact trailing-coefficient zero-label counting including the
  four-coefficient double-label collision criterion.
  Hensel, number-field and actual determinant bridges are prose.
  No Target, Result, proof graph, workflow or verifier edits.

## Lean verification status

`Yamamura.Research.CompoundDepthEnergy` compiles under Lean 4.36 and is kernel-checked: ordered reciprocal products as diagonal times squared unordered pair products, exact quadratic cross-resultant identity — the depth-energy compound core, and the distinguished self-pair numerator `n·z−(n+2)`. Registered as graph node `compound-depth-energy-input`. Hensel, Newton, Gauss content and number-field bridges remain unformalized.
