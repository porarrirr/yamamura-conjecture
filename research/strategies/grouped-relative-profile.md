# Relative parity across different parents: a grouped gcd criterion

For [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870), graph node
**odd-prime-witness**. This is a binary polynomial result used with
[#879](https://github.com/porarrirr/yamamura-conjecture/pull/879)
and [the doubled field-size bound](doubled-relative-visibility.md).
It is not a proof of the existence of an actual odd place.

Let $q\ge5$ be prime, $N=qM$, $q\nmid M$, $M>0$, and
$M_o$ the odd part of $M$. Put $t=\operatorname{ord}_{M_o}(2)$
(with $t=1$ for $M_o=1$), $s=\operatorname{ord}_q(2)$,
$g=\gcd(s,t)$, and $H=\langle 2^t\rangle\subset\mathbf F_q^\times$.
Over $\mathbf F_2$, set
$$
 \Psi(T)=\sum_{j=0}^{q-1} T^{jM},\qquad
 b(T)=\sum_{i=0}^{q-1} T^i B_i(T^q),\quad \deg b<N.
$$
Let $r$ be the number of nonzero $B_i$. These are occupied classes
modulo **$q$**, not parent fibres (which are indexed modulo $M$).

**Claim.** Under any one of the following hypotheses,
$$
 \gcd(b,\Psi)=1\quad\Longleftrightarrow\quad
 \gcd(X^{M_o}-1,B_0,\ldots,B_{q-1})=1.
$$

1. $H$ contains an arithmetic progression of length $r$ with nonzero
   step modulo $q$.
2. $H$ has index two, and $r^2<q$. If $q\equiv3\bmod4$, it suffices
   that $r(r-1)+1<q$.
3. $r\le4$, $s$ even, and either $g=1$ or $g=2$ with $s\equiv2\bmod4$.

A singleton class is sufficient for the right hand side, but not needed.
No sparsity assumption is needed for the forward implication.

## Reduction to independence

Work in an algebraic closure of $\mathbf F_2$. The roots of $\Psi$ are
exactly $\lambda=\alpha\beta$, with $\alpha$ of order $q$ and
$\beta\in\mu_{M_o}$: $\lambda^M$ must be a nontrivial $q$th root,
and $q$ and $M_o$ are coprime. Repeated factors when $M$ is even do not
affect coprimality. Now
$$
 b(\lambda)=\sum_i \alpha^i c_i,\qquad
 c_i=\beta^i B_i(\beta^q)\in L=\mathbf F_{2^t}.
$$
Since $\beta\mapsto\beta^q$ permutes $\mu_{M_o}$, a common root of the
grouped polynomials gives a common root of $b,\Psi$. Conversely it suffices
that any at most $r$ distinct powers of $\alpha$ are independent over $L$.

**Progressions.** If $\sum_i c_i\alpha^i=0$, the same identity holds with
$\alpha$ replaced by $\alpha^h$ for every $h\in H$, by the $L$-Frobenius.
Use the progression $a+jd$ for $0\le j<r$. The corresponding columns have
entries $\alpha^{ia}(\alpha^{id})^j$. The first as many rows as there are
columns give a Vandermonde matrix times nonzero column scalars; $d\ne0$
makes the nodes distinct.

**Index two.** This is the quadratic-residue-code square-root argument;
here is a proof including the zero-sum case. Suppose the nonzero vector
$c=(c_i)_{i\in\mathbf F_q}$ has Fourier transform
$\widehat c(h)=\sum_i c_i\alpha^{hi}$ vanishing for $h\in H$, the nonzero
quadratic residues. Write $w\le r$ for its weight.

If $\widehat c(0)\ne0$, multiply $C(X)=\sum_i c_i X^i$ by $C(X^u)$
modulo $X^q-1$, with $u$ a quadratic nonresidue. The product vanishes at
all nontrivial $q$th roots and not at 1, so is a nonzero multiple of
$1+X+\cdots+X^{q-1}$. Its support thus has size $q\le w^2$. When $-1$
is a nonresidue, choose $u=-1$; all diagonal terms have exponent zero,
giving $q\le w(w-1)+1$.

If $\widehat c(0)=0$, cyclically translate until $c_0\ne0$; this only
multiplies each Fourier component by a unit. Set $d_0=0$ and
$d_j=c_{-1/j}$ for $j\ne0$. Its weight is $w-1$ and $\widehat d(0)=c_0$.
For $h\in H$, Fourier inversion gives
$$
 \widehat d(h)=\frac1q\sum_{b\notin H,\ b\ne0} \widehat c(b)
                 \sum_{j\ne0}\alpha^{hj+b/j}.
$$
The involution $j\mapsto b/(hj)$ pairs equal terms and is fixed-point
free since $b/h$ is nonsquare. Terms cancel in characteristic two. This
vector therefore has the same Fourier zeros and nonzero augmentation,
reducing to the preceding case and contradicting the size hypothesis.

**Four classes.** Let $K=\mathbf F_{2^s}$ and $E=K\cap L=\mathbf F_{2^g}$.
Independence of powers of $\alpha$ over $E$ persists over $L$, since
$[KL:L]=\operatorname{lcm}(s,t)/t=s/g=[K:E]$. Under hypothesis 3,
$x\mapsto x^{2^{s/2}}$ inverts $\alpha$ and every element of $E^\times$.
Each nonzero term $u=c\alpha^i$ of a proposed $E$-relation is thus
inverted; its cube is $\alpha^{3i}$, distinct for distinct indices because
$q\ge5$. Two terms cannot sum to zero. If $u+v=w$, applying inversion gives
$uv=w^2$, hence $(u/w)^2+(u/w)+1=0$, contrary to distinct cubes. If
$u+v=w+z$, the common sum is nonzero and inversion gives $uv=wz$.
The unordered pairs coincide by their quadratic polynomial, again impossible.
The one-term case is immediate.

## Application and controls

For the upper layer of [#879](https://github.com/porarrirr/yamamura-conjecture/pull/879),
$M=(q-1)/(2f)$ with odd $f=\operatorname{ord}_{q^2}(p)$ and $q\nmid f$.
Apply the criterion to its actual binary parity profile.
When the doubled bound gives nonzero relative word $D$, the relation
$\Psi D=0$ and Bézout show $bD\ne0$ if the grouped gcd is 1.
Reversing the coordinate direction preserves coprimality because $\Psi$
is reciprocal. Under strict Q3 the same reciprocity mechanism therefore
forces a different rational prime with a nonconstant upper parity fibre.
Neither rational odd valuation nor the requisite first prime is proved.

Run **python3 Yamamura/Research/check_grouped_profile.py** (Python 3.12.16,
standard library). It checks all 3,936 admissible profiles under hypotheses
1 or 2 for $(q,M)=(5,2),(7,3),(7,1),(11,1)$, plus paired positive and
negative nonsingleton examples at $f=1$:

| $q$ | $M$ | longest progression in $H$ | index-two bound when applicable |
|---:|---:|---:|---:|
| 29 | 14 | 28 | — |
| 59 | 29 | 5 | 8 |
| 83 | 41 | 7 | 9 |
| 167 | 83 | 6 | 13 |
| 461 | 230 | 5 | — |

At the larger of these two lengths take every occupied row $1+X$;
the common factor $X+1$ obstructs the criterion. Replace the first row
by $1+X+X^2$ to obtain coprimality without any singleton. Outside the
bounds, $(q,M)=(7,3)$ and $b=1+T^3+T^9$ have grouped gcd 1 but nontrivial
full gcd. For $(29,14)$ the single row $B_0=1+X+X^3$ has odd weight but
divides $X^7-1$, so odd weight alone is not enough. These are synthetic
binary tests; no harmonic contact or universal witness is inferred.
