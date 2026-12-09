# Pointwise prime-size and depth budgets for the high-conductor surplus

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1)
([scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7553547965)),
[#430](https://github.com/porarrirr/yamamura-conjecture/pull/430) (geometric capacity),
[#69](https://github.com/porarrirr/yamamura-conjecture/pull/69) /
[#253](https://github.com/porarrirr/yamamura-conjecture/pull/253) (relative-lift exclusion),
[#447](https://github.com/porarrirr/yamamura-conjecture/pull/447) and
[#449](https://github.com/porarrirr/yamamura-conjecture/pull/449) (mass lower bound).
Mathematical research; target/exploration.

For the actual polynomial \(F_n=1+\sum_{j=1}^n X^j/j\), put
\(G_n=(X^n-1)/(X-1)\), \(L=\operatorname{lcm}(1,\ldots,n)\), and
\(R_d=|N_{\mathbf Q(\zeta_d)/\mathbf Q}(LF_n(\zeta_d))|\) for \(d\mid n,d>1\).
As in #447, let \(E_d\) be its norm after stripping the common conjugate
ideal. For an odd square \(n\), take the high block \(B\) of #449:
\(d\mid n, d>1, n/d<Y\) with
\(Y=\exp(3(\log\log n)(\log\log\log n))\) for large \(n\).
Form \(X,Z\) by multiplying the \(E_d\) in \(B,B^c\), respectively,
and deleting all primes dividing \(n\); set \(U=X/\gcd(X,Z)\).
The lower bound of #449 is
\(\log U\ge(1/\pi^2-o(1))n\varphi(n)\), independent of whether the
discriminant is square. When \(n=q^2\) with \(q\) prime,
\(B=\{q^2\}\) eventually and \(\log U\ge(1/8-o(1))n^2\).

## 1. A finite logarithmic budget for first layers

At an unramified rational prime \(p\nmid n\), list the positive unpaired
prime-ideal depths \(a_i\) of the \(E_d\), \(d\in B\), with residue degrees
\(f_i\). Thus \(v_p(X)=\sum_i f_i a_i\) and \(0\le v_p(U)\le v_p(X)\).
Let
\[
 \kappa_p=\sum_i f_i,\qquad
 S(P)=\sum_{\substack{p\le P\\p\nmid n}}\kappa_p\log p.
\]
This is a count of actual first layers, not a bound on arbitrary depth.
Each orbit still present after stripping must already be singular in
the original \(R_d\); different conductors have disjoint primitive roots.
Therefore \(\kappa_p\) is bounded by the total geometric root count of
\(LF_n\) on the nonidentity \(n\)-th roots in characteristic \(p\).

For \(p\le n\), put \(e=\lfloor\log_p n\rfloor\) and \(m=\lfloor n/p^e\rfloor\).
The reduction of \(p^eF_n\), up to an unimportant scalar unit, is
\(H_m(X^{p^e})\), where \(H_m(T)=\sum_{j=1}^m T^j/j\) has nonzero leading
coefficient and \(1\le m<p\). This is because only indices with maximal
denominator valuation \(e\) survive. The Frobenius power permutes the
\(n\)-th roots and \(H_m(T)/T\) has degree \(m-1\). Thus independently of
the choice of block,
\[
             \kappa_p\le m-1\le n/p .
\]
In particular the **sum over all below-degree primes**, not just one band, is
\[
             S(n)\le n\sum_{p\le n}\frac{\log p}{p}=O(n\log n).   \tag{1}
\]
Here and below the usual Chebyshev bound
\(\vartheta(x)=\sum_{p\le x}\log p=O(x)\) suffices for the prime sums.

For \(p>n\) the factor \(L\) is a unit. Apply the single geometric-fibre
case of [#430, §1](https://github.com/porarrirr/yamamura-conjecture/pull/430)
to \(F_n\) and the fibre \((F_n(x),x^n)=(0,1)\). This gives
\(\kappa_p\le K(n)\), where the exact bound (for \(n\ge4\)) is
\[
 t=\lfloor(4n)^{1/3}\rfloor,\quad A=\lfloor t^2/4\rfloor,\quad
 T=\lfloor3t/2\rfloor-1,\quad K(n)=\lfloor(A-1+nT)/(2A)\rfloor.
\]
We use only \(K(n)=O(n^{2/3})\), uniformly in \(p>n\).
For clarity, the finite-field method imposes vanishing through order \(2A-1\)
on a triangular vector space of monomials \(X^a Z^b Y^c\) with
\(a<A,\ c<t,\ b+c\le T\). There are strictly more unknowns than constraints,
and substitution \(Z=X^n,Y=F_n(X)\) is injective by the truncated
exponential and Hermite-jet argument. The differential operator
\(X(1-X)\partial_X+n(1-X)Z\partial_Z+X(1-Z)\partial_Y\) intertwines this
substitution with \(X(1-X)d/dX\); the resulting nonzero polynomial of degree
at most \(A-1+nT\) has multiplicity \(2A\) at all the counted roots.
This is a bound over the algebraic closure, so it counts all degree
weights, not merely split roots.

Consequently for every \(P\ge n\),
\[
 S(P)\le
 \sum_{\substack{p\le n\\p\nmid n}}(m_p-1)\log p+
       K(n)(\vartheta(P)-\vartheta(n))
       =O(n\log n+n^{2/3}P).                                    \tag{2}
\]

## 2. A further prime-square saving

Let \(n=q^2\) for an odd prime \(q\), and take only the upper conductor
\(d=q^2\). If \(p\mid R_{q^2}\), then \(p\ne q\) and the known relative
lift condition is
\[
             p^{q-1}\equiv1\pmod{q^2}.                          \tag{3}
\]
Here is an independent quick proof of the needed specialization.
At \(p=q\) the leading band is a monomial unit. If \(p\le n,\ p\ne q\),
then \(m=\lfloor n/p^e\rfloor<q\): for \(p<q\) use \(m<p\), and for
\(p>q\) use \(m\le n/p<q\). Each support orbit therefore has degree
\(<q\). The order of \(p\) modulo \(q^2\) could be divisible by \(q\)
only if it were at least \(q\), so (3) follows.

For \(p>n\), if the order were divisible by \(q\), its Frobenius subgroup
modulo \(q^2\) would contain the subgroup of order \(q\). Any root of
\(F_{q^2}\) of primitive order \(q^2\) would bring all \(q\) roots of
\(X^q-\alpha\) along, where \(\alpha\) is its \(q\)-th power, of order \(q\).
Reducing \(F_{q^2}\) modulo \(X^q-\alpha\), the coefficients of
\(X^i\) for \(1\le i<q\) would give
\(\sum_{j=0}^{q-1}\alpha^j/(i+qj)=0\).
The rational function \(\sum_{j=0}^{q-1}\alpha^j/(T+qj)\) has
numerator of degree at most \(q-2\) by \(\sum \alpha^j=0\).
Its denominators are nonzero at the \(q-1\) distinct points
\(1,\ldots,q-1\) since \(p>q^2\). The numerator would vanish identically,
contradicting the nonzero residue \(\alpha^j\) at each distinct pole.
Thus the order is prime to \(q\), which proves (3).

There are exactly \(q-1\) residue classes satisfying (3), by unique
lifting of the \(q-1\) simple roots modulo \(q\). Up to \(P\), they
contain at most \((q-1)(\lfloor P/n\rfloor+1)\) integers, even before
requiring primality. Only these classes can contribute to the upper block.
Thus
\[
 S(P)\le
 \sum_{\substack{p\le n\\p\nmid n}}(m_p-1)\log p+
 K(n)(q-1)(\lfloor P/n\rfloor+1)\log P
       =O(n\log n+n^{1/6}P\log P)\quad(P\ge n).                  \tag{4}
\]
The second bound applies to \(B=\{q^2\}\) for every \(q\), and hence to
#449's choice for all sufficiently large \(q\).
No prime distribution in arithmetic progressions is assumed.

### Composite lift sparsity and the prime-power block

The same interpolation gives a useful bound for any high conductor \(d\),
not only \(q^2\). For \(p>n\) let \(r_d=\operatorname{rad}(d)\),
\(b=\operatorname{ord}_{r_d}(p)\), \(g=\gcd(d,p^b-1)\), and \(J=d/g\).
If \(p\mid R_d\), then
\[
                                J<\sqrt n.                     \tag{4a}
\]
To see this, for every odd \(\ell^a\parallel d\), the order of \(p^b\)
modulo \(\ell^a\) is
\(\ell^{a-\min(a,v_\ell(p^b-1))}\) by LTE.
Thus \(p^b\) generates the entire subgroup of the \(J\) residues
\(1+g t\bmod d\). Applied to a primitive common root \(\zeta\), its
Frobenius orbit contains all roots of \(X^J-\alpha\) with
\(\alpha=\zeta^J\), of order \(g>1\).
Put \(m'=n/J\). If \(J\ge\sqrt n\), all \(J-1\) nonconstant rows give
zeros \(1,\ldots,J-1\) of
\(\sum_{j=0}^{m'-1}\alpha^j/(T+Jj)\).
Its numerator has degree at most \(m'-2\) and is nonzero, as follows
from \(\alpha^{m'}=1,\alpha\ne1\) and the nonzero residues at the poles.
Since \(J-1\ge m'-1\), this is a contradiction.
This recovers the needed weaker part of #253 by the same Cauchy reasoning.

Write \(r=\operatorname{rad}(n)\), \(\lambda=\operatorname{lcm}_{\ell\mid r}(\ell-1)\),
and \(C_r=\varphi(r)\prod_{\ell\mid r}\ell^{v_\ell(\lambda)}\le r^2\).
Here \(\varphi(r)=\prod_{\ell\mid r}(\ell-1)\).
For each \(d\in B\), every such supporting \(p>n\) satisfies
\(p^\lambda=1\bmod M\) for some \(M=d/J>\sqrt n/Y\), by (4a).
For any divisor modulus \(M\mid n\), the number of these solutions
modulo \(M\) is at most \(C_r\), from the cyclic groups at odd prime
powers and the Chinese remainder theorem.
Covering all choices of \((d,M)\) by \(\tau(n)^2\) pairs and using \(P\ge n\)
gives the additional bound
\[
  S(P)=O\left(n\log n+
    C_r\tau(n)^2Y\, n^{1/6}P\log P\right).                       \tag{4b}
\]
One may always take the smaller of (2) and (4b).
For example, uniformly if \(\operatorname{rad}(n)\le n^\rho\)
with fixed \(0\le\rho<1/4\), the admissible exponent for the cutoff is
\(11/6-2\rho-\epsilon\), whenever this is still at least \(1\).
Indeed \(\tau(n)^2Y=n^{o(1)}\); the standard divisor bound follows by
absorbing the \(a+1\) terms into \(p^{\eta a}\) at every sufficiently large
prime, leaving only finitely many small prime constants.

For the entire near-top block of a prime power \(n=q^{2h}\), choose
\(b_*=\min_{d\in B}v_q(d)\). By (4a) the defect is \(q^u\) with \(u\le h-1\),
so all supporting \(p>n\) satisfy \(p^{q-1}=1\bmod q^{b_*-h+1}\).
This single modulus has only \(q-1\) eligible residues, with density
at most \(q^{h-b_*}<Y/\sqrt n\). For large \(n\), \(b_*>h\), and the
modulus is at most \(n\). Thus the sharper uniform prime-power estimate is
\[
                    S(P)=O(n\log n+Y\, n^{1/6}P\log P).         \tag{4c}
\]
The coefficient \(Y\) is \(n^{o(1)}\); the prime-square formula (4)
does not need it.


## 3. Actual depth versus prime-size dichotomy

For any integer \(D\ge1\) set
\[
 M_{>D,\le P}=\sum_{\substack{p\le P\\p\nmid n}}\log p
                     \sum_i f_i(a_i-D)_+,\qquad
 U_{>P}=\prod_{p>P}p^{v_p(U)} .
\]
A finite theorem, valid without squareness, is
\[
                 \log U\le D S(P)+M_{>D,\le P}+\log U_{>P}.      \tag{5}
\]
Use \(a_i\le D+(a_i-D)_+\) at each coordinate, then
\(v_p(U)\le\sum_i f_i a_i\). Combining (5) with (2) and #449 gives,
for every fixed \(0<\epsilon<1/3\),
\[
 \begin{split}
 P=n^{4/3-\epsilon},\quad D=\lfloor n^{\epsilon/2}\rfloor:\qquad
 M_{>D,\le P}+\log U_{>P}
       \ \ge\ (1/\pi^2-o(1)) n\varphi(n).
 \end{split}                                                    \tag{6}
\]
Indeed the clipped term is \(O(n^{2-\epsilon/2}+n^{1+\epsilon/2}\log n)\),
and \(n/\varphi(n)=O(\log\log n)\) by
[Rosser–Schoenfeld, Theorem 15](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-6/issue-1/Approximate-formulas-for-some-functions-of-prime-numbers/10.1215/ijm/1255631807.full).
For prime square \(n=q^2\), (4) instead gives, for every fixed
\(0<\epsilon<5/6\),
\[
 \begin{split}
 P=n^{11/6-\epsilon},\quad D=\lfloor n^{\epsilon/2}\rfloor:\qquad
 M_{>D,\le P}+\log U_{>P}
       \ \ge\ (1/8-o(1)) n^2 .
 \end{split}                                                    \tag{7}
\]
The additional logarithm in (4) is negligible for these power cutoffs.
With (4c) the same cutoffs hold for every odd prime-power square, with
lower bound \( (1/8-o(1))n\varphi(n)\) in (7). With (4b), for composite
roots satisfying \(\operatorname{rad}(n)\le n^\rho\) as above one can use
\(P=n^{11/6-2\rho-\epsilon}\) and the same depth
\(D=\lfloor n^{\epsilon/2}\rfloor\) in (6), with its original
\(n\varphi(n)\) mass scale.

In particular, either the actual unpaired surplus has a prime larger than
the displayed \(P\), or some surviving prime-ideal depth is larger than
\(D\); the summed log mass in those alternatives is quantified.
For the cutoff \(P=n\), the absence of any prime \(>n\) in \(U\) would
force maximal surviving depth at least
\(\gg \varphi(n)/\log n\), by (1) and (5) with zero excess.
These are statements about supports and depths, not yet odd valuations.

## 4. Which even mechanisms remain below the cutoffs?

Under the hypothetical square discriminant, \(U\) and its prime sectors
are squares. For \(p\nmid n\), the two non-repetition terms of #449's
even budget have total rational valuation cost
\[
 2\sum_{i:\,a_i\ {\rm odd}}\lfloor f_i/2\rfloor
       +2\left\lfloor
          \#\{i:a_i,\ f_i\ {\rm both\ odd}\}/2
         \right\rfloor
 \ \le\ \sum_{i:\,a_i\ {\rm odd}} f_i\ \le\ \kappa_p.             \tag{8}
\]
This includes even residue weights and pairings between odd coordinates;
it does **not** include the repeated-depth term
\(2\sum_i f_i\lfloor a_i/2\rfloor\).
Thus over the whole \(p\le P\) sector the non-repetition mechanisms
have total log budget at most \(S(P)=o(n\varphi(n))\) for (6), or
\(o(n^2)\) for (7), **regardless of arbitrarily deep lifts**.
Below these large thresholds substantial mass can persist only through
repeated depth, not by accumulating many shallow even-orbit contributions.

The outstanding obstruction is now specific: bound deep repeated mass at
or below these thresholds, and control the surviving even mass above them,
or produce a separate odd row. No such upper bound, witnessed odd valuation,
or complete theorem is claimed. In particular a genuinely large prime factor
could still occur at even depth, or with multiple active coordinates.
No Target, Result, proof graph, workflow, verifier or route changes.

## Replay and proof status

- `python3 Yamamura/Research/check_depth_prime_size.py`
  (Python 3.12.16 / SymPy 1.14.0). Includes whole-normalized-coefficient
  gcds, exact norm/ideal-index controls, actual upper support in allowed
  residue classes, and literal Teichmüller lifts to check a hard case
  of depth two (not asserted to belong to the high block): n=13225,
  d=5, p=11, the root 9 has depth 2 while its inverse has depth 0.
  This is a control that repeated depth cannot simply be dropped.
- `lake exe cache get`; `python3 -m unittest discover -s tests`;
  `python3 scripts/verify.py` (Lean / Mathlib 4.36.0).
  Kernel scope: finite truncation, odd-slot and residue-count arithmetic,
  the nonvanishing Cauchy numerator, and specialization to actual block-row
  denominators in characteristic greater than the degree. The next formal
  goal is connecting these rows to the cyclotomic Frobenius fibre, then
  verifying the geometric rank and global prime sums. The prime-field
  Stepanov argument and #449 asymptotic lower bound remain prose inputs.

## Lean verification status

`Yamamura.Research.DepthPrimeSize` compiles under Lean 4.36 and is kernel-checked: clipped depth budgets `∑ f·a ≤ D·∑f + ∑ f·(a−D)`, odd-slot first-layer mass bounds `∑ f·(a%2) ≤ ∑ f` regardless of depth, even-budget non-repetition splits, and residue-window cardinality. Registered as graph node `depth-prime-size-input`. Cyclotomic fibre bridges, Stepanov capacity, and prime-sum estimates remain unformalized.
