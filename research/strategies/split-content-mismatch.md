# Exact split complement to the inert content formula

Mathematical research on exploration node `target`, refs #1, [#476](https://github.com/porarrirr/yamamura-conjecture/pull/476), [#664](https://github.com/porarrirr/yamamura-conjecture/pull/664), [#689](https://github.com/porarrirr/yamamura-conjecture/pull/689), [#693](https://github.com/porarrirr/yamamura-conjecture/pull/693), [#765](https://github.com/porarrirr/yamamura-conjecture/pull/765), and [#788](https://github.com/porarrirr/yamamura-conjecture/pull/788).

[Registered scope and branch](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7652153134).
The exact rejected extension is recorded separately in
[the failure note](../failures/split-content-does-not-determine-ratio.md).

## Mathematical delta and limit

The inert formula in #788 leaves the quadratic split primes open. Here
their entire Hasse ratio is separated into the parity of the **actual
quadratic content** and an explicit residue character supported only on
inverse pairs whose two actual depths have different parity. Combining
the split and inert formulas gives a single Jacobi factor and a split
residual product.

This does not prove nonsquareness. The Jacobi factor is already forced
to be negative by #476 under the square hypothesis: it supplies exactly
the negative global ratio required by #689/#693. Therefore this coupling
leaves a residual product equal to **+1**, not a contradiction. Treating
the content factor as an additional obstruction would double-count the
same necessary sign. The ordered pair of Hasse invariants still contains
angular information not determined by their ratio.

Two previously known actual constant-one examples independently replayed
below have the same content parity and the same character of -1, but
opposite local ratios. Thus the split residual cannot be dropped even
for actual harmonic polynomials with locally square full discriminant.
These are controls of a uniform formula, not new degree coverage.

## 1. Setup and coherent pairing

Let $q$ be an odd prime with $q\equiv3\pmod4$, $e\ge1$, $n=q^{2e}$,
$L=\operatorname{lcm}(1,\ldots,n)$, and
$$
A(X)=L\left(1+\sum_{k=1}^n X^k/k\right),\qquad
G(X)=(X^n-1)/(X-1).
$$
Choose compatible primitive roots $\zeta_{q^i}$, and put
$$
K=\mathbb Q(\sqrt{-q}),\quad
C=\prod_{i=1}^{2e}N_{\mathbb Q(\zeta_{q^i})/K}(A(\zeta_{q^i})),\quad
W=N_{K/\mathbb Q}(C),\quad c=\operatorname{cont}_{\mathbb Z}(C)>0.
$$
The content is the gcd of the two coordinates in an integral basis;
equivalently $v_p(c)$ is the largest $t$ for which $C\in p^t\mathcal O_K$.

Fix an odd prime $p\ne q$ that splits in $K$. All Frobenius orbit degrees
$f_j$ in the nonidentity critical algebra are odd: the group
$(\mathbb Z/q^i\mathbb Z)^\times$ has exactly one factor of 2 in its
order, and a split $p$ lies in its subgroup of quadratic residues.
Inversion interchanges the two quadratic labels because $(-1/q)=-1$.

Pair all the residue orbits by inversion, at all conductor levels. Choose
the plus member of each pair by one fixed quadratic embedding of $K$.
This choice must be coherent across all pairs. Write $a_j,b_j$ for the
depths of $A$ on its plus and minus members, respectively, and let
$$
\beta=\left(\frac{-1}{p}\right),\qquad
\mu_j=\chi_p\big(N_{\mathbb F_{p^{f_j}}/\mathbb F_p}(1-x_j)\big),
$$
where $x_j$ represents the plus orbit. Every $x_j$ has odd order and is
different from 1. Zero depths are included; only finitely many summands
matter.

The two local depths of the quadratic element $C$ are
$$
D_p^+=\sum_j f_j a_j,\qquad D_p^-=\sum_j f_j b_j.
$$
Consequently $v_p(W)=D_p^++D_p^-$ and $v_p(c)=\min(D_p^+,D_p^-)$.

## 2. The exact split formula

Let $R_p$ be the ratio of the local Hasse invariants of the trace forms
with weights $A$ and $(1-X)A$. The tame trace calculation in #765 gives
$$
R_p=\prod_j\mu_j^{a_j}(\beta\mu_j)^{b_j}.
$$
Indeed
$$
1-x_j^{-1}=-x_j^{-1}(1-x_j),
$$
the norm of $x_j$ is a square because $x_j$ has odd order, and the norm
of -1 is -1 because $f_j$ is odd. Thus the marker on the inverse orbit
is exactly $\beta\mu_j$.

**Theorem.** If $v_p(W)$ is even, then
$$
\boxed{\quad R_p=\beta^{v_p(c)} E_p,\qquad
E_p=\prod_{a_j+b_j\ \mathrm{odd}}\mu_j.\quad}
$$
Only even valuation is needed, not a square angular unit. To prove it,
$$
R_p=\beta^{\sum b_j}\prod_j\mu_j^{a_j+b_j}.
$$
Since every $f_j$ is odd, $D_p^+\equiv\sum a_j$ and
$D_p^-\equiv\sum b_j\pmod2$. The hypothesis makes $D_p^+,D_p^-$ have equal
parity, hence $\min(D_p^+,D_p^-)\equiv\sum b_j\pmod2$. The formula follows.
No depth bound or restriction on the number of simultaneous contacts is
used.

The residual has a polynomial description. Let $J_p^+$ be the product
of the plus-orbit irreducible factors with $a_j$ odd, and let $J_p^-$ be
the inverse transports into the plus label of those with $b_j$ odd.
Both are squarefree. Then
$$
Q_p=\frac{J_p^+J_p^-}{\gcd(J_p^+,J_p^-)^2},\qquad
E_p=\left(\frac{Q_p(1)}p\right).
$$
Under the even-valuation hypothesis, $\deg Q_p$ is even. In particular
every nontrivial $E_p$ requires at least two mismatched inverse pairs.
A simultaneous global reversal of the quadratic labels preserves $E_p$:
it changes its individual markers by $\beta$, but their number is even.
Arbitrary independent reversals of individual pairs are not permitted.

## 3. Coupling all split and inert primes

The content $c$ is odd and prime to $q$. At 2, the largest dyadic
denominator term gives $A(X)\equiv X^M\pmod2$ for a power $M$ of 2;
all the critical values are units. At $q$, since $n=q^{2e}$,
$$
A(X)\equiv (L/n)X^n\pmod q,\qquad q\nmid L/n,
$$
so these values are again units.

At an inert odd $p\ne q$, #788 gives
$$
R_p=(-\beta)^{v_p(c)}.
$$
Since $(\frac{-q}p)$ is +1 at split primes and -1 at inert primes, the
content factor at either kind of prime is
$$
\beta^{v_p(c)}\left(\frac{-q}p\right)^{v_p(c)}
=\left(\frac qp\right)^{v_p(c)}.
$$
Therefore, if $W$ is square,
$$
\boxed{\quad
\prod_{p\ne2,q}R_p
=\left(\frac q c\right)
 \prod_{\substack{p\ne2,q\\p\ \mathrm{split\ in}\ K}} E_p.
\quad}
$$
All products are finite because the markers are 1 away from actual
critical-value support. The same identity holds on any finite set of
odd tame primes where $v_p(W)$ is even, replacing $c$ by its part
supported on that set.

Now suppose $n$ is in strict Q3: $3M/2<n<7M/4$, where $M$ is its
largest dyadic power from below. The exact prime-power sign equation
of #689 says
$$
\prod_{p\ne2,q}R_p=-1.
$$
Using this earlier equation avoids any need to infer a ramified trace
Gram computation from a tame formula. Its omitted $q$ contribution is
trivial directly: at every conductor $q^i$, the unit $A(\zeta_{q^i})$
reduces at the sole ramified place to $L/n$, while $1-\zeta_{q^i}$ is
a uniformizer. The odd-place Hilbert symbol is $(\frac{L/n}q)$; the
$2e$ identical factors multiply to +1. Complex places contribute +1.

Under the same square hypothesis, #476 already proves
$$
\left(\frac q c\right)=-1.
$$
Its normalized element uses $\zeta_{q^i}^{-M}A(\zeta_{q^i})$.
The resulting product differs from $C$ by an algebraic unit, including
the exceptional $q=3$ case. Multiplication by a unit preserves rational
content because $uC\in m\mathcal O_K$ iff $C\in m\mathcal O_K$.
Thus the content criterion applies to the present $c$ without asserting
that the untwisted $C$ has the same dyadic scalar expansion.

The exact remaining equation is consequently
$$
\boxed{\qquad \prod_{p\ \mathrm{split\ in}\ K}E_p=+1.\qquad}
$$
This is a consequence of the previous two necessary sign equations and
the split decomposition. It supplies no independent negative sign.
In particular it is invalid to combine the negative Jacobi symbol and
negative total ratio and describe them as incompatible. A proof via
this residual would need an additional actual-harmonic argument forcing
the residual product to differ from +1, or a different obstruction.

Conditionally, any site with $E_p=-1$ must have a second split site
with $E_{p'}=-1$. This refers specifically to inverse-parity mismatch,
but remains a statement under the square hypothesis. It should not be
confused with the unconditional completely split companion theorem in
#689 or counted as a new witness at a degree already known nonsquare.

## 4. Actual controls: same content data, different residual

The controls from #664 and #689 are both pure prime-square strict-Q3
degrees, and use the original constant-one polynomial. They have exactly
two geometric contacts, both at conductor $q$, with depths 1 and 1 in
opposite quadratic labels. Every other critical orbit is a unit. Thus
$v_p(c)=1$ in both cases.

| $q$ | $p$ | plus/minus contact roots | first divided digits | full unit | $\beta$ | $E_p$ | $R_p$ | Hasse pair |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 7307 | 102299 | 64415, 82597 | 33108, 93088 | 56322 | -1 | +1 | -1 | $(-1,+1)$ |
| 121607 | 729643 | 596920, 584262 | 265461, 489549 | 398078 | -1 | -1 | +1 | $(+1,+1)$ |

The full units are squares: $14956^2\equiv56322\pmod{102299}$ and
$322272^2\equiv398078\pmod{729643}$. The plus-label generators are
16384 and 64, and the contact exponents are respectively
$(302,4477)$ and $(58637,113902)$. Euler tests modulo $q$ verify the
labels $(+1,-1)$. In each case the contacts are not inverses; they
occupy two different inverse pairs.

The displayed digits and units use the convenient normalization $pF_n$.
Here $p<n<p^2$, so $A=(L/p)(pF_n)$ differs by a $p$-adic unit. This
preserves every depth and content-depth parity. The full norm changes
by that unit to the even power $n-1$, so its squareclass is unchanged.
The individual Hasse signs are unchanged as well: the rank $n-1$ is
divisible by 8 and the local determinant is square in these controls.
Thus the table states normalization-specific digits but the same local
invariants as the integral $A=LF_n$ setup.

The replay checks the complete critical gcd by powering $X^n$ in a
small quotient of the leading harmonic polynomial, evaluates each
actual divided digit modulo $p^2$ by complete denominator blocks, and
computes the full regular resultant with the necessary leading
coefficient correction. A separate leftover resultant computes both
Hasse signs using #765. No imported unmerged checker or large integer
factorization is needed.

At the separate prime 11, the same checker verifies nonresidue full
units 2 and 8, respectively. Hence neither local example is a square
global discriminant or a counterexample to Yamamura.

## 5. Verification and first unresolved goal

Replay with Python 3.12.16 and python-flint 0.9.0:

```sh
python3 Yamamura/Research/check_split_content_mismatch.py
python3 Yamamura/Research/check_split_digits_independent.py
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The exact arithmetic replay passed in 1.123 seconds in this environment.
The companion module is
[`SplitContentMismatch.lean`](../../Yamamura/Research/SplitContentMismatch.lean).
Its checked declarations include `square_of_odd_power`, `inverse_marker`,
`norm_inverse_marker`, `split_pair_product`, `norm_marker_product`,
`quadratic_content_factor`, and `split_inert_content_factor` in namespace
`Yamamura.Research.SplitContentMismatch`. In particular
`norm_marker_product` uses genuine `Algebra.norm` operations for a family
of arbitrary odd-degree field extensions; it does not assume the desired
norm character relation as an abstract sign hypothesis. The total weighted
depth parity is an explicit hypothesis, and the two branch sums and their
minimum appear in its conclusion.

Lean 4.36.0 was installed through Elan 4.5.0, and the unchanged Mathlib
pin `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` was used. The complete cache
retrieval succeeded (9,117 files). The required eight Python tests passed.
The final ordinary verifier passed 4,218 Lake jobs, fresh kernel replay
of this research module and the fixed Target, and the axiom/import audit.
The research module has 5 direct and 3,718 transitive imports; Target has
3 direct and 3,753 transitive imports. The measured verifier run took
13.812 seconds with 3,077,612 KiB peak child-process RSS after the cache
and baseline build were already prepared. This is a warm-cache measurement.

An independent reviewer checked the finite-field formula and all prose
boundary assumptions. The second standard-library-only checker derives
the lifts by Hensel's formula for `X^q-1`, evaluates backwards by Horner,
and computes inverses by the extended Euclidean algorithm. It reproduces
all four actual divided digits and the two explicit square units without
importing the first checker. These checks do not replace the unresolved
global argument.

The link from the actual cyclotomic polynomial to those fields, depths,
and quadratic-content valuations, as well as the prior Hasse and global
reciprocity bridges, is written mathematics. This note does not claim that
the global conjecture or its number-field bridge is formalized. The
uniform split decomposition completes the content bookkeeping left open
by #788; it discharges no `target` obligation.

First unresolved goal: an actual-harmonic constraint excluding the
remaining joint square condition and residual product +1, or forcing
a rational prime of odd full valuation. The ordered Hasse signs and
their even-depth angular corrections remain available beyond this
ratio; no universal control of those signs is established here.
