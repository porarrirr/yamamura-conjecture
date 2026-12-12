# Fixed Hilbert probes cannot by themselves rule out fully split paired profiles

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7639601341). Refutation research, exploration node target. Related: #8 for the full dyadic norm, #465/#496/#498 for hidden modes and inert marks, #689 for forced odd ideals, #691/#695 for deformations, and #697 for actual collision support. This refutes a proof mechanism, **not** Yamamura's conjecture.

## Exact claim

Fix **any** odd square $n>1$ in strict Q3. For $d>1$ dividing $n$ let $K_d=\mathbb Q(\zeta_d)$, $A_d=L_nF_n(\zeta_d)$, and $W_d=N_{K_d/\mathbb Q}A_d$. Take any finite list of multiplicative quadratic Hilbert probes $B_{i,d}\in K_d^\times$, permitted to depend on this $n$. The $i$-th target sign is the product of the actual dyadic symbols $(A_d,B_{i,d})_v$ over $d$ and $v\mid2$. Complex places do not contribute.

The **whole vector** of these signs can be reproduced by a formal odd-place valuation profile with the following properties:

* It uses at most as many odd rational primes as there are tests. They are distinct, completely split in $K_n$, greater than $n$, and can avoid any prescribed finite set.
* At each chosen prime there are exactly two marked places, each of depth one, and the rational local product is square. At other odd primes use the trivial profile.
* Each pair is in a **single conductor**, or in the two conductors $3u,9u$ with $u$ squarefree and prime to 3. In particular every pair is inside just one squarefree radical. When $3\nmid n$, or all probes have even valuation at the dyadic places (in particular if they are dyadic units), only same-conductor pairs are needed.

Here a profile is a collection of local elements, not globally the actual harmonic values. No claim is made that either marked harmonic value vanishes. If one retains only quadratic reciprocity equations and rational valuation parity, however, **any finite fixed family** of these marks admits such profiles, even after excluding all nonsplit, below-degree, ramified, and unrelated cross-conductor profiles. Include all odd places where some probe is not a unit in the finite exclusions.

## 1. The dyadic blocks

Let $M=2^{\lfloor\log_2n\rfloor}$. In Q3 the terms of $M F_n$ surviving modulo 8 have exponents $jM/4$ for $1\le j\le6$, with 2-integral coefficients $4/j$. Replacing a primitive root $z$ by $y=z^{M/4}$ permutes the primitive roots of odd order $d$. The normalized value modulo 8 is
$$
y^4\big(1+2U(y)+4V(y)\big),\qquad
U=y^{-2}+3y^2,\qquad V=y^{-3}+y^{-1}+y.
$$
It is a unit at every dyadic place. The norm of $y^4$ is 1, and scaling from $M F_n$ to $A_d$ contributes $(L_n/M)^{\varphi(d)}\equiv1\pmod8$. Writing $c_d(j)$ for the Ramanujan sum and $\mu=\mu(d)$, sums over primitive roots give
$$
\operatorname{Tr}U=4\mu,\qquad
\operatorname{Tr}V=c_d(3)+2\mu,\qquad
\operatorname{Tr}U^2=10\mu+6\varphi(d).
$$
The elementary sum over distinct unordered $U$-pairs is $8\mu^2-5\mu-3\varphi(d)$, of parity $\mu$. The product expansion yields
$$
W_d\equiv1+4\big(c_d(3)+\mu(d)\big)\pmod8.
$$
By multiplicativity of Ramanujan sums, $W_d\equiv5\pmod8$ exactly for $d=3u$ or $9u$, $u$ squarefree and $3\nmid u$: at the first layer $c_3(3)=2$, at the second $c_9(3)=-3$, and all higher layers have zero sum. When $3\nmid d$ the two summands in parentheses are equal. The exceptional conductors occur in disjoint pairs since $n$ is square. Each singleton or paired component has norm a square in $\mathbb Q_2$. Every individual $W_d\equiv1\pmod4$.

## 2. Coherence at split primes forces a trivial dyadic component

Fix one component and put $K=K_n$. Label sites by embeddings $\sigma:K_d\hookrightarrow K$ of its members. At $p$ split in $K$, reduction through a chosen prime $\mathfrak p$ makes each label a degree-one site in its conductor. Suppose for a fixed family $B_d$ the labels in the component have equal quadratic characters at every such good $p$ and every choice of $\mathfrak p$. Then all $\sigma B_d$ in the component have the same squareclass in $K$.

Indeed a nonsquare ratio defines a nontrivial quadratic extension of $K$. Chebotarev for prime ideals of $K$ gives density $1/2$ for nonsquare residues. Higher residue degree contributes only $O_K(\sqrt x)$ ideals of norm at most $x$. The remaining degree-one rational primes split completely since $K/\mathbb Q$ is Galois. A differing pair therefore gives a bad prime set of lower natural density at least $1/(2[K:\mathbb Q])$; finite exclusions do not affect this. Equivalently one may apply Chebotarev in the Galois closure and take the union of the conjugacy classes admitting the differing pair.

Embed $K$ in the unramified dyadic field $E=\mathbb Q_2(\zeta_n)$. For $x\in E^\times$, set $e=v_2(x)\bmod2$. Remove its valuation and divide its unit by the Teichmüller lift of its residue. The remaining principal unit is $1+2b$; its first jet $\bar b$ is unchanged on multiplying by squares, since squares of principal units are 1 modulo 4. Both $e$ and the first jet are compatible with unramified inclusions and Frobenius. The common squareclass of the embedded probes gives common $e$ and first jet, even across conjugates. In particular Frobenius fixes the jet, so it is $\lambda\in\mathbb F_2$.

Set $r=2^e(-1)^\lambda$. In *each original dyadic completion*, removing $r$ and local squares leaves a unit $1+4t$. This follows from injectivity of the map on residue fields and use of the same uniformizer 2, not by descending a square in $E$. A unit $1+4t$ is square or defines an unramified quadratic extension, by the separably reduced polynomial $X^2-X-t$. Any unit is a norm from an unramified quadratic extension. As $A_d$ is a unit, $(A_d,B_d)_v=(A_d,r)_v$. The Hilbert projection formula makes the entire component's sign $(\prod_d W_d,r)_2=+1$.

When $3\nmid n$ each conductor suffices on its own. When $3\mid n$ but all dyadic probe valuations are even, one may also take singleton components: $r=\pm1$ and $(W_d,-1)_2=1$ by $W_d\equiv1\pmod4$.

## 3. Simultaneous obstruction

Write negative as the bit 1. Let $h\in\mathbb F_2^k$ be the vector of target signs. For each good rational prime split in $K_n$, each reduction embedding and each allowed pair of distinct sites in one component, form the row $v$ of differences of the $k$ residue characters. At that prime, giving the local $A$-values $p$ at those two degree-one sites and 1 elsewhere realizes $v$ and gives full rational norm $p^2$ in $\mathbb Q_p$.

If a vector of test coefficients annihilates all rows, multiply the probes with those exponents. They satisfy §2, hence the coefficient vector annihilates $h$. Thus $h$ lies in the row span. Choose at most $k$ independent rows that sum to $h$. Each row occurs at infinitely many split primes: in the finite Galois extension generated over $K_n$ by square roots of all conjugates of all probes, choose the same Frobenius up to conjugacy and an appropriate prime above it. Chebotarev repeats the entire row, allowing distinct primes and any finite exclusions. Keeping the actual dyadic values and setting all unselected odd local values to 1 gives all reciprocity sign equations and square rational local norms. This is a local profile, **not** a global realization.

The cross-pair exception cannot simply be deleted. If $3\mid n$, a probe equal to 2 at conductor 3 and 1 elsewhere has actual dyadic bit 1, yet every same-conductor pair gives bit zero since all its labels are rational. A $3,9$ pair at a completely split prime with $(2/p)=-1$ restores the bit. Such primes exist because $\mathbb Q(\sqrt2)$ is ramified at 2 and $K_n$ is not.

### All probes with prescribed finite bad support

For fixed finite $S$, the product of the $S$-unit groups of the $K_d$ modulo squares is finite-dimensional over $\mathbb F_2$ by the $S$-unit theorem. Apply §3 to a basis. One paired profile matches the dyadic marks of **every** such probe simultaneously, even if the selected primes are outside $S$. This includes all cyclotomic and 2-unit probes together and allows $S$ to depend on the degree. It does not cover the infinite full squareclass group.

### Prescribed connected pair types

For each component one may restrict the pairs to **any fixed connected graph on its labels**: annihilating its rows forces coherence along paths. In particular one may take edges from chosen generators of the individual cyclotomic Galois groups, plus just one bridge between each $3u$ and $9u$. A single generator connects all labels in a cyclic prime-power conductor, and every such edge joins opposite quadratic labels there. This says nothing about availability of those pair types on actual harmonic support.

### Exact ten-probe and Hasse example

At the actual Q3 degree $57^2=3249$ take probes supported in one conductor at a time, in order:
$$
(3,2),\ (57,2),\ (19,1-z),\ (3,1-z),\ (57,1-z),\
(171,1+z),\ (9,1-z),\ (171,-1),\ (19,1+z).
$$
The tenth probe is $1-z$ across all conductors together. The replay computes the actual target bits using mod-8 norms and trace evaluations over the dyadic residue fields (the unit pairing formula in #689). Their packed integer is 543. Independently evaluating residues at four synthetic split primes gives rows $521,656,516,130$, with XOR 543. The primes are 32491, 71479, 77977 and 162451, all $1\pmod{3249}$. They use conductor pairs $3,9$; $57,171$; $19,19$; and $57,171$. Neither rational-2 probe can be matched by same-conductor pairs alone. The augmented replay also recovers both Hasse products $(-1,+1)$ using the construction below. There is **no claim of harmonic vanishing** at these primes.

## 4. The same profiles can match both trace-form Hasse products

Write $U=T_A$, $V=T_{(1-z)A}$ under the rational isometries of #693. Append the single global fixed probe $1-z$ before constructing the preceding profiles. Its actual dyadic sign is $-1$: by the inverse pairing of #689 the conductor bit is $\mu(d)+c\varphi(d)/2$ for the common $c=(L_n/M-1)/2\bmod2$. Summing over $d>1$ gives $-1$ modulo 2 since $\sum_{d>1}\mu(d)=-1$ and $\sum_{d>1}\varphi(d)/2=(n-1)/2$ is even. Thus the chosen pairs must include at least one prime and satisfy
$$
\prod_p \chi_p((1-x_p)(1-y_p))=-1
$$
for their two marked sites $x_p,y_p$.

At a chosen $p$ use the local values $p,pu$ at the marked sites and the compensating unit $u^{-1}$ at a third, unmarked site. We can choose this third site in the same canonical component as the pair, even when a within-conductor pair occurs at conductor 3, because its component contains conductor 9. Every singleton has at least four sites. Keep all others at 1. The norm is still $p^2$ and all fixed unit-probe symbols at $p$ are unchanged. The two local forms are diagonal at the fully split prime; with exactly two odd-depth entries their signs are
$$
\epsilon_p(U)=\chi_p(-u),\qquad
\epsilon_p(V)=\chi_p(-u)\chi_p((1-x_p)(1-y_p)).
$$
The units at even depth do not affect these formulas, so choose one negative $\epsilon_p(U)$ and make the others positive. Both full odd-place products are then exactly the required $(-1,+1)$ of #693.

At unselected odd primes the baseline local values are all 1. The integral form with cyclic coefficient pairing of #693 is unimodular there, and the other form adds at most one corank at a degree prime (multiplication by $1-X$); both determinants are squares, so both Hasse signs of this baseline are positive. At the dyadic places retain the actual $A_d$, and at infinity use any nonzero values (each complex summand has signature $(1,1)$). The profile therefore satisfies the two trace-form product equations **and** the fixed Hilbert equations simultaneously, with rational determinant locally square everywhere. At every selected prime it also satisfies the square-determinant hyperplane correction in #693. This is a local countermodel to the inference from these equations alone, not an algebraic harmonic polynomial.

## 5. Exact deformation with the entire collision support fully split

The synthetic construction does not keep the harmonic derivative.
There is also a stricter, derivative-preserving obstruction. At degree
25, #335 already found the locally square shift 64 at $p=151$. We
keep that local shift and certify the complete odd collision support
by a different CRT choice of the constant. This is the fully
level-split analogue of the $p=31$ construction in #695.

For $A_1=L F_{25}$ let $P(T)=\operatorname{Res}(S_{25},A_1+T)$.
Its critical-value discriminant $\Delta(P)$ is nonzero and has
19124 bits. At $p\nmid25$ a collision requires a repeated zero of
the reduced pencil, so it lies in the support of $\Delta(P)$.
At constant 1 the exact gcd of the first two coefficients of $P$
is 31. Choose $c$ to be 1 modulo $8$ and the part of $\Delta(P)$
away from $2,31,151$; avoid all contacts at 31; and take
$c\equiv64\pmod{151^2}$. A compatible congruence keeps
$c\equiv1\pmod{4572551^2}$ to preserve an isolated odd valuation.
The only degree prime 5 has monomial reduction. The complete collision
gcd against $\Delta(P)$ is exactly 151 for the constructed constant
(and the support stays the same throughout its CRT progression).

Now $151\equiv1\pmod{25}$. Both genuine contact depths at 151 are one,
and the normalized full units of $U,V$ are 20 and 47, respectively
squares there. The exact Hasse products on the complete collision
support are $(-1,+1)$, independently replayed by the residual formula
and exact trace matrices. The original derivative and every
nonconstant coefficient are unchanged. **The constant is not 1**;
the rational discriminant of the deformation is still nonsquare at
4572551. Thus even requiring all actual deformation collisions to be
fully split does not rescue a derivative-only sign argument.

The [residual Frobenius formula](../strategies/collision-residual-frobenius.md)
identifies a genuinely arithmetic restriction for actual coefficients
at above-degree primes, beyond this local countermodel.

## Boundary and reproducibility

The obstruction applies to fixed probes for a prescribed $n$, not to additional arithmetic describing which pairs are actual or to arbitrary prime-dependent tests. A route forward is to show that the span of **actual harmonic** collision rows after simultaneous zero and depth constraints, with any actual nonsplit and ramified contributions, cannot explain the marks. The two-coefficient collision integer of #697 can restrict to actual support; Chebotarev alone only selects residue characters. No degree is solved by this argument.

References for standard inputs: [Milne, Class Field Theory, Chebotarev density theorem](https://www.math.mcgill.ca/darmon/courses/18-19/cft/refs/milne.pdf#page=263), and the standard local Hilbert norm/projection formulas. Lean checks the row-span inference, mod-8 arithmetic, and the four finite split rows; Chebotarev, the local norm linkage and the expansion at actual critical roots are written proofs.

    python3 Yamamura/Research/check_split_probe_obstruction.py
    python3 Yamamura/Research/check_collision_residual_frobenius.py
    python3 Yamamura/Research/check_fully_split_collision_shift.py
    lake exe cache get
    python3 -m unittest discover -s tests
    python3 scripts/verify.py
