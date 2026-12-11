# Two-block Euler jets for the clipped leading harmonic band

Refs #1, #554, #622, #624, #625. This concerns the leading band **below** the original degree, not the above-degree whole-polynomial evaluation of #625. The fixed endpoint is unchanged.

## Unbounded exclusion

Let $p$ be prime, $1\le t\le b<p$, and write $b=tq+r$ with $0\le r<t$. Set $H_b(X)=\sum_{i=1}^b X^i/i$ over $\mathbb F_p$. Let $x\ne0$, $y=x^t$, $f=[\mathbb F_p(y):\mathbb F_p]$, and assume the relative degree of $x$ over $\mathbb F_p(y)$ is exactly $t$. If $H_b(x)=0$, then
$$
             (t-r)f\le q-1,\qquad rf\le q.
$$
In particular the first inequality with $r=0$ is $tf\le q-1$. These cuts require neither $q<t$ nor proximity of $b$ to $p$. They rule out genuine lower residue degrees in the nonsplit sector, but can leave split candidates and do not force a whole-discriminant witness.

## Derivation

Group $H_b(x)$ by powers $x^i$ for $1\le i\le t$, writing $H_b(x)=\sum_i x^iG_i(y)$. This is a basis over the smaller field because $x^t=y\ne0$, so every $G_i(y)$ vanishes. For a block $I$ consisting of short rows $r<i\le t$, all rows have $j=0,\ldots,q-1$. For a block consisting of long rows $1\le i\le r$, they all have $j=0,\ldots,q$. Ignore the long block when $r=0$. Write $Q=q$ or $Q=q+1$ respectively and define
$$
 C_I(Y)=\sum_{j=0}^{Q-1}\frac{Y^j}{\prod_{i\in I}(tj+i)},\qquad
 A_{I,i}(Z)=\prod_{k\in I\setminus\{i\}}(tZ+k).
$$
The denominators are integers in $1,\ldots,b$, so are invertible modulo $p$. With $\theta=Y\,d/dY$, $G_i=A_{I,i}(\theta)C_I$ for the corresponding block. Put $a=|I|$. At the pairwise distinct points $-i/t$ the omitted-factor polynomials have a diagonal evaluation matrix with nonzero diagonal. Hence they form a basis of the polynomials of degree strictly less than $a$. Vanishing of the block rows is equivalent to vanishing of $\theta^h C_I$ at $y$ for $0\le h<a$. The change from Euler to ordinary derivatives at $y$ is triangular: induction on $h$ gives top coefficient $y^h\ne0$. Since $a<p$, factorials through order $a-1$ are invertible. These equations are equivalent to a root of multiplicity at least $a$ in $C_I$.

The minimal polynomial of $y$ is separable because the base is finite. Its $f$ distinct conjugates are all roots of multiplicity at least $a$, hence its $a$-th power divides $C_I$. The finite-field polynomial has nonzero leading coefficient and degree $Q-1$. Applying the resulting degree bound to each block gives the claim. More generally the summed degrees of **all distinct** qualifying irreducible lower factors cannot exceed $\lfloor(Q-1)/a\rfloor$ in that block; their powers are coprime. This is a genuine bound on multiplicity, not a count of possible primes.

For actual $n$ with $p\le n$ set $e=\lfloor\log_p n\rfloor$, $b=\lfloor n/p^e\rfloor$. Then $p^eF_n(x)$ reduces to $H_b(\bar x^{p^e})$: only terms with $p^e\mid j$ survive, and the constant reduces to zero. If $p\nmid d$ and $\bar x$ has order $d=tm$, Frobenius twisting preserves order and both residue degrees. The relative-degree hypothesis holds if $\operatorname{ord}_{tm}(p)=t\operatorname{ord}_m(p)$. If either inequality fails, every primitive conductor-$d$ normalized critical value is a unit. This is not a claim about the unit squareclass, other bands, or whether a full discriminant valuation is odd.

## Controls and first open obligation

The independent script compares the monic gcd of explicit row polynomials with the gcd of successive ordinary derivatives in each block; for exclusions it independently computes $\gcd(H_b,\Phi_{tm})$. The grid covers primes 11 through 181, all leading digits $1\le b<p$, odd $3\le t\le13$, odd $3\le m\le75$, with the order jump and $q\ge1$ as specified. It compares both jets against rows for 18,758 shapes and verifies 78,570 direct cyclotomic exclusions, of which 14,089 pass the elementary nullity bound with $q\ge t$. Runtime about six seconds with Python 3.12, python-flint 0.9.0 and SymPy 1.14. On the three anchored strict-Q3 cases $n=165^2,891^2,21^2$, both $q\ge t$ and $f\le q+1-t$, so elementary clipped-matrix nullity does not exclude them. The cases use the short, long and unclipped cuts, respectively. The nullity comparison follows because the first $t$ complete columns have invertible Cauchy determinant and distinct Frobenius conjugates of the geometric vector are Vandermonde-independent when there are at most $q+1$ of them (more than $q+1$ would already span the whole coefficient space). The cubic relative degree of the anchors is checked by exact orders; normalized conductor units alone are being certified.

Lean verifies polynomial degree capacity, a diagonal-functional lemma, an arithmetic corollary and two anchor arithmetic checks. The general Euler-basis reduction and critical-value transfer above are written proofs, not yet linked Lean theorems.

```sh
python3 Yamamura/Research/check_clipped_harmonic_fibre.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The first open obligation is to choose an actual degree-adaptive prime and combine conductor exclusions with a surviving odd valuation or nonsquare unit for the **full** discriminant. A possible next step for small residue degree is to constrain the common gcd of the independent jets rather than treating their capacities separately.

## Lean verification status

`Yamamura.Research.ClippedHarmonicFibre` compiles under Lean 4.36 and is kernel-checked: polynomial capacity, diagonal Euler-test algebra, and the two-block arithmetic behind the below-degree fibre bound `(t−r)f≤q−1` and `rf≤q`. Registered as graph node `clipped-harmonic-fibre-input`. General Euler interpolation and band transfer remain unformalized.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.ClippedHarmonicFibre` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).
