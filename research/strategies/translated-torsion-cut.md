# Signed Frobenius cuts for proper finite-log cross edges

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1), [#171](https://github.com/porarrirr/yamamura-conjecture/pull/171), [#180](https://github.com/porarrirr/yamamura-conjecture/pull/180), [#187](https://github.com/porarrirr/yamamura-conjecture/pull/187), [#210](https://github.com/porarrirr/yamamura-conjecture/pull/210), [#596](https://github.com/porarrirr/yamamura-conjecture/pull/596). Role: mathematical research, target/exploration, no route change. The earlier near-degree cuts treat inversion pairs; the present obstruction treats **proper nonreciprocal pairs** in a single orbit of $x\mapsto1-x$ and $x\mapsto1/x$.

## 1. Objects and the pointwise conclusions

Let $n>1$ be odd and $\mu_n$ the set of $n$-torsion in $\overline{\mathbb F}_p^\times$, $p$ odd. A translated pair starts with $x+y=1$ and $x,y\in\mu_n$. It is proper when $x\ne y$. In this case the four points $x,x^{-1},y,y^{-1}$ are distinct: $x,y$ are neither $0$ nor $1$, and $xy=1$ would give $x^3=-1$, impossible for odd torsion. The other two Möbius points $-x/y,-y/x$ have even order. Conversely, any nonreciprocal pair in one Möbius orbit inside $\mu_n$ can be based on such a proper translated pair: start with $x$ or replace $x$ by $x^{-1}$ so the other point or its inverse is $1-x$. This is a classification of the pairs, not of all simultaneous stationary roots.

* **Any odd prime and any Frobenius power:** there are explicit nonzero signed trace certificates when $p^j$ acts as a common signed power with magnitude $e\ge2$. More generally, when it acts as small, possibly different signed powers $a,b$ on the two orders, there is another explicit nonzero integer certificate with $\log|C_{a,b}|=O((|a|+|b|)^3)$. The integer is independent of $n,p,j$; its divisibility is necessary for any translated pair. Small powers of Frobenius can provide several independent gcd cuts. If $p^j$ acts as squaring on both conductors, or as squaring and cubing separately, no pair exists at any odd $p$.
* **Above degree $p=n+g$, power-of-two gap $g\ge4$:** a proper cross edge on which both actual $F_n$ values vanish forces divisibility by one of three odd nonzero integers with logarithm $O(g^2)$. This covers the square-root logarithmic gap scale for this family, stronger than the cubic logarithmic generic trace bound. The case $g=2$ has no translated torsion pairs at all.
* **Exact fixed-gap theorem:** for every even $2\le g\le64$ and every odd $n>1$ with $p=n+g$ prime, no two proper nonreciprocal members of one Möbius orbit on $\mu_n$ are simultaneously stationary ($F_n=0$). This is finite in gap, not in $n$: the two exact integer cuts exhaust the possible primes for each such gap. The power-of-two theorem is independent of this range.

The result removes one off-diagonal mechanism relevant to an above-degree odd-valuation witness. It neither forces a stationary root nor treats simultaneous roots in unrelated Möbius orbits. Reciprocal pairs remain subject to the earlier reciprocal results; no nonsquare conclusion follows by counting only the eliminated edges.

## 2. Signed traces under a Frobenius power

Write $D_0=2,D_1=1,D_{i+2}=D_{i+1}-tD_i$. If $x+y=1,xy=t$, then $D_i(t)=x^i+y^i$. Suppose $p^j\equiv m\bmod\operatorname{lcm}(\operatorname{ord}x,\operatorname{ord}y)$ with $m=\pm e,\ e\ge2$. If $m>0$, $D_e(t)=1$ and $t^{p^j}=t^e$. If $m<0$, $D_e(t)=t^e$ and $t^{p^j}=t^{-e}$, by multiplying $x^{-e}+y^{-e}=1$ by $t^e$. These arguments work beyond the near-degree setting. The case $m=-1$ directly forces $t=1$ and hence is impossible here; $m=+1$ gives no restriction.

For the positive sign take $P=(D_e-1)/t$, for the negative sign take $P=D_e-t^e$. Both are nonzero (the first has constant $-e$, the second constant 1). Factor $P$ into primitive integer irreducibles over $\mathbb Q$, strip all factors $t-1$, and retain each remaining irreducible $f$ once. The trace is not 1 in the finite field either: $(x+1)(x^2-x+1)=x^3+1$ and $x^2-x+1=0$ when $x+y=xy=1$. Define $C_{m}$ to be the absolute content of $P$ times the product of the absolute diagonal resultants
\[
 \operatorname{Res}(f,f(X^e))\quad\text{or}\quad
 \operatorname{Res}(f,X^{e\deg f}f(X^{-e}))
\]
for the corresponding sign. In a field of characteristic $p$, if $p$ does not divide the content, the observed trace must be a root of one retained $f$. Frobenius $p^j$ fixes coefficients, so the *same* $f$ vanishes at the observed power. The trace is nonzero, so clearing negative exponents introduces no issue. Common roots imply divisibility of the integer resultant even at primes where the degrees drop.

None of the diagonal resultants is zero. A common complex root would, by irreducibility, make the signed power map carry every root of $f$ to a root of $f$ (all are nonzero). Starting with any root $t$, solve $x+y=1,xy=t$ over $\mathbb C$. At each iteration $x,y$ go to $x^{m}, y^{m}$, still with sum one by the defining equation and with product a root of $f$. These ordered pairs belong to a finite set (at most twice the degree of $f$). Repetition forces both $x$ and $y$ to be roots of unity because the magnitude of $m$ is at least two. Two complex numbers of absolute value one with sum 1 must be the two primitive sixth roots with positive real part; then $t=1$, already removed. In particular no irrational trace can give an invariant irreducible factor. Removing the trace 1 also handles odd $e$ with $e\equiv\pm1\bmod6$.

Size: use the multiplicative Mahler measure $M(f)=|a_f|\prod_{\alpha}\max(1,|\alpha|)$. For $d=\deg f$, the inequality $|\alpha^e-\beta|\le 2\max(1,|\alpha|)^e\max(1,|\beta|)$ in the double product of the roots of $f$ and the appropriate second factor (reverse $f$ for the negative sign) gives
\[
 \log_2|\operatorname{Res}|\le d^2+(e+1)d\log_2 M(f).
\]
The leading terms cancel with the leading-coefficient factors of the two Mahler measures; reversal preserves $M$. The coefficient $\ell^1$ norm of $D_e$ is at most $2^{e+1}$ by the recurrence. Dividing the difference by $t$ only shifts coefficients, and removing $t-1$ costs no Mahler measure. If $D$ is the sum of retained degrees, then
\[
 \log_2 C_m\le D^2+\big((e+1)D+1\big)(e+2),\qquad D\le e.
\]
In particular sufficiently small signed residues in the Frobenius subgroup exclude all such pairs, uniformly at each prime. This is an integer bound, not a density assertion.

## 3. Mixed residues and order separation

A Möbius transformation over $\mathbb F_p$ preserves the exact field of definition wherever defined. More directly $x^{p^j}=x$ iff $(1-x)^{p^j}=1-x$. Thus no Möbius edge can connect conductors whose Frobenius orders are different; equal order does not imply a collision.

Let $a,b$ be signed integers with $|a|,|b|\ge2$ and require the two exponents separately modulo $\operatorname{ord}x,\operatorname{ord}y$. Clear denominators in $X^a+(1-X)^b-1$ by multiplication by $X^{\max(0,-a)}(1-X)^{\max(0,-b)}$, obtaining integer $P_{a,b}$. This is nonzero: for $a<0$ the pole at 0 cannot cancel, and for $a>0$ the coefficient of $X$ in the uncleared expression is $-b$. Its degree is at most $|a|+|b|$, and its coefficient $\ell^1$ norm is at most $3\cdot 2^{|b|}$. Discard $X,X-1,X^2-X+1$, which cannot vanish at an admissible odd-torsion point at odd $p$. For each remaining irreducible $f$ take the diagonal resultant for the signed $a$-map above, now in the variable $X$, and again multiply by the content.

The proof of nonvanishing is parallel but genuinely uses two different exponents: if $f$ is invariant, the pair $(x^{a^i},y^{b^i})$ always has sum one and its first coordinate belongs to the finite root set of $f$. Repetition, with both magnitudes at least two, forces both starting points to be complex roots of unity. The unique pair would be the omitted sixth-root factor. The same Mahler argument gives the explicit bound $D^2+((|a|+1)D+1)(|b|+2)$ for the logarithm in base 2. One can swap roles to change this bound. It is safe to intersect certificates from several powers of the same Frobenius element without assuming independent congruences.

There are simple exceptions to needing a resultant. If both powers are 2, their sum is one only if $2xy=0$. If the powers are 2 and 3, then $x^2+(1-x)^3-1=-x(x-1)(x-3)$ gives $x=3$ after dropping endpoints. This is a rational point, so $x^{p^j}=x$; the squaring action then gives $6=0$, hence $x=0$ in the odd characteristic. Both are contradictions. The latter works in either orientation. At $p=37$, a genuine mixed translated **torsion** pair (not claimed stationary) exists over $\mathbb F_{37^2}$: $x=16+7\sqrt2$, $y=22-7\sqrt2$, of orders 57 and 171, with mixed representatives $(-20,37)$. Thus different orders of the points alone do not exclude translation; it is their Frobenius orbit lengths that must agree.

## 4. Actual above-degree stationary cuts

Now let $p=n+g$ (necessarily $g$ even) and $p>g$. Write $\ell_p(X)=\sum_{j=1}^{p-1}X^j/j$ in $\mathbb F_p[X]$, $H(X)=\sum_{j=1}^{g-1}X^j/j$, and $T(X)=X^gH(1/X)$. The binomial congruence
\[
   \ell_p(X)\equiv\frac{1-X^p-(1-X)^p}{p}\pmod p
\]
is an identity of integer-coefficient polynomials after division followed by reduction: the coefficient for $1\le j<p$ is $-(-1)^j\binom{p}{j}/p\equiv1/j$. It gives $\ell_p(x)=\ell_p(y)$ for $x+y=1$; term reversal gives $\ell_p(1/x)=-x^{-p}\ell_p(x)$. Directly separating the $g-1$ final denominators from the full log gives the following four stationary expressions on the two roots:
\[
 \begin{array}{c|c}
  x & 1+\ell_p(x)+T(x)\\
  y & 1+\ell_p(x)+T(y)\\
  x^{-1} & x^g-\ell_p(x)+H(x)\\
  y^{-1} & y^g-\ell_p(x)+H(y)
 \end{array}
\]
where the last two rows are multiplied by the respective nonzero $x^g,y^g$. In particular the two inverse expressions are not the ordinary reversed degree-$n$ polynomials without this extra unit.

Each genuine cross edge forces one of these conditions, multiplying by $L=\operatorname{lcm}(1,\ldots,g-1)$:
\[
 \begin{aligned}
 B_{00}(x)&=L(T(x)-T(1-x))/(2x-1),\\
 B_{01}(x)&=L(1+(1-x)^g+T(x)+H(1-x)),\\
 B_{11}(x)&=L(x^g-(1-x)^g+H(x)-H(1-x))/(2x-1).
 \end{aligned}
\]
They are integer polynomials; the antisymmetric numerators vanish at $1/2$ and Gauss's lemma gives divisibility by the primitive linear factor. Properness permits this division at the point. Swapping $x,y$ handles the other orientation of the mixed row. There is also $R_g(X)=\big(X^g+(1-X)^g-1\big)/(X(1-X))=0$. Thus primes must divide **both** $C_{+g}$ and the corresponding unsigned resultant $\operatorname{Res}(R_g,B_{ij})$ if latter is nonzero. Dropping the center factor in same-orientation pairs is important: otherwise primes from the self pair produce many spurious candidates, including Mersenne-type factors unrelated to a proper cross edge.

If $g=2^k$ with $k\ge2$, $-R_g/2$ is monic integral: every coefficient of the numerator is divisible by 2 (Freshman's dream), with leading coefficient 2, and $X(1-X)$ is primitive. Each $B_{ij}\equiv1\bmod 2$: $\nu_2(L)=k-1$, and exactly one term denominator $j=2^{k-1}$ has this valuation. In all three rows it leaves $X^{2^{k-1}}+(1-X)^{2^{k-1}}=1$ modulo 2. The division by $2X-1$ does not alter this constant reduction. Therefore the three resultants with the monic normalized $R_g$ are odd and nonzero. This uses the monic-first resultant, whose reduction with a degree drop in the second polynomial still agrees with evaluation on the first polynomial's roots. For an explicit envelope, the normalized $R_g$ has coefficient norm at most $(g+1)(2^g+2)$ by expansion and division by $X(1-X)$; each cleared row before the center division has norm at most $L(4g+4)2^g$. One can use the undivided rows in this Mahler bound (dividing by $2X-1$ does not increase Mahler measure). The general resultant inequality gives $\log|\operatorname{Res}|\ll g^2+g\log L\ll g^2$, the last estimate being the elementary Chebyshev bound for $\log\operatorname{lcm}(1,\ldots,g-1)$. Consequently this is a uniform growing-gap improvement for this infinite family of gaps, not a prime-existence claim.

## 5. Reproduction and falsification controls

The exact Python checker takes the gcd of the two independently derived obstructions for each row and every even gap 2–64. Strip primes up to $g$ and certify all remaining factors by complete trial division. There are thirteen (gap, prime, row) candidates. For each, impose both torsion equations by modular powering in the small quotient and remove the center. Only ten rows need the actual normalized finite log, computed by the binomial congruence in a monic quotient modulo $p^2$ and then divided by $p$. All final gcds are 1. This is an exhaustive finite-gap certificate without bounding the degree first, and tests extension roots, not just split roots. There are also 60 independent dense packet comparisons, including 6 nonsplit torsion points counted by degree, 152 signed split controls and 56 mixed signed certificates. Python 3.12.16 / SymPy 1.14.0, about 19.4 s and 57,088 KiB.

A genuine outside-range cancellation calibrates the claim: $n=459$, $p=919=2n+1$. The only stationary roots modulo $p$ are 462 and 612, of orders 459 and 153. They are a proper mixed edge, $612=(1-462)^{-1}$. The lifts modulo $p^2$ give normalized critical values $535p$ and $413p$ modulo $p^2$, respectively. All roots of $S_n$ split since $n\mid p-1$ and $p\nmid n$, so the two conductor norms really each contribute valuation 1, and the full valuation is exactly 2. This is not a strict-Q3 odd square or a counterexample to the conjecture, only a counterexample to excluding the Möbius mechanism at every above-degree prime. See the companion failure note.

Lean checks the trace recurrence, signed Frobenius algebra, trace-one exclusion, field-of-definition equality, universal gaps 2 and 4, the square/mixed square-cube cuts, the characteristic-2 identity and the exact outside-range lift arithmetic. The nonzero-resultant dynamics, all-gap certificate conditions, and the finite-log/discriminant links are written proofs and exact external computations. Lean/Mathlib 4.36.0 ordinary verifier passed (4,206 jobs, all three kernel replays and import/axiom audit, 5 direct/2,828 transitive imports for core and 4/3,300 for anchor). Eight repository tests passed. Replay `python3 Yamamura/Research/check_translated_torsion_cut.py`; `python3 -m unittest discover -s tests`; `python3 scripts/verify.py`.

**First residual obligation:** even at a prime with every proper Möbius edge excluded, rule out matching stationary roots across different orbits, or force an odd total by a separate sign mechanism. Near-degree prime existence in the power-of-two-gap windows is not supplied. No passage from a partial collision cut to a complete nonsquare proof is asserted.

## Lean verification status

`Yamamura.Research.TranslatedTorsionCut` and `.TranslatedTorsionCutAnchor` compile under Lean 4.36 and are kernel-checked: signed and mixed Frobenius algebra on translated pairs, gap-2/gap-4 torsion cuts, characteristic-2 collapse, and both valuation-one residues of the n=459 proper mixed edge anchor. Registered as graph nodes `translated-torsion-cut-input` and `translated-torsion-cut-anchor-input`. The integer dynamics, finite-gap enumeration, and discriminant linkage remain unformalized.
