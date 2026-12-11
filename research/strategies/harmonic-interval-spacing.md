# Spacing and the exact torsion layer of harmonic intervals

Refs #1, #625, #626. The argument concerns finite-field values of the actual leading harmonic band; it does not assert odd valuation or a unit squareclass for the whole discriminant.

Let $p$ be prime, $0\le a<b<p$, and $H_b(X)=\sum_{j=1}^bX^j/j$ with $H_0=0$. Take $t\ge1$, $x\ne0$, $y=x^t$, $f=[\mathbb F_p(y):\mathbb F_p]$, and assume $[\mathbb F_p(x):\mathbb F_p(y)]=t$. Write $b-a=tq+r$, $0\le r<t$, and $m=\operatorname{ord}(y)$. If $H_a(x)=H_b(x)$, then $q\ge1$ and
$$
 (t-r+\epsilon(q))f\le q-1,\qquad
 (r+\epsilon(q+1))f\le q\ \text{ if }r>0,\qquad
 \epsilon(Q)=[m>1\text{ and }m\mid Q].
$$
Thus, even for $a=0$, one more order of vanishing is forced in a block whose length is a multiple of nontrivial lower torsion. The two bonuses cannot occur simultaneously.

## Argument

Divide the difference by $x^a$ and write the $i$-th row of the resulting sum as $\sum_{j=0}^{Q-1}y^j/(a+tj+i)$, where $Q=q+1$ for $1\le i\le r$ and $Q=q$ otherwise. The basis $x,\dots,x^t$ is independent. If $q=0$ the difference is a nonempty sum of distinct basis terms with nonzero coefficients, so cannot vanish.

Fix a nonempty block $I$ of rows of constant length $Q$, and write $A(Z)=\prod_{i\in I}(a+tZ+i)$, $A_i(Z)=A(Z)/(a+tZ+i)$, $s=|I|$. Put $C(Y)=\sum_{j<Q}Y^j/A(j)$, $\theta=Y\,d/dY$. The shifted poles are distinct and every denominator used is in $1,\dots,b$. The omitted-factor polynomials $A_i(Z)$ form a basis of degrees below $s$, by evaluating at the distinct poles. The vanishing of the rows $A_i(\theta)C(y)$ is therefore equivalent to a root at $y$ of multiplicity at least $s$, by the triangular change of Euler jets to ordinary derivatives.

The full operator has the separate identity $A(\theta)C(Y)=1+Y+\cdots+Y^{Q-1}$. This geometric polynomial vanishes at $y$ exactly when $\epsilon(Q)=1$, then simply: $1\le Q<p$ and $y\ne1$ in that case. Since $A$ has nonzero leading coefficient, and $y\ne0$, the full Euler identity decides the next ordinary derivative. When it vanishes, applying $\theta$ to the full identity shows the following derivative is nonzero. Thus, conditional on the block rows vanishing, the multiplicity is exactly $s+\epsilon(Q)$. The factorials used in this step are valid: any vanishing block has $s\le\deg C=Q-1\le p-2$, and in the bonus case $s+1\le\deg C$ (otherwise the first $s+1$ derivatives already force $C=0$). Each conjugate has the same multiplicity. Comparing the degree of that power of the minimal polynomial with $\deg C=Q-1$ gives both inequalities.

## Spacing and conductor packing

For odd $t=2h+1$, two equal values have gap at least $B=t(h+1)f+h+1$. If $r\ge h+1$, use the long inequality to get $q\ge(h+1)f$. Otherwise the short inequality forces $q\ge(h+1)f+1$. This is the sharp minimum of the two relaxed inequalities without the torsion bonus: equality is permitted by those inequalities at $q=(h+1)f,\ r=h+1$ for $h\ge1$. The lower bound for $t=1$ still holds, with $r=0$. The exact torsion inequalities can be used directly for tighter packing at a specified orbit.

Consequently in a digit interval of width $W$ (maximum minus minimum) each Frobenius orbit sees at most $1+\lfloor W/B\rfloor$ singular digits. For primitive conductor $d=tm$ unramified at $p$ and with $\operatorname{ord}_{tm}(p)=tf$, the same bound times $\varphi(d)/(tf)$ bounds the number of digits singular at **any** conductor orbit by a union bound. In particular for width $<B$, the sets of singular orbits at different digits are pairwise disjoint. When $p\le n$ the normalized critical value reduces to $H_b(\bar x^{p^e})$ at the leading digit $b=\lfloor n/p^e\rfloor$; the twist stays in the same orbit. The packing controls eligible degree intervals but does not select a usable prime for a prescribed degree or turn a unit into a nonsquare.

## Exact checks and next obligation

The Python replay compares explicit shifted row gcds with derivative gcds and compares the extra layers with the full geometric polynomial, independently testing cyclotomic gcds for every added exclusion in the bounded grid. Three actual odd-square Q3 anchor degrees have a short, long and unclipped extra-layer exclusion respectively, each passing the two original capacity inequalities of #626. A positive translated control modulo 31 has $x^2=-1$, $H_5(x)=H_{25}(x)$ and a compressed block root of exact multiplicity three. The degree of an actual fibre at modulo 103 is checked separately as a positive singular-digit control.

Lean verifies the extra-power degree bound, the odd-gap arithmetic implication, an elementary packing lemma, and the strict-Q3 arithmetic of the anchors. The block/Euler linkage and general torsion multiplicity argument are written proofs. Replay:

```sh
python3 Yamamura/Research/check_harmonic_interval_spacing.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

The next obligation remains to guarantee a suitable prime and a surviving nonsquare contribution at every prescribed degree. A concrete follow-up is to combine conductor packing with one independently known odd valuation for a moving prime, to rule out its competing conductor orbits in the same degree window.

## Lean verification status

`Yamamura.Research.HarmonicIntervalSpacing` compiles under Lean 4.36 and is kernel-checked: extra-layer capacity, the odd-relative-degree spacing `t(h+1)f+h+1`, short-window disjointness arithmetic, and the strict-Q3 anchors behind the torsion bonus and orbit-wise spacing theorem. Registered as graph node `harmonic-interval-spacing-input`. The Euler linkage and exact-multiplicity arguments remain unformalized.


Lean verification record: Lean 4.36.0 compiles `Yamamura.Research.HarmonicIntervalSpacing` with no `sorry`; PASS 8 repository unit tests; full `python3 scripts/verify.py --report .lake/imports.json` PASS (4,196 build jobs; kernel replays of the research module(s) and `Yamamura.Target`; import/axiom audit clean).
