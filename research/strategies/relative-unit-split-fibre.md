# Relative-unit visibility and the escape from a singleton upper contact

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7662482313), #660/#749 (order and contact support), [#743 (actual 953² seed)](https://github.com/porarrirr/yamamura-conjecture/tree/2e545c226a23a018ae4652c1ab2bff132b128b8a), #745 (existing rational-rank witness), and [#861 (real-unit Hilbert product)](https://github.com/porarrirr/yamamura-conjecture/tree/36578abd7973d24b07165d5246949ec5bdf3bd7b). Exploration on target. This concerns the actual prime-square upper/lower norm ratio, not an auxiliary deformation of the coefficients.

## Quantitative theorem on real parent fibres

Let $q$ be an odd prime, $p\ne q$ odd, and suppose $\operatorname{ord}_{q^2}(p)=\operatorname{ord}_q(p)=f$ is odd. Put $Q=p^f=kq^2+1$. The term “parent” means an upper root's $q$th power, hence an order-$q$ root at the lower conductor, taken modulo inversion and Frobenius. Over the residue field $\mathbf F_Q$:
* At most $\lfloor(k-1)/(2f)\rfloor$ real primitive parents are invisible to **all** centered relative circular units (units of norm one to the real lower field).
* In particular every real primitive parent is visible if $k\le 2f$.
* Even in an invisible relative parent, some (not necessarily relative norm-one) real circular unit detects every primitive upper root if $Q<(q-1)^4$.

Here visibility means that at an upper branch at least one such unit has nonsquare residue; the relative visibility property is shared by the entire fibre. It is a bound on **where a twist can detect a contact**, not a bound on the number or existence of harmonic contacts.

Write $H=\mu_q$ in $\mathbf F_Q^\times$ and $\chi$ for the quadratic character with $\chi(0)=0$. For a coset $tH$, set
$$
 S(tH)=\sum_{h\in H}\chi(1-th).
$$
If $t$ has order $q^2$, there is no zero term in its coset. The relative units
$$
 u_a(z)= z^{-(a-1)/2}\frac{1-z^a}{1-z},\qquad
 a\equiv1\pmod q,\quad a\text{ odd}
$$
detect that coset exactly when $|S(tH)|<q$. Indeed $z^a$ ranges over $zH$ as $a$ varies, and the root-of-unity centering factor is a square in the residue field. Agreement of all signs makes the ratios square, and disagreement gives a negative ratio from any choice of reference branch. These are genuine real integral units by the inverse-geometric-sum argument of #861. Their norm from $\mathbf Q(z+z^{-1})$ to $\mathbf Q(z^q+z^{-q})$ is exactly 1: multiply over $z\mapsto zh$ for $h\in H$ in characteristic zero, use $\prod_{h\in H}(1-zh)=1-z^q$, and note $(a-1)/2\equiv0\bmod q$.

The exact homogeneous second moment is
$$
 \sum_{t\in\mathbf F_Q} S(tH)^2=q(Q-q),\qquad
 \sum_{tH\in\mathbf F_Q^\times/H} S(tH)^2=Q-2q.
$$
For the first sum, the $q$ diagonal correlations contribute $Q-1$ each. For two distinct $h,j$, exclude $t=j^{-1}$ where the product is zero. The map $t\mapsto (1-th)/(1-tj)$ is a bijection from that punctured line to the field minus $h/j$. The product character equals the character of the ratio. The full character sum is zero and $h/j$ is a square, giving correlation $-1$. Subtract $S(0)^2=q^2$ and divide by $q$ for the second identity. Each invisible coset contributes $q^2$, so their number is strictly less than $k$. Frobenius preserves the absolute value of the sum, and inversion sends $S(tH)$ to $\chi(-t^{-1})S(tH)$ by $h\mapsto h^{-1}$. Among upper cosets the induced actions on the primitive parent $t^q$ form orbits of size $2f$ since $f$ is odd. This proves the bound. The sum is over **every** multiplicative coset to get the budget, but the orbit division only concerns the primitive parents.

For the absolute-unit fallback, expand the indicator of $\mu_{q^2}$ in multiplicative characters. The sum of $\chi(1-t)$ over that subgroup has absolute value at most $\sqrt Q$ by the [Jacobi-sum bound](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf) (trivial and inverse pairs have size at most 1). If all primitive powers gave the same sign, their contribution $q(q-1)$ could lose at most $q-1$ to the lower coset, forcing magnitude at least $(q-1)^2$. The strict inequality on $Q$ precludes this. The unrestricted index $a$ may now be any odd representative prime to $q$, so comparing to the reference power again gives a real unit nonresidue. This argument does not give relative norm one.

## Detecting more than a singleton

When the relative field splits at an odd place of the real lower field, number the upper places in a parent by $xh^j$ for $h=x^q$ primitive of order $q$. Write $e_j\in\mathbf F_2$ for the nonsquare bit of $1-xh^j$, and $m_j\in\mathbf F_2$ for the parity of the corresponding actual $v(B)$. The relative-unit sign bit for index $a=1+tq$ is
$$
 \sum_j m_j(e_{j+t}+e_j).
$$
The odd representative of $a$ may always be chosen without changing its action. Thus the whole parent is invisible to all these units iff the correlation word is constant. With $E(X)=\sum e_jX^j$ and $M^\#(X)=\sum m_jX^{-j}$ in the cyclic algebra over $\mathbf F_2$, this is equivalent to $\Phi_q\mid E M^\#$: in the representative of degree below $q$, a constant word is a multiple of $\Phi_q=1+\dots+X^{q-1}$. More explicitly the detector kernel consists of the multiples of $\Phi_q/\gcd(E,\Phi_q)$ in that cyclic algebra, and its dimension is $1+\deg\gcd(E,\Phi_q)$.

For a singleton, or for any two odd places in that same parent, $M^\#$ is a unit modulo $\Phi_q$: for two places use $\gcd(1-X^r,X^q-1)=1-X$ when $0<r<q$, and $\Phi_q(1)=1$ over $\mathbf F_2$ because $q$ is odd. Hence every visible parent detects any singleton or any two-place odd contribution there. If 2 is primitive modulo $q$, $\Phi_q$ is irreducible over $\mathbf F_2$, so every visible parent detects **all** nonuniform parity patterns. The same conclusion holds whenever the exact binary gcd is 1, without the primitive-root hypothesis. This is a statement per parent; products over different parents at the same rational prime can still cancel.

### Recovering parity in the sparse below-degree regime

The constant kernel has real content: complementing all $q$ parity bits leaves every relative-unit test unchanged but flips their total parity because $q$ is odd. Even a full relative rank cannot decide a rational norm unless this ambiguity is broken. No claim is made that both complementary patterns are realized by the actual harmonic values.

At a tame **below-degree** odd upper place of the actual prime-square problem the ambiguity is broken by capacity. Such a place must split in the CM extension; to have a contact it also has no order jump, since the band degree $b<q$. Its odd residue degree $f$ is at least 3, because a prime below $q^2$ cannot be $1\bmod q^2$. Each odd real upper place supplies a disjoint orbit of at least $f$ nonzero roots of $H_b$. As $X\mid H_b$, the weight in any parent is at most $(b-1)/f<q/2$. When the binary gcd is 1, therefore, the exact local unit measurements identify the unique parity word of weight below $q/2$ among the two complementary solutions. Summing its bits also gives that parent's rational norm valuation parity, since the residue degree is odd. This is a pointwise local inference conditional on full detector rank, not an argument that a marked prime exists for each root. The large split-prime sector still lacks a comparable uniform sparsity estimate.

## Arithmetic effect on the actual upper packet

Let $n=q^2$ in strict Q3 and let $B=F_n(z)F_n(z^{-1})$ in the real upper field. It is totally positive, and the actual paired harmonic terms show it is congruent to 1 mod 4 at all dyadic places after multiplying by a rational square, as in #861. Hilbert reciprocity therefore gives, for each real unit $u$,
$$
 \prod_{\mathfrak w\nmid2} \chi_{\mathfrak w}(u)^{v_{\mathfrak w}(B)}=1 .
$$
The conductor prime $q$ contributes trivially: $q^2F_{q^2}\equiv X^{q^2}\bmod q$ is a unit at every torsion branch, so $v_{\mathfrak w}(B)$ is even after unnormalizing.

For a norm-one **relative** twist, a lower real place outside $2q$ can contribute negatively only if parity of the upper valuations is **not constant** across the places above it. In fact relative tame places here have ramification index 1, and reducing $N(u)=1$ gives the product of residue-field norms equal to 1. The quadratic character of a finite-field norm equals the original residue-field character. Thus equal exponent parities give product +1 across that fibre, even if the upper field does not split at the rational prime.

Consequently an odd upper contact in a visible fibre, if it is the only odd real-upper place above its rational prime (or if its whole prime's relative-unit product is negative), forces **another rational prime in the upper packet with a nonconstant parity fibre**. It is not just another trace sign in the lower layer. For unrestricted real units only the weaker “another odd upper ideal” follows. In the prime-power cyclotomic extension any odd upper real ideal away from $q$ lies above a place split in the CM extension (unramified inert norms have even valuation); the corresponding rational residue degree is odd because $\left(\mathbf Z/q^2\mathbf Z\right)^\times$ is cyclic with a unique involution. Moreover the escaping parent must split completely in the unramified relative extension of prime degree $q$: otherwise there is just one place above it, so its parity is constant. The escaped fibre therefore has between 1 and $q-1$ odd real places. Hence if the additional rational prime has even upper *rational* valuation, there must be at least two odd upper real ideals over it. This is a genuine dichotomy between another rational odd upper valuation and a new internal upper collision. It does not prove that the former alternative holds, or that it would always escape the lower packet.

## Actual 953² and exact controls

At $n=953^2$ the fully split prime $p=9082091=10n+1$ has one actual harmonic contact $z=6048412$, of primitive order $n$ and Hensel depth one. The pinned #743 replay checks the full derivative gcd and two separate lifts. Here all 476 real primitive parents have binary gcd 1, checked at all 952 oriented parents by exact bit-polynomial Euclidean division. Thus each detects every nonuniform pattern, not only singleton contacts (the moment bound alone permits up to four entirely invisible parents). For the actual root, index $a=3813=1+4q$ gives the relative unit residue 6057156, a nonresidue, and its relative norm product is 1. Thus a different rational prime with a nonconstant upper parity fibre is forced. That prime is not identified by reciprocity, but it lies above the degree. The earlier #745 already proves additional rational parity witnesses at this degree; the new information here is a marked **upper-fibre defect**, with a unit of relative norm one, not a first proof that another rational witness exists. Indeed for $p<n$, $p\ne q,2$, the largest $P=p^e\le n$ satisfies $P>q$: if $p\le q$ use $Pp>q^2$, otherwise use $P\ge p$. The leading band $b=\lfloor n/P\rfloor$ is then below $q$, and a primitive contact requires its minimal-polynomial degree $f$ at most $b-1$ (the harmonic polynomial also has the zero root). The jump case $f\ge q$ is thus impossible. An odd upper real valuation can only occur at an odd-degree split CM place, so $f$ must divide the odd part of $q-1$. At 953 this part is 119, and 3 generates the unit group mod $953^2$ (test against the prime divisors $2,7,17,953$ of its order). The list of 119 representatives of the odd subgroup therefore exhausts the below-degree candidates. Exactly ten are odd rational primes, all with band at most $f$. No such upper real odd ideal is possible at them. At 2 and 953 the normalized packet is a unit. This verifies the cutoff without factoring a large norm or treating the ideal valuation as rational parity.

Blindness for relative units is real: $q=3,p=199$ has one invisible real primitive parent, but no actual $F_9$ contact there. Do not infer nonresidue visibility for all $p$ or treat this as a counterexample to Yamamura. A nonsplit orbit control uses $\mathbf F_{3^5}$ with $q=11$, $f=5$, $k=2$: all its primitive parents form one real orbit, and its global second moment and visibility are checked exactly.

### Exact fully split search by one cyclic convolution

At a fully split prime $p>n$ choose a primitive $n$th root $w$. Combine the coefficient of $X^n$ with the constant coefficient (only for evaluations on $\mu_n$), calling the resulting degree-below-$n$ coefficients $c_i$. In exponents modulo odd $n$, let $d=2^{-1}$. The identity
$$
 w^{ij}=w^{di^2}\,w^{dj^2}\,w^{-d(i-j)^2}
$$
gives all actual contact tests by one cyclic convolution of $(c_iw^{di^2})_i$ with $(w^{-di^2})_i$. The outside square chirp $w^{dj^2}$ is a unit and can be omitted for zero testing. The ordinary product followed by adding the $j+n$ coefficient implements the cyclic convolution exactly. A candidate with $j\not\equiv0\bmod q$ is upper, while the known derivative root condition excludes $j=0$. The small literal tests and the independent full-degree singleton replay at $p=9082091$ check the indexing; this optimization makes no claim about nonsplit primes.

The completed forward scan at $953^2$ covered **all 120 fully split primes** $p=k n+1$ with even $12\le k\le2500$, not just a subset with a prescribed quadratic character. There were **no actual roots of either layer** in that window. Trial division independently checked the same 120-prime list (first 10898509, last 2254174739). The only fully split odd prime through the earlier multipliers $k=2,4,6,8,10$ is the known $9082091$. Thus an extra upper defect forced by the theorem either has odd residue degree $7,17,119$, or, if fully split, must have $p>2270522501$. This does not exclude the nonsplit sectors in that range or compare the actual scalar parity of the omitted lower packet. On the measured replay the 120 transforms plus basic controls took 316.4 seconds; the direct single full-degree GCD pilot took 13.88 seconds by itself. Replay the forward scan with the optional argument --forward-split-953 2500.

### Complete earlier odd-residue sector at 953²

The forced extra upper defect is in fact **strictly above 9082091**. Between $n$ and that prime, an odd upper real contact must be among the same 119 residue classes modulo $n$ by the odd residue-degree and no-jump theorem (#660). One can also see the order-jump exclusion directly above $n$: with $y=x^q$ and relative degree $q$, each coefficient for $x^r$ with $1\le r<q$ would vanish. The common-denominator numerator of $\sum_{j=0}^{q-1} y^j/(qj+r)$ then has $q-1$ distinct zeros and degree at most $q-2$ because $\sum_j y^j=0$; its value at 0 is nonzero. All denominators used in this argument are units since $p>n$.

There are exactly 67 prime candidates $p=kn+r$ with $1\le k\le9$ and $r$ in the stated subgroup (independently trial-divided), with first 990349 and last 9059251. Each full characteristic-$p$ GCD of the actual harmonic polynomial against $\Phi_{q^2}$ is 1. This is an exact FLINT audit at all relevant higher odd degrees in the interval, not a claim excluding even residue-degree contacts. The five-process audit took 263.2 seconds and its ordered (index, prime, gcd degree) text checkpoint has SHA-256 dc0d1e526399ecb67ef28a12f2d3dc8b4df1f623bedfa1000ee2b8d927295d65 (including final line 'completed 67'). Run the optional --above-953 to reproduce the same 67 GCDs sequentially. Together with the complete below-degree cutoff this places the required second defect above the located singleton; it still need not be a second odd rational *upper* valuation.

~~~sh
python3 -m pip install python-flint==0.9.0 sympy==1.14.0
python3 Yamamura/Research/check_relative_unit_split_fibre.py
lake env lean Yamamura/Research/RelativeUnitSplitFibre.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py --report /tmp/relative-unit-imports.json
~~~

For the original full 953² contact arithmetic, extract the Python checker from pinned #743 and pass it with --pinned-953; the new checker verifies its byte digest first. The Lean module checks the correlation-to-second-moment expansion, finite bad-coset/orbit inequalities, permutation norm and constant-parity product, and the chirp exponent identities. The character correlations, norm link and Hilbert argument are paper mathematics verified separately by the exact controls.

First unresolved: for an arbitrary prescribed strict-Q3 prime root, force a contact/angle or force the rationally odd alternative of the auxiliary escape condition to survive the lower packet. This theorem controls the necessary structure of further cancellations; it is not a pointwise selector.
