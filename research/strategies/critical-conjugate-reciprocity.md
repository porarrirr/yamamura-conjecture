# Separating all conjugates after removing a locally square collision

Mathematical research for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7639209319), exploration node `target`. Paper proof candidate with [Lean algebra](../../Yamamura/Research/CriticalConjugate.lean) and an [exact replay](../../Yamamura/Research/check_critical_conjugate.py). Related to #689, #692, #693, #694, #695 and #696. No route or endpoint change.

## Claims

Write $q=7307$, $m=(q-1)/2=13\cdot281$, $E=\mathbb Q(\zeta_q)^+$ and $n=q^k$ for even $k\ge2$. Let
$$
 A=L F_n,\quad L=\operatorname{lcm}(1,\ldots,n),\qquad
 C_j=N_{\mathbb Q(\zeta_{q^j})/E} A(\zeta_{q^j}),\qquad
 R_j=N_{E/\mathbb Q} C_j,\quad 1\le j\le k .
$$
For each $E$-prime take the row of its valuation parities on the $2m$ conjugates of $C_{k-1},C_k$, retaining the two families separately. Ranks are binary.

1. At $n=7307^2=53392249$ these rows have **rank 7306 even after removing every rational prime at most $n$**. This includes the actual locally square collision at $102299$ of #695. The rational valuation rows of $(R_1,R_2)$ above $n$ therefore have rank two. In particular some $p>n$ has odd valuation in the full rational discriminant.
2. At the same degree the rows over $p>n$ with $p\equiv1\pmod q$ alone have rank at least **6720**. In particular at least two distinct such primes are needed, including one $p\equiv1\pmod{q^2}$ with an odd-depth primitive upper place.
3. For a bounded-gap set of even exponents $k$, including arbitrarily large ones in strict Q3, the last two layers have the same lower bound **6720** on rows over
   $$
   p>q^k,\qquad p\equiv1\pmod{q^{k/2}}.
   $$
   At least two such primes occur, one with $p\equiv1\pmod{q^{k/2+1}}$ on the upper layer. The two rational norms are independent without the height restriction. The full discriminant is nonsquare on this family by a separate band test.
4. On the same bounded-gap family one can keep the locally square two-sign collision of #695 at $P=102299$. After removing $P$, the conjugates of the two top layers and the product of **all remaining layers** have rank **10959**. All seven nonempty products of the three rational norms are nonsquares. At least three distinct primes other than $P$ congruent to 1 modulo $q$ contribute at the ideal level.

The number 7306 counts independent columns over the real field. A rational prime can supply $m$ rows. The small band tests already settle rational nonsquareness at the anchor. The new information is independence of *all translated partial products* outside the small primes, and the large splitting depth for a fixed base along the tower.

## Two descent steps

Here is a general test applicable before specifying the numerical prime. Take $q$ odd prime, $2$ generating $(\mathbb Z/q)^\times/\{\pm1\}$, $m=(q-1)/2$. Let $\sigma$ be the automorphism induced by squaring the root. Work in $B=\mathbb F_2[T]/(T^m-1)$. For $C\in E$ take the $m$-bit word of a quadratic character on $\sigma^i C$ as a polynomial with coefficient $i$. A product of translates with coefficients $x_i$ acts on the word by multiplication by $\sum_i x_i T^{-i}$. This reversal is a bijection. The same convention works for valuation parities. If a two-by-two matrix of such words for two primes and two elements has determinant a unit of $B$, then their $2m$ translates are independent modulo squares. Indeed any square gives zero at both whole orbits of primes where the elements are units. Apply the adjugate. This only uses a Bezout identity with $T^m-1$.

**From squares to ideals.** Suppose the conjugates of a circular unit realize full signature rank at infinity. Then every totally positive element of $E$ with even valuations everywhere is a square. To see this, $E$ has unit rank $m-1$ and torsion $\{\pm1\}$, so the signatures identify the units modulo squares with all $m$ bits. The circular units surject onto this quotient. Their finite index is odd and equals the real class number by the prime-power circular unit index formula, as stated in [Dummit, Nagoya Math. J. 238 (2020), introduction and proposition](https://www.cambridge.org/core/journals/nagoya-mathematical-journal/article/note-on-the-equivalence-of-the-parity-of-class-numbers-and-the-signature-ranks-of-units-in-cyclotomic-fields/DFAAD1914CA2C856EA78ECBE4E2E2BC9). Thus the square root ideal is principal. Dividing by the square of its generator leaves a totally positive unit, hence a square. The distinction between signatures of arbitrary units and of circular units matters here.

**Removing a prime.** Suppose $D$ is any product of the translates in question, totally positive, a unit congruent to 1 modulo 4 at 2, and has even valuations away from an odd prime $P$ splitting completely in $E$. If a unit $u$ has invertible word of quadratic characters at the places above $P$, then $D$ has even valuations there as well. Apply quadratic Hilbert reciprocity to $D$ against every conjugate of $u$. At infinity $D$ is positive. At 2 adjoining $\sqrt D$ is split or unramified, since $(1+\sqrt D)/2$ satisfies a monic integral quadratic with separable reduction. Units are norms there. At odd places the symbol is the residue character of the unit raised to the valuation of $D$. Thus the valuation vector above $P$ is orthogonal to every cyclic shift of the unit word, so it vanishes. These are the usual local norm test, tame formula and product formula for the quadratic Hilbert symbol, as in #689. More generally the same argument removes any set on which the corresponding unit equations are injective on the possible valuation vectors.

The harmonic inputs have these properties. The critical values are nonzero since at 2 the unique denominator with maximal 2-part $M$ gives $MF_n(z)\equiv z^M\bmod 2$. Norms to the real field are totally positive. In strict Q3, $3M/2<n<7M/4$, we have
$$
 MF_n(z)z^{-M}\equiv 1+2(z^{-M/2}-z^{M/2})\pmod4
$$
by keeping the three contributing denominators. The inverse-root pair cancels the correction and $(L/M)^2\equiv1\bmod4$. Every $C_j$ is a product of these pairs. At $q$ the final term is the only one surviving in $A$ modulo $q$, so all values are units. Finally $F_n'=1+\cdots+X^{n-1}$ gives
$$
 \operatorname{disc}(F_n)=n L^{1-n}\prod_{j=1}^k R_j .
$$
The prefactor is square. All depths used below are those of the actual normalized harmonic values.

## Exact inputs at the anchor

Here $2$ has order $7306$ modulo $q$. Use the circular unit
$$
 u=\zeta_q^{(1-g)/2}\frac{1-\zeta_q^g}{1-\zeta_q},\qquad g=q+2.
$$
At an embedding indexed by $a=2^i\bmod q$ in $[1,q-1]$ its sign bit is $\lfloor ga/q\rfloor\bmod 2$ by the sine quotient. At $P=102299=14q+1$ take $y=82597$ of order $q$. Its word is given by the Legendre symbols of $1+y^{2^i}$, since odd-order roots are squares. Both binary polynomials are coprime to $T^m-1$, with weights 1827 and 1821 respectively. We use 1 for a negative sign.

For each probe $p$ in the table, $p\equiv1\bmod q$ and $2p<n<3p$. Write $y$ for the indicated primitive $q$-th root in the residue field. The character of $\sigma^i C_j$ is the Legendre symbol of
$$
 (2^{q^{j-1}}+y^{2^i})(2^{q^{j-1}}+y^{-2^i}).
$$
Indeed $p F_n(X)\equiv (X(X+2)/2)^p\bmod p$. The norm over each fiber $X^{q^{j-1}}=y^{\pm 2^i}$ multiplies $X+2$ to the displayed factor. The two products of $X$ cancel, the common scalars occur an even number of times and Frobenius preserves the character. The calculation uses the complete fiber, so the upper roots need not split. It works at any second-band depth with $p^a$ in place of $p$ in the normalization and exponent.

| $p$ | $y$ | weight at $j=1$ | weight at $j=2$ |
|---:|---:|---:|---:|
| 17799853 | 10499452 | 1826 | 1821 |
| 18194431 | 8855604 | 1779 | 1807 |

No entry vanishes. The determinant polynomial has gcd 1 with $T^m-1$, as checked by extended gcd. At $T=1$ the rows are $(0,1),(1,1)$.

To account for every prime $r\le n$ other than $2,q$, let $f=\operatorname{ord}_q(r)$. If $f$ is even the relative residue degree from $E$ to either cyclotomic field is even, since the decomposition group contains inversion. Hence all $E$-valuations are even. Otherwise $f\mid m$. For $r^a\le n<r^{a+1}$ put $b=\lfloor n/r^a\rfloor$. We have $b<q$ since either $b<r<q$ or $r>q$ and $a=1$. After removing Frobenius and a monomial the reduction is
$$
 H_b=\sum_{i=1}^b X^{i-1}/i .
$$
An order-$q^j$ contact requires $f\le b-1$ and $r(f+1)\le n$. For $j=2$ the order cannot jump to $qf$ by degree, so for each residue $x\bmod q$ only $r=x^q\bmod q^2$ in $[1,n-1]$ is possible. This is the unique lift of order $f$ by simple-root lifting. For $j=1$ take every $r\equiv x\bmod q$ up to the bound. The replay uses trial division and computes the primitive part of $\gcd(H_b,X^{q^j}-1)$ by removing its gcd with $X^{q^{j-1}}-1$. There are 1639 lower gcds and no surviving upper candidates. The only nonconstant answer is
$$
 r=P,\quad j=1,\qquad X^2+57586X+17064=(X-82597)(X-64415)\pmod P.
$$
Consequently a product with even valuations above the degree has even valuations except possibly above $P$. The unit test removes $P$ irrespective of the two depths or angular digits. The infinite signatures and the two probes now give independence. Summing all conjugates in either layer gives the rational norm. A rational squareclass relation supported at primes at most $n$ would therefore give the corresponding nonempty relation among the $2m$ columns above $n$.

## Projecting onto primes with large splitting depth

Here $m$ is odd. Inside $B$ use
$$
 t=(1-T^{m/13})(1-T^{m/281}).
$$
Its image $tB$ has dimension $\varphi(m)=3360$. Indeed $T^m-1$ is separable in characteristic two, and $t$ is nonzero exactly on the primitive $m$-th roots among its roots. A valuation word over an unramified rational prime is invariant under its Frobenius subgroup acting on $E$, since this subgroup fixes the place. If that subgroup is nontrivial, it contains the subgroup of order 13 or 281. Thus $t$ kills the word. The only remaining primes are $r\equiv\pm1\pmod q$. For the negative sign the relative residue degree is even, so that word also vanishes.

Restrict the two coefficient polynomials to $(tB)^2$. Independence on all retained rows now forces rank at least $2\cdot3360$ on the surviving rows: the discarded words already annihilate this subspace. This holds first at the anchor with the height cutoff above. Any one rational prime contributes at most $m=3653$ rows, so at least two are necessary. Restricting just the upper coefficient polynomial shows that some such prime occurs on the upper layer itself. The order bound below gives its full splitting at the anchor.

## Moving the two layers, keeping the same base

For the infinite family use $p=17799853,17902151$ and write $p-1=q h_p$ with $h_p=2436,2450$ respectively. Choose $D$ divisible by 2 and both orders of $q$ modulo $h_p$. For $k>2$ on $k\equiv2\pmod D$,
$$
 q^{k-1}\equiv q,\qquad q^{k-2}\equiv q(q^{-1}\bmod h_p)\pmod{p-1}.
$$
The latter exponent differs from the anchor exponent 1 modulo $q$. Using the actual moving exponents in the fiber formula gives the following second invertible matrix, with no zero evaluations.

| $p$ | $y$ | weight at $j=k-1$ | weight at $j=k$ |
|---:|---:|---:|---:|
| 17799853 | 10499452 | 1821 | 1821 |
| 17902151 | 12613340 | 1844 | 1855 |

Consequently whenever both probes are in the second band, descent gives full rank on **all** finite places. Also the original rational discriminant is nonsquare there. Indeed at the first probe the full normalized resultant has character that of $3(1+2^n)$, negative at the anchor and unchanged since $n\equiv q^2\pmod{p-1}$. This follows by multiplying $X(X+2)/2$ over all nonidentity roots and using $G_n(-2)=(1+2^n)/3$ for $G_n=F_n'$. It does not require multiplying the two moving rows to represent the other layers.

We now remove small primes **on the projected subspace**. Use the progression method of [#595](https://github.com/porarrirr/yamamura-conjecture/pull/595), applying it only after the cyclic projection. Suppose $r\equiv1\pmod q$, $r\le q^k$, and a primitive $q^j$-th root $x$ is a contact, for $j=k$ or $k-1$. Write
$$
 Q=\operatorname{ord}_{q^j}(r)=q^i,\quad
 i=\max(0,j-v_q(r-1)),\quad r\ge 1+2q^{j-i}.
$$
The order formula follows by binomial expansion on successive $q$-powers. With $b$ the leading base-$r$ digit of $n$, we have $b<q^{k-j} Q/2$. For $j=k$ this is impossible by degree. For $j=k-1$ and $Q>1$ use the following Cauchy argument.

The leading sum $\sum_{a=1}^b x^a/a$ vanishes by Frobenius. We need $b>Q$ by degree. Write $b=Qv+s$, $0\le s<Q$, and $y=x^Q\in\mathbb F_r$. The powers $x,\ldots,x^Q$ form a basis. Grouping by indices $a=h+Qw$, $1\le h\le Q$, gives $Q-s$ row polynomials of length $v$ and $s$ of length $v+1$, all vanishing at $y$. Within each length their entries $1/(h+Qw)$ form a Cauchy matrix of maximal rank by the determinant formula, since $b<r$. The nonzero vector of powers of $y$ implies $Q-s\le v-1$ and $s\le v$. Hence $v\ge(Q+1)/2$ and $b\ge Q(Q+1)/2>qQ/2$, impossible.

This leaves $r=1+c q^{k-1}$ with even $2\le c<q$. For every such $c$ fix a prime divisor $\ell_c$ of $1+cq$, and enlarge $D$ by the orders of $q$ modulo these primes. For $k>2$ every candidate is divisible by the corresponding $\ell_c$ and larger than it. Thus no small prime contributes on the projected subspace.

The desired $k$ occur with bounded gaps. On $k=2+Dv$ follow the three simultaneous fractional logarithms of $q^k$ in bases 2 and the two moving probes. At $v=0$ the three open conditions (strict Q3 and two strict second bands) hold. Returns to this neighborhood under the torus translation have bounded gaps: in the compact closure of its cyclic subgroup the forward orbit is dense, and finitely many backwards translates of the neighborhood cover it. This argument uses no joint independence of logarithms. Remove $v=0$ itself.

Finally suppose $r>n$, $r\equiv1\pmod q$ and a contact occurs at either layer. Use the same $Q=q^i$. If $Q>1$, put $v=n/Q$. The nonconstant residues $h=1,\ldots,Q-1$ in the basis $1,x,\ldots,x^{Q-1}$ force
$$
 \sum_{w=0}^{v-1}\frac{y^w}{h+Qw}=0 .
$$
Here $y=x^Q\ne1$ and $y^v=1$. After pooling denominators the numerator as a polynomial in $h$ has degree at most $v-2$ because $\sum_w y^w=0$. At 0 it is $\prod_{w=1}^{v-1}Qw\ne0$. None of the tested $h$ is a pole. Thus $Q-1\le v-2$ and $i<k/2$. The last inequality holds also for $Q=1$. It gives $v_q(r-1)\ge k/2$ on the penultimate layer and $\ge k/2+1$ on the upper. This finishes the height and splitting claims, including $k=2$ for the anchor. A nonzero valuation parity of a relative norm always entails at least one actual odd-depth ideal above that place.

## Keeping the collision and the entire remaining product

Add $18194431$ as a third moving probe, still in the second band at $k=2$. Make $D$ divisible by **twice** the orders of $q$ modulo each $h_p$, retaining the other requirements. For $k>2$ include the block $C_* = \prod_{j=1}^{k-2} C_j$ in addition to $C_{k-1},C_k$. At each probe let $W_i$ denote the binary word for exponent $q^i$ in the fiber formula. The sequence starting at $i=1$ has period dividing the order modulo $h_p$, since these exponents are zero modulo $q$. Thus $\sum_{i=1}^{k-2}W_i=0$ and the word of $C_*$ is $W_0+W_{k-2}$. This accounts for the full lower product including the exceptional exponent 1.

The replay verifies a unit determinant for the three columns $W_0+W_{k-2},W_{k-2},W_{k-1}$ at the three probes in order $17799853,17902151,18194431$. At $T=1$ the rows are $(1,1,1),(0,0,1),(0,1,1)$. The same adjugate proof and removal of $P$ therefore give rank $3m=10959$ away from $P$. In particular every nonempty choice of the three rational norms has an odd valuation away from $P$. The projected subspace has dimension $3\cdot3360=10080>2m$, requiring at least three distinct rational primes congruent to 1 modulo $q$, other than $P$. The height cutoff proved for the last two layers need not hold for the third prime.

One may simultaneously keep the local collision of [#695, fixed revision](https://github.com/porarrirr/yamamura-conjecture/blob/00b49a29b0fae7bf2fef22c7970aedcbf1cb3a65/research/failures/collision-sign-constant-pencil.md). Here are the extra recurrence conditions. Put $n_0=q^2$, $b=\lfloor n_0/P\rfloor=521$ and
$$
 J=P\operatorname{lcm}_{1\le d\le b+2}(P^d-1).
$$
Since $P-1=14q$ and $b+2<q$, $v_q(J)=1$. Enlarge $D$ by the order of $q$ modulo $J/q$, so $q^k\equiv n_0\pmod J$. Include base $P$ in the torus return, requiring its phase displacement to be small and positive. This open set meets the orbit closure: arbitrarily close returns have nonzero displacement in this coordinate by irrationality, and the closure is closed under inversion. Visits again have bounded gaps. We then have $\lfloor n/P^{a-1}\rfloor=n_0$ for $a=\lfloor\log_P n\rfloor\ge2$.

In the notation above, $X$ has order dividing $J$ modulo $(X-1)(X-82597)(X-64415)H_b$ by the degree bound and the factor $P$ killing nilpotents. Hence the stationary gcd and the quotient of $G_n$ by the stationary pair modulo $H_b$ are unchanged. The regular resultant remains 11181 modulo $P$, since its leading-coefficient correction uses the degree modulo $P-1$. In $P^a F_n$ modulo $P^2$ only multiples of $P^{a-1}$ survive in the sum, and reindexing at the two Teichmüller roots reproduces the nonconstant part of $P F_{n_0}$. As checked in [the local replay of #695](https://github.com/porarrirr/yamamura-conjecture/blob/00b49a29b0fae7bf2fef22c7970aedcbf1cb3a65/Yamamura/Research/check_collision_sign_pencil.py), the two divided digits go from $(93088,33108)$ to $(93087,33107)$. Their product times 11181 gives the square unit 80134 modulo $P$. The two local Hasse signs remain $(-1,+1)$. Neither this numerical sign nor the angular digits are needed by the removal argument.

## Reproduction and limits

Use Python 3.12.11 with python-flint 0.9.0. The checker uses only the two signature matrices via their cyclic rows, the anchor and moving probe matrices via their rows, and the specified below-degree filters at $7307^2$. No large harmonic norm is computed.

```sh
uv run --no-project --python 3.12 --with python-flint==0.9.0 python Yamamura/Research/check_critical_conjugate.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/imports.json
```

Lean checks the Bezout and adjugate implications, conditional removal and separation, subgroup annihilation, two-row necessity and the dyadic pair algebra. The field theory, reciprocity, rank-to-prime arguments and infinite family are on paper. The finite checks above are executable arithmetic.

The projection kills the augmentation (the sum of all coefficients), so the projected rank by itself says nothing about the parity of the full rational product. In fact if every probe has positive total character, the matrix at $T=1$ kills the all-ones vector. No number of such probes gives a unit determinant on the whole ring. The point of the descent is to locate support of the translated partial products after removing primes, once suitable character data are available. At unbounded exponents the above-degree splitting assertion does not assert rational noncancellation at those same primes. For general degrees the first open problem here is to obtain an obstruction in the augmentation component when the available second-band probes all have positive total character. Full circular signature rank is also a hypothesis to check, not an assertion for all primes. No proof of the fixed all-degree target is claimed.
