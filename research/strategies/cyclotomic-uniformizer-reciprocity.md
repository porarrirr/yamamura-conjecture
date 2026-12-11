# A compulsory odd ideal in every squarefree group of conductors

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7637661286), mathematical research, exploration node `target`. Related to #476, #512, #539, #661, #664, #686 and #688. Paper proof candidate with [Lean algebra](../../Yamamura/Research/UniformizerReciprocity.lean).

## Pointwise statement

Let $n=s^2>1$ be odd, $M=2^{\lfloor\log_2 n\rfloor}$ and $3M/2<n<7M/4$ (strict Q3). Put $L=\operatorname{lcm}(1,\ldots,n)$, $A=L F_n$, and for $1<d\mid n$ let
$$
K_d=\mathbb Q(\zeta_d),\qquad A_d=A(\zeta_d).
$$
Use primitive roots. Count prime ideals separately in each field, with integer valuations. For **every prescribed** such $n$ the following hold.

1. For every squarefree $r>1$ dividing $n$, some $d$ with $\operatorname{rad}(d)=r$ has an odd prime ideal dividing $A_d$ to odd depth. For composite $r$ one can take $d=r$. For a prime $r=q$ one can take $d=q$ or $q^2$. This gives at least $2^{\omega(n)}-1$ different conductor/ideal pairs. The underlying rational primes can coincide.
2. There is a computable sign on each odd-depth ideal such that **in every group indexed by $r$ the product of signs is $-1$**. For prime-power degrees all contributing ideals are away from the degree prime. The sign equations hold simultaneously for all choices of the primitive roots in the probes.
3. If the rational discriminant is a square, each group forces a collision as specified in §4. A separate equation at **each** prime-power conductor forces a second completely split rational prime whenever a single prime has a nonzero projection as in §5. At the actual opposite pair of #664 this forces a different prime $p'\equiv1\pmod{121607}$ at the same lower conductor, including on infinitely many strict-Q3 powers.

The first assertion makes no assumption about the discriminant, the splitting of 2, class numbers or an exceptional-set estimate. We work in the complex fields. The anti-invariant part of the probe $1-\zeta_d$ supplies a bit lost by taking real norms first.

## 1. The dyadic pairing

We use quadratic Hilbert reciprocity (the product over all places of a number field is 1) and the standard odd-place formula. For an odd place of residue character $\chi$, uniformizer $\pi$ and units $u,v$, it reads
$$
(\pi^i u,\pi^j v)=\chi((-1)^{ij}u^j/v^i).
$$
These are the classical Hilbert symbol product and tame symbol formulas, e.g. Neukirch, *Algebraic Number Theory*, Chapters V–VI. We give the dyadic calculation explicitly.

At an unramified extension of $\mathbb Q_2$ with residue field $k$ and Frobenius $\sigma$, define for units
$$
\lambda(u)=\overline{(u^2/\sigma(u)-1)/2}\in k.
$$
This is additive under products and kills Teichmüller units. If $u$ is a Teichmüller unit times $1+2a$, then $\lambda(u)=\bar a^2$. For units $u,v$,
$$
(u,v)=(-1)^{\operatorname{Tr}_{k/\mathbb F_2}(\lambda(u)\lambda(v))}.
$$
Indeed the Teichmüller parts are squares. For $u=1+2a$, $v=1+2b$ the norm test reduces to $y-ay^2=b$ modulo 2. A solution lifts by Hensel and $(1+y)^2-u y^2=1+2b$. Conversely if $a$ is a unit, $\sqrt u-1$ is Eisenstein, hence an integral basis generator, and a norm preimage of a unit is integral. Writing it as $x+y\sqrt u$ gives $x-y\equiv1\pmod2$ and reducing the norm modulo 4 yields the displayed test. For nonunit $a$ it is always soluble. For unit $a$ the Artin–Schreier criterion is $\operatorname{Tr}(\bar a\bar b)=0$, unchanged by squaring.

Write $z=\zeta_d$ and $c=\overline{(L/M-1)/2}$. At 2 the only terms of $M F_n$ surviving modulo 4 have exponents $M/2,M,3M/2$. In particular $A_d$ is a dyadic unit and nonzero. Removing the root of unity $z^M$ gives
$$
\lambda(A_d)=c+z^M+z^{-M}
$$
in the residue field. For $a$ coprime to $d$, put $w=z^a$. Then
$$
\lambda(1-w)=w/(1+w),\qquad \lambda(1+w)=w/(1+w^2).
$$
The two values of the first expression at $w,w^{-1}$ add to 1. The second expression is unchanged by inversion.

Summing traces over all dyadic places counts every primitive $d$-th root in characteristic two once, since $d$ is odd and the places are Frobenius orbits. Pair inverse roots in that **whole** sum, even if they belong to different places. The resulting exponents of $-1$ in the dyadic products are
$$
\begin{aligned}
(A_d,1-z^a)_2 &: c\,\varphi(d)/2+\mu(d)\pmod 2,\\
(A_d,1+z^a)_2 &: 0.
\end{aligned}
$$
Here the subscript denotes the product over 2. Indeed $M$ permutes primitive exponents by multiplication, and the sum of the primitive roots is $\mu(d)$ by Möbius inversion. This calculation works on the whole upper half $3M/2<n<2M$.

## 2. Odd-place signs for mixed conductors

For an odd prime ideal $P$ of $K_d$, let $m_P=v_P(A_d)$ and $f_P$ be its absolute residue degree. When $d$ has at least two prime factors, $1-z^a$ is a unit everywhere finite since $\Phi_d(1)=1$. Set
$$
s_P(a)=\chi_P(1-z^a),
$$
where $\chi_P$ is the quadratic character of the residue field. The complex places contribute 1. Since $4\mid\varphi(d)$, reciprocity gives
$$
\prod_{P\nmid2}s_P(a)^{m_P}=(-1)^{\mu(d)}.
$$
This includes primes over divisors of $n$ and $d$. For a mixed squarefree conductor the product is negative. For all its higher lifts with the same radical it is positive.

## 3. Prime-power conductors, including a singular center

Fix $q\mid n$, write $k=v_q(n)$ (even), $e=v_q(L)$ and $C=A(1)$. At $d=q^j$, $1\le j\le k$, use the same sign away from $q$. The sole place above $q$ has uniformizer $\pi=1-\zeta_{q^j}$ and residue field $\mathbb F_q$. Put
$$
w=v_q(C),\quad
U=\chi_q((-1)^w C/q^w),\qquad
V=\chi_q((-1)^e L/q^e).
$$
At this place use the corrected sign $s_P(a)=UV\chi_q(a)$. We claim the local Hilbert symbol is $U s_P(a)^{m_P}$.

For completeness, expand as in #512,
$$
F_n(1+X)=F_n(1)+\sum_{i=1}^n \binom ni X^i/i.
$$
With $X=-\pi$, write $t=v_q(i)$ and normalize $v_q(q)=1$. The valuation of a nonconstant term after clearing is at least
$$
e+\max(0,k-t)-t+q^{t-j+1}/(q-1).
$$
The successive differences are negative up to $t=j$ and positive thereafter, using $j\le k$. At $t=j$ only $i=q^j$ can attain the minimum, and $\binom{n-1}{q^j-1}\equiv1\pmod q$ by its product formula. Thus the variation has valuation $e+k-2j+1+1/(q-1)$ and cannot tie with $w$.

If $C$ dominates, $m_P=\varphi(q^j)w$ is even and the symbol equals $U$, using $q/\pi^{\varphi(q^j)}\equiv-1$ by the product over primitive exponents and Wilson's theorem. If the variation dominates, its leading term is
$$
(L n/q^{2j})\binom{n-1}{q^j-1}(-\pi)^{q^j}.
$$
Then $m_P=\varphi(q^j)(e+k-2j)+q^j$ is odd. The sign of the odd power of $-\pi$ cancels the tame symbol sign. The factor $n/q^k$ is square, $e+k-2j\equiv e\pmod 2$, and $(1-z^a)/\pi\equiv a$ at this place. This gives $V\chi_q(a)$ as claimed.

Take the product for $j=1,2$. The two $U$ factors cancel and $\sum_{j=1}^2\varphi(q^j)/2=(q^2-1)/2$ is even. Only $\mu(q)$ remains in the dyadic exponent. Thus the corrected odd-place product is $-1$. The same argument for all $1\le j\le k$ gives $-1$ again. For $n=q^k$ the reduction of $A_d$ at $q$ is $L/q^k\ne0$ modulo $q$ since only the degree-$n$ term survives. Hence all marked odd depths in this case are at other rational primes.

## 4. The exact remaining collision condition

The monic derivative $S_n=(X^n-1)/(X-1)$ gives
$$
D_n=\operatorname{disc}(F_n)=n L^{1-n}\prod_{d\mid n,\ d>1}N_{K_d/\mathbb Q}(A_d).
$$
All the norms are positive and the prefactor is a rational square. Thus the square hypothesis is exactly
$$
\sum_{d\mid n,\ d>1}\sum_{P\mid p} f_P m_P=0\pmod2\qquad\text{for every rational prime }p.
$$
For one radical group extend its signs by $+1$ on all other conductors. The product over all odd-depth places remains $-1$. Under the square hypothesis we may multiply each $s_P$ by $c_p^{f_P}$ for **arbitrary** $c_p\in\{1,-1\}$ without changing that product. Consequently at least one rational prime has either

* an odd-depth even-residue-degree place carrying sign $-1$, or
* two odd-depth odd-residue-degree places with unequal signs.

Otherwise choose $c_p$ to be the common sign on odd-degree odd-depth places (arbitrary if absent). This kills the product. In particular an isolated odd-degree marked place cannot explain the square hypothesis. An even-degree place contributes an even rational valuation by itself.

For $n=q^{2t}$ the first alternative is more restrictive. Write $f=f_P$ even, $x=\bar\zeta_{q^j}^a$, $Q=p^{f/2}$. Then $x^Q=x^{-1}$ by uniqueness of the involution modulo $q^j$. Since $x$ has odd order dividing $Q+1$,
$$
\chi_P(1-x)=((1-x)^{Q-1})^{(Q+1)/2}
=(-x^{-1})^{(Q+1)/2}=(-1)^{(Q+1)/2}.
$$
Thus this alternative requires $Q\equiv1\pmod4$. For example, when $q\equiv3\pmod4$ it requires $p\equiv1\pmod4$. Both alternatives refer to actual valuations, including their depth parity. They do not follow just from counting roots of a reduction.

### A finite-field formulation for every prime-power degree in the range

For $n=q^{2t}$ define $H_p(X)$ at each odd $p\ne q$ as the monic product of the irreducible factors of $S_n$ modulo $p$ whose associated ideal depth in $A$ is odd. The factors correspond bijectively to the places above $p$ across the nonidentity conductors, since $p\nmid n$. In particular $H_p\mid\gcd(S_n,A)\bmod p$ and the product is 1 off a finite set. Taking $a=1$ on all levels, the residue-field norm of $1-x$ for a root of a monic irreducible $h$ is $h(1)$. The full sign equation becomes
$$
\prod_{p\ne 2,q}\left(\frac{H_p(1)}p\right)=-1.
$$
Consequently a square discriminant forces some **even-degree** $H_p$ with nonsquare $H_p(1)$. This condition already applies to a single specified degree. The blanket exclusion of this event even at locally square primes fails, as shown [here](../failures/uniformizer-angular-rescue.md). The sign of the full reduced gcd cannot be substituted without controlling even positive depths.

## 5. A second completely split prime, forced without a size search

At a single $d=q^j$ use instead $1+z^a$, a unit since $\Phi_d(-1)=1$. Section 1 and reciprocity give, for every $a\in G=(\mathbb Z/d)^\times$,
$$
\prod_p W_p(a)=1,\qquad W_p(a)=\prod_{P\mid p}\chi_P(1+z^a)^{m_P}
$$
over odd primes. These signatures are indexed by rational primes. At $p=q$ the signature is constant since $z$ reduces to 1. At $p\ne q$, $W_p(pa)=W_p(a)$ by Frobenius. If $f=\operatorname{ord}_d(p)$ is even then $W_p$ is identically 1. Indeed $1+x=x^{1/2}(x^{1/2}+x^{-1/2})$ using the odd-order square root, and the parenthesis lies in the index-two subfield, hence is square in the residue field.

For every odd prime $\ell\mid |G|$ pick $h_\ell$ of order $\ell$ and apply all the commuting operations
$$
(\Delta_h W)(a)=W(a)W(ha).
$$
Call the result $B_p$. If $|G|$ is a power of two the empty operation means the identity. Assume $q\nmid A_d$ at the ramified place, as always for $n=q^{2t}$, or that at least one operation occurs. Then $B_p=1$ identically unless $p\equiv1\pmod d$. Indeed if $f>1$ is odd then the cyclic group $G$ has a unique subgroup of each order $\ell\mid f$, so one operation kills $W_p$. The preceding even-degree calculation handles all other nonsplit cases.

It follows that **if $B_p(a)=-1$ for one prime, a different prime $p'\equiv1\pmod d$ has $B_{p'}(a)=-1$ at the same argument**. It necessarily has an odd-depth linear place at this conductor. The conclusion uses neither rational squareness nor any assumption on the other primes. In particular a locally square collision can require a second split prime even when its two rational valuation contributions cancel. The second prime may itself have multiple odd-depth places.

### Two fixed inputs and infinite families

Use the pair of #664 at $q=121607$, $n=q^2$, $p=729643=6q+1$. Take $d=q$. The supplied [standalone replay](../../Yamamura/Research/check_uniformizer_companion.py) checks primality, the exact gcd of $X^q-1$ with the leading harmonic polynomial, both lifted values and the four signs. The only roots are $596920,584262$ and the divided digits of $pF_n$ are $265461,489549$. Thus both have depth one. Since $q-1=2\cdot41\cdot1483$, take $h_{41}=90621$, $h_{1483}=119834$. The four values of $W_p$ at $1,h_{41},h_{1483},h_{41}h_{1483}$ are $(-,+,-,-)$. Hence $B_p(1)=-1$. This proves existence of the other split prime without factoring the critical norm or examining any candidate for that prime.

For $q=7307$, $p=102299$, the two roots $82597,64415$ give divided digits $93088,33108$. Here $q-1=2\cdot13\cdot281$, the shifts are $1573,1376$ and the signs are $(+,+,+,-)$. This forces another split prime even though $H_p(1)$ is nonsquare and the full local discriminant is square. The [obstruction record](../failures/uniformizer-angular-rescue.md) details the independent local test.

For either pair, the same companion conclusion holds for infinitely many $n'=q^{2t}$ in strict Q3. Here are the details of the digit transfer used in #664. Let $E=\lfloor\log_p n'\rfloor$. Require $E\ge2$ and
$$
q^2\le n'/p^{E-1}<q^2+1.
$$
In $p^E F_{n'}$ modulo $p^2$ only the denominators divisible by $p^{E-1}$ survive. At order-$q$ roots the exponent $p^{E-1}$ is the identity. The surviving nonconstant sum is exactly that of $p F_{q^2}$ and the constant disappears. Thus the same two roots survive with both divided digits decreased by one, still nonzero. The scalar $L_{n'}/p^E$ is a unit and does not affect depths. To obtain the required exponents, take returns to zero of $(t-1)(2\log_2 q,2\log_p q)$ modulo 1 with the second coordinate small and positive. The closure of a torus rotation is a compact subgroup with arbitrarily late positive iterates dense in it. The second coordinate is irrational, so arbitrarily small nonzero returns have nonzero second coordinate, and inversion in the closure permits the positive side. The first coordinate keeps the initial strict dyadic inequalities, and the second gives the displayed one-sided interval by continuity.

## Verification and open step

The Lean module proves the norm and Frobenius algebra, inverse-pair summation, even-layer sign cancellation, the parity argument with arbitrary rational rows, and the cancellation and companion lemmas for commuting differences. Hilbert reciprocity, the local-field reductions, the discriminant identity, the orbit argument and the infinite family are written mathematics. The finite computation checks the two inputs to §5 and the local obstruction at the second one.

```sh
uv run --no-project --python 3.12 --with python-flint==0.9.0 python Yamamura/Research/check_uniformizer_companion.py
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/imports.json
```

The unresolved pointwise step is to rule out simultaneous realization of §4 by the actual odd depths with every rational row even. A simple sufficient condition is that for one group and one choice of exponents every marked even-degree place has even depth and all odd-degree places of odd depth over a common prime have the same sign after extension by $+1$. Section 5 constrains how failures of that condition can be distributed, but neither it nor the compulsory ideal alone proves the rational discriminant nonsquare.
