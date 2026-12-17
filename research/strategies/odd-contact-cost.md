# An unconditional lower bound for the multiplicities needed for cancellation

Paper argument for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The finite counting argument and a conditional Galois implication have Lean counterparts.
The arithmetic construction of the input data below is a proof candidate.

## 1. Statement

Let $m\ge3$ be odd, $n=m^2$, $M$ the largest power of two below $n$,
and assume $3M/2<n<7M/4$. Set
$$
 L=\mathrm{lcm}(1,\ldots,n),\qquad
 A=L\left(1+\sum_{i=1}^n X^i/i\right),\qquad G=(X^n-1)/(X-1).
$$
Use the **same** $A$ at every $d\mid n$, $d>1$. Write
$$
 R_d=\mathrm{Res}(\Phi_d,A),\quad W=\mathrm{Res}(G,A)=\prod_d R_d,
 \quad J=[Z]\mathrm{Res}_X(G,A+Z).
$$
All $R_d$ are odd by the single monomial at 2, and positive by complex
conjugation. The discriminant has the square class of $W$ since it equals
$nW/L^{n-1}$. For each rational prime $p$ let
$$
 g_p=\deg\gcd_{\mathbb F_p[X]}(G,A),\qquad
 C=\prod_p p^{\lfloor g_p/2\rfloor},\qquad H=\gcd(W,J).
$$
Only primes dividing $W$ contribute, and $C\mid H$. Indeed, multiplication
by $A$ on $\mathbb Z[X]/G$ is an integral matrix of determinant $W$,
of corank $g_p$ modulo $p$ by taking the quotient by $A$. At least $g_p$
Smith factors are divisible by $p$. For $g_p\ge1$ all minors of size $n-2$
are divisible by $p^{g_p-1}$, in particular their principal sum $J$ is.
Thus the stated divisibility follows even when $g_p=1$.

**Theorem 1.** Put $\mathcal R=\{r>1:r\mid\mathrm{rad}(m)\}$. If $W$ is a square, then
$$
 \boxed{\quad C\ge\prod_{r\in\mathcal R}(2r-1)>\prod_{r\in\mathcal R}r
       =\mathrm{rad}(m)^{2^{\omega(m)-1}}.\quad}                         \tag{1}
$$
Both lower bounds can be multiplied by the cost of any simultaneous
pair removals in §3. Without the square assumption one can omit at most
one block per prime of odd valuation in $W$ and keep the strict bound
for the smaller product when nonempty, and the non-strict bound for the larger one (§4). In particular $C=1$
forces at least $2^{\omega(m)}-1$ distinct odd valuations. When the leading
ternary digit of $n$ is 2, (5a) below strengthens the bound at every
prime divisor $q\equiv2\bmod3$, also for mixed $m$.

**Theorem 2.** If $m=q^a$ for an odd prime $q$, $S=R_n$ is **not** a square
and $W$ is a square, then $C>n^2$. For **all** $m=q^a\ge29$, one has
$$
 \boxed{\quad C\ge(4n+1)(12n+1).\quad}                              \tag{2}
$$
When $q\ne3$, $q\equiv2\bmod 3$ and the leading ternary digit of $n$ is 2,
the nonsquare premise on $S$ holds automatically (§6).

An additional restriction when $\gcd(W,m)=1$ is Theorem 3 in §3.
If $W$ is square and any component of the erasure graph has nonsquare
norm product, at least two rational primes must survive the erasure.

No zero hypothesis, exceptional set estimate or lower cutoff on $m$
is needed for (1). Compare the residue-class tests in
[#1029](https://github.com/porarrirr/yamamura-conjecture/pull/1029)
and the analytic estimate for remaining odd depths in
[#1031](https://github.com/porarrirr/yamamura-conjecture/blob/32c21a312c9b8b67f3ef1381b5735f69a580cc79/research/strategies/odd-contact-forests.md).
Two concurrent approaches [#1032](https://github.com/porarrirr/yamamura-conjecture/blob/a1968092a5406cef8c6fa932e860104e22b0e674/research/strategies/radical-collision.md)
and [#1033](https://github.com/porarrirr/yamamura-conjecture/blob/dd66458c3739cac67addbd4e6a0301135f8d23c8/research/strategies/radical-subgroup-bounds.md)
also obtain (3) and use character correlations. Their quantities differ.
For example the first version of #1032 uses exponent $g_p-1$ for $g_p>0$, which can exceed
$\lfloor g_p/2\rfloor$. Its original top-layer bound uses a negative sign
and restricts to primes dividing $S$. Here (2) allows either sign
and includes **all** primes. The [later revision of #1032](https://github.com/porarrirr/yamamura-conjecture/blob/ed4b1175bcf94f46a4baf1f84d6b73f405712bff/research/strategies/radical-collision.md)
also obtains the two-layer threshold for both signs, already for primes
$q\ge7$. Here §7 extends the threshold to prime powers, and §3 treats
a single surviving prime across all radical blocks after erasures.
The argument below uses all nonzero differences of exponents, including
nonunits, to bound the size of a product of residue fields. This also
works when $q-1$ has large 2-part. The statistic $C$ includes repeated
geometric roots at ramified primes and can overcount odd depths.

## 2. One equation for every nonzero exponent

For $r\in\mathcal R$ put $\mathcal D_r=\{d\mid n:\mathrm{rad}(d)=r\}$.
Fix a primitive root $\zeta_d$ of order $d$ in $K_d=\mathbb Q(\zeta_d)$
and put $A_d=A(\zeta_d)$. Call a pair $(d,P)$ an odd contact if
$P$ is a finite prime of $K_d$ with $v_P(A_d)$ odd. Write $p$ for
the rational prime below it, $f_P$ for the residue degree and $\chi_P$
for the quadratic character of its residue field, extended by zero.

First suppose every $R_d$ in the block is coprime to $m$. Independently
choose any $t_d$ prime to $r$ and put $z_d=\zeta_d^{(d/r)t_d}$.
For **every** $1\le b<r$ we have
$$
 \prod_{d\in\mathcal D_r}\ \prod_{P:\ v_P(A_d)\ {\rm odd}}
         \chi_P(1-\bar z_d^b)=-1.                                     \tag{3}
$$
All the reductions $\bar z_d$ in this product have exact order $r$.

Here are the local calculations. Use the product formula for the
quadratic Hilbert symbol of $A_d,1-z_d^b$ and its usual odd-place formula
(see also [#689, §§1–2](https://github.com/porarrirr/yamamura-conjecture/blob/9d9db3af3603a3fa27f7a629ce87507d82922b43/research/strategies/cyclotomic-uniformizer-reciprocity.md)).
Complex places contribute 1. At odd places where the second argument
is a unit, the symbol is $\chi_P(1-\bar z_d^b)^{v_P(A_d)}$.

At an unramified dyadic place, write $\sigma$ for Frobenius and
$\lambda(u)=\overline{(u^2/\sigma(u)-1)/2}$ on units.
The symbol is $(-1)^{\mathrm{Tr}(\lambda(u)\lambda(v))}$ with absolute
residue trace. To recall the calculation, remove Teichmüller factors,
which are squares, and write $u=1+2a$, $v=1+2b'$. The norm test is
$y-ay^2=b'$ modulo 2. Any solution lifts by Hensel, giving
$(1+y)^2-u y^2=v$. If $a$ is a unit, $\sqrt u-1$ is Eisenstein, so
a norm preimage of a unit has integral coordinates $x+y\sqrt u$ with
$x-y=1\bmod 2$, giving the same test modulo 4. For nonunit $a$ the
test always succeeds. The trace condition is
$\mathrm{Tr}(\bar a\bar b')=0$, unchanged by squaring both factors.

With $x=\bar\zeta_d$, $w=\bar z_d^b\ne1$ and $c=(L/M-1)/2\bmod 2$,
$$
 \lambda(A_d)=c+x^M+x^{-M},\qquad
 \lambda(1-z_d^b)=w/(1+w).
$$
The first formula uses only the terms at $M/2,M,3M/2$ modulo 4.
The traces over all places above 2 sum over the primitive $d$-th roots
in characteristic two. Pairing $x,x^{-1}$ makes the second factors
add to 1 even for $b$ a nonunit. The first factors agree. The resulting
exponent is $c\varphi(d)/2+\mu(d)$ modulo 2, since $M$ permutes the
primitive roots. Over the block,
$$
 \sum_{d\in\mathcal D_r}\varphi(d)=\prod_{q\mid r}(q^{2v_q(m)}-1)
$$
is divisible by 8, and only $d=r$ has nonzero Möbius value.

It remains to justify the primes of the **second** argument. Its
order parameter $s=r/\gcd(r,b)$ is squarefree. For composite $s$,
$\Phi_s(1)=1$. For $s=q$ prime, fix $d=h q^i$ with $q\nmid h$.
At every place over $q$, $A_d$ is a unit by the block assumption,
and $1-z_d^b$ has valuation $q^{i-1}$, which is odd. The extension
adjoining the $q^i$-part is totally ramified over the unramified
$h$-part locally. The reduced primitive $h$-th roots run through
one copy of all Frobenius orbits, independently of $i$. Taking their
residue norms shows that the combined symbol above $q$ is
$(R_h/q)$, the Legendre symbol with $R_1=A(1)$. In particular it
is independent of $i$ and of $t_d$. For each fixed $h$ it occurs
$2v_q(m)$ times. This cancels all these factors and proves (3).

## 3. Removing pairs and counting ordered differences

Within a block satisfying §2, choose disjoint pairs of odd contacts
above the same $p$, in distinct conductors. Require that a single
choice of the $t_d$ makes the two projected roots of order $r$
Frobenius conjugate on each pair. This always works if the edges
on conductors form a forest. Start at one vertex of each tree and
choose the next rotation to align primitive roots in an algebraic
closure of the relevant residue field. No vertex is assigned twice.

Indeed $f_0=\mathrm{ord}_r(p)$ divides $f_P=\mathrm{ord}_d(p)$
and $f_P/f_0$ divides $d/r$, an odd integer. Both characters restrict
to the quadratic character over $\mathbb F_{p^{f_0}}$. Thus each pair
can be erased from (3) for all $b$ at once. Write
$\delta_p=\sum(f_P+f_{P'})/2$ over erased pairs at $p$, summed over blocks.
Each summand is integral. Zero erasures are allowed.

Take the product $K$ of the remaining residue fields in this block.
There is at least one factor by (3). Let $\chi$ be the product of their characters
and $u_i=(\bar z_d^i)_{(d,P)}$ for $0\le i<r$. Then
$\chi(u_i)=1$ by odd order and $\chi(u_i-u_j)=-1$ for every $i\ne j$
by (3). Choose $c'=u_0-u_1$ of sign $-1$. The map
$$
                 (i,j)\longmapsto u_i-c'u_j
$$
misses zero by multiplicativity and is injective. In a collision
$u_i-u_k=c'(u_j-u_l)$ the signs of two nonzero differences disagree,
and a zero difference forces the other sign to be zero. Consequently
$$
                   r^2<|K|=\prod_p p^{s_{r,p}},                       \tag{4}
$$
where $s_{r,p}$ is the sum of the remaining residue degrees over $p$.
The same proof works for any common nonzero difference sign when an
element of sign $-1$ is available. We will use this version in a single
field where all differences can be squares.

### Doubling the labels after erasure

One can sharpen (4) to
$$
                        (2r-1)^2\le |K|.                              \tag{4a}
$$
First $\chi(-1)=1$ by reversing a difference, and $\chi(2)=1$.
For the latter, the dyadic computation in §6, applied to an arbitrary
$d\mid n$, gives
$R_d\equiv1+4(c_d(3)+c_d(4))\bmod8$ with $c_d$ the Ramanujan sum.
For $k=3,4$ the sum of $c_d(k)$ over this block is the product over
$q\mid r$ of the sums over **nonidentity** $q^{2v_q(m)}$-th roots
of their $k$-th powers. These sums are all $-1$, including for $q=3$,
since $q^{2v_q(m)}\nmid k$. Thus the block norm is 1 modulo 8.
Removing even depths changes its square class by nothing. Removing a
pair contributes $p^{f_P+f_{P'}}$, a square, so $|K|\equiv1\bmod8$.
The product of the quadratic characters of 2 equals the Jacobi symbol
$(2/|K|)=1$.

Now $1-z^{2b}=(1-z^b)(1+z^b)$ and (3) give
$\chi(u_i+u_j)=1$ for $i\ne j$, using that $r$ is odd. The diagonal
uses $\chi(2)=1$. Take the $2r$ points $w=\pm u_i$ and give them labels
$\epsilon(w)=\pm1$ respectively. All differences of distinct points
are units and have sign $-\epsilon(w)\epsilon(w')$. Delete $a=u_0$
and replace every remaining point by $v_w=(w-a)^{-1}$. Since
$$
    (v_w-v_{w'})(w-a)(w'-a)=w'-w,
$$
all the new differences have sign $-1$. Use the same injection on
these $2r-1$ points with a multiplier of negative sign. The image may
now contain zero, giving the non-strict (4a). This proof works in
the product ring, even if **none** of the separate fields has constant
difference signs. It avoids any character-sum estimate.

For a single field with constant **positive** difference signs, odd
order labels and $\chi(2)=1$, all differences in $\{0\}\cup\{\pm u_i\}$
have positive sign. The injection with a nonsquare multiplier then
gives $(2r+1)^2\le |K|$. In both arguments the set of signed points
is disjoint because $r$ and the characteristics are odd.

### A single surviving rational prime

Suppose $\gcd(W,m)=1$, so every block satisfies §2. Form a graph
on **all** conductors, with one edge for each pair erased in §3.
Isolated vertices count as components. We obtain a restriction independent
of the numerical size of $C$.

**Theorem 3.** Suppose $W$ is a square. If the odd contacts left after
any fixed admissible erasure are all above one rational prime $p$, then
$$
                 \prod_{d\in E}R_d\quad\text{is a square}
                 \quad\text{for each connected component }E.          \tag{4b}
$$
In particular, taking no erasures, a single nonsquare $R_d$ forces at
least two distinct rational primes below the odd contacts. More generally
a nonsquare component product forces two distinct primes **after**
the chosen erasure. These need not be odd valuations of $W$.
For prime powers $\gcd(W,m)=1$ is automatic. The two-conductor
interchange in [#1032, §6.2](https://github.com/porarrirr/yamamura-conjecture/blob/ed4b1175bcf94f46a4baf1f84d6b73f405712bff/research/strategies/radical-collision.md)
is the special case with two isolated vertices.

To prove it, fix a prime $q\mid m$ and look at blocks with $q\mid r$.
Specialize (3) to exponents $(r/q)b$ with $b\in(\mathbb Z/q)^\times$.
Write $f_q=\mathrm{ord}_q(p)$ and fix $x$ of order $q$ in
$\mathbb F_{p^{f_q}}$. Every remaining projected root of order $q$
can be written as $x^i$ for a unit $i\bmod q$ after choosing an
embedding. If $f_P/f_q$ is even the character on this subfield is
trivial. The parity of that ratio is constant across the block because
$f_P/\mathrm{ord}_r(p)$ is odd. An even ratio would give $+1$ for
the entire block, contrary to (3). Thus every remaining place in the
block uses the same quadratic character on this subfield.

Let $h(b)=\chi_{\mathbb F_{p^{f_q}}}(1-x^b)$ and let $I_r$ denote
the multiset of the labels $i$ of the surviving contacts in the block.
Count places, with one label per place. The equations are
$$
                \prod_{i\in I_r}h(ib)=-1
                \quad\text{for every unit }b\bmod q.
$$
If $f_q$ is even, every such contact has even degree. Otherwise its
degree is odd. In fact the parity of all the $f_q$ is common, by
applying the ratio argument to the block $r=\mathrm{rad}(m)$.
If that parity is even, every surviving contact already has even
degree and each erasure contributed even degree within its component.
This proves (4b) in that case.

Assume then that all degrees are odd. Every erasure removes an even
sum of degrees, so the total number of surviving places is even.
The number of blocks is odd, and at least one has even cardinality.
For two blocks sharing $q$, take the product of $h(ij)$ over their two
label multisets in both orders. This gives
$(-1)^{|I_r|}=(-1)^{|I_{r'}|}$. Every block shares a prime with the
full radical block. Consequently **every** block has even cardinality.

Finally let $I_E$ be the submultiset belonging to one component in this
block. Multiply all its rotations $t_d$ by the same unit modulo $r$.
This preserves all matches, and it can induce any unit modulo $q$.
The other components are fixed. Hence $\prod_{i\in I_E}h(ib)$ has
a constant sign $t$ independent of $b$. Interchanging products with
the full block now gives
$$
               (-1)^{|I_E|}=t^{|I_r|}=1 .
$$
Every component has even remaining degree over $p$, and all removed
pairs were internal to their components with even degree at their own
prime. This proves (4b). The common prime for the remaining places and
the freedom to rotate an entire component are both essential to this
argument.

## 4. Ramification and the global inequality

At $p\nmid m$, the polynomial $G$ has simple roots, partitioned by exact
orders $d>1$. A place $P$ of positive depth contributes exactly $f_P$
to $g_p$, whatever the depth. For **all** blocks, including those excluded
from §2, put the degrees of the odd contacts at such $p$ in $s_{r,p}$,
omitting the erased pairs. Thus
$$
 \sum_r s_{r,p}+2\delta_p\le g_p,\qquad
 \sum_r s_{r,p}\equiv v_p(W)\pmod 2.                                  \tag{5}
$$
This includes $p=2$ with all counts zero.

For each block excluded from §2, choose one $p\mid m$ and one $d$ in the
block with $p\mid R_d$. In characteristic $p$, choose a common root of
$\Phi_d,A$ and its Frobenius orbit. Its order is $h=d/p^{v_p(d)}$,
possibly 1, and its degree is $f$ (take $f=1$ for $h=1$).
Write $p^{2a}\parallel n$. Its multiplicity in $G$ is
$p^{2a}-[h=1]$. If $p^e\le n<p^{e+1}$, then $A\bmod p$ is a polynomial
in $X^{p^e}$ and $e\ge2a$. Hence the contribution of the orbit to $g_p$
is at least $(p^2-1)f$.

Only $\mathrm{rad}(h)$ and $p\,\mathrm{rad}(h)$ can choose the same
orbit. Each such $r$ satisfies $2r\le 2ph<p^{f+1}$ since $h$ is odd and
divides the even number $p^f-1$.
Assign $s_{r,p}=2(f+1)$ for the chosen orbit and zero at other primes
dividing $m$. Give the blocks from §2 zero at every prime dividing $m$.
The allocations fit even in the case $p=3,f=1$, since
$$
 4(f+1)\le 2\left\lfloor (p^2-1)f/2\right\rfloor .
$$
Different orbits are disjoint. This proves (4) and (4a) also for the excluded
blocks and the first inequality in (5) for all primes. At $p\mid m$
the assigned sum is even by construction, regardless of $v_p(W)$.

If $W$ is square, all column sums are even. Multiplying (4) over the
blocks gives
$$
 \left(\prod_r r\right)^2\left(\prod_p p^{\delta_p}\right)^2
 < \prod_p p^{\sum_r s_{r,p}+2\delta_p}
 \le C^2.
$$
Replacing (4) with (4a) gives the same calculation with $r$ replaced
by $2r-1$ and the strict sign replaced by $\le$. This proves (1)
with the extra factor. In the absence of a square
assumption, for each $p\nmid m$ with $v_p(W)$ odd choose one block
with $s_{r,p}$ odd and remove the union of the chosen blocks.
For the remaining set $T$, each column sum plus $2\delta_p$ is at most
$2\lfloor g_p/2\rfloor$. Indeed any originally odd sum lost at least
one, and an originally even sum could only decrease. When $T$ is
nonempty this gives
$C\ge(\prod_{r\in T}(2r-1))\prod_p p^{\delta_p}>(\prod_{r\in T}r)\prod_p p^{\delta_p}$.
In particular even a large odd depth at one simple root accounts
for only one block in this argument.

### Simultaneous refinement at prime powers in mixed degrees

Suppose the leading ternary digit of $n$ is 2. For **every** $q\mid m$
with $q\equiv2\bmod3$ one can replace its single factor $2q-1$ in (1) by
$$
                         \prod_{j=1}^{2v_q(m)}(2q^j-1).               \tag{5a}
$$
Keep the other radical blocks, and restrict any erasures to those other
blocks. This works even if the chosen primes divide each other's layer
norms. For instance when $m=q^a$ the exponent of $q$ in the simpler
lower bound $\prod_{j=1}^{2a} q^j$ is $a(2a+1)$. For $a\ge2$ this
grows faster in $q$ than (2).

To see this, split the block of $q$ into the conductors $d=q^j$.
Reduction modulo 3 as in §6 gives $R_d\equiv q\bmod3$ because $3\nmid d$,
so each conductor has an odd contact. Also $R_d\equiv1\bmod8$ by
$c_d(3)=c_d(4)$ as $q\ge5$. If $R_d$ is prime to $m$, the calculation
of (6) applies with $A(1)$ in place of $L/n$ at $q$. Thus all nonzero
exponents give the same sign and the doubled construction of §3
gives $(2d-1)^2$ for this conductor, for either sign. A product of
fields has an element of sign $-1$ by choosing a nonsquare in one factor
and ones in the others. In the positive case one even gets $(2d+1)^2$.

If $q\nmid A(1)$ but a prime $p\mid m$ divides $R_d$, then $p\ne q$
and the orbit in §4 has order exactly $d$. It can be chosen by only
one such refined conductor and at most one unsplit block, of radical
$pq$. As $2d<p^{f+1}$, the two allocations from §4 still suffice.
In all cases retain the odd-contact counts at unramified primes so
that (5) is unchanged.

Finally, if $q\mid A(1)$, use the root 1 at $q$ for **all** the
refined conductors of this $q$. No other block uses this orbit.
For $a=v_q(m)$ its available multiplicity is at least $q^{2a}-1$,
whereas paying $2(j+1)$ for conductor $q^j$ suffices and requires
$$
            \sum_{j=1}^{2a}2(j+1)=4a^2+6a\le q^{2a}-1 .
$$
The inequality follows by the binomial expansion of $(1+24)^a$.
This proves (5a) with the same paired exponents in $C$.

## 5. A single prime-power conductor

Take $n=q^{2a}$, $q$ an odd prime, and $d=q^j$ with $1\le j\le2a$.
The reduction $A\equiv(L/n)X^n\bmod q$ shows $q\nmid W$.
For **one** conductor the same Hilbert calculation gives
$$
 \prod_{P:\ v_P(A_d)\ {\rm odd}}\chi_P(1-\bar\zeta_d^b)
   =(-1)^{c\varphi(d)/2+\mu(d)}\left(\frac{L/n}{q}\right)
                         \quad (1\le b<d).                           \tag{6}
$$
For $q\nmid b$ the place over $q$ has uniformizer $1-\zeta_d^b$.
For $b=q^i u$ with $q\nmid u$, multiply the identities for the $q^i$
unit exponents $u+kq^{j-i}$, $0\le k<q^i$. The polynomial identity
$\prod_k(1-z^{u+kq^{j-i}})=1-z^{q^i u}$ for $z$ primitive of order $d$
and the odd number of factors give the same right side.

For an even residue degree $f$ let $Q=p^{f/2}$. The unique nontrivial
involution modulo $d$ gives $Q\equiv-1\bmod d$, hence $Q\ge2d-1$.
For any nontrivial $d$-th root $x$,
$(1-x)^{Q-1}=-x^{-1}$ and $x^{(Q+1)/2}=1$ by odd order. Its sign
$\chi_P(1-x)=(-1)^{(Q+1)/2}$ is independent of the exponent.

**Single-place bound.** If exactly one odd contact in this conductor
has odd residue degree $f$, then
$$
                             p^f>d^2.                                \tag{7}
$$
Indeed after dropping the constant even-degree signs, (6) gives a
constant sign on all differences of the $d$ powers at this one place.
Choose any nonsquare as multiplier in §3. The sign itself may be positive.
There is no restriction on the number of even-degree contacts.
If there are two or more odd-degree contacts, each has $p^f\ge2d+1$.
It follows also that, for square $W$, $C$ exceeds the product of the
conductors that have at least one odd contact, provided that set is
nonempty. For each such conductor the product of its contact field sizes
exceeds $d^2$, and (5) allows the square root of the combined product.

## 6. From one conductor to the top layer

Write $S=R_n$. First $S\equiv1\bmod 8$. Here $n=9$ lies outside the
interval in §1, so $M\ge16$. For a primitive $n$-th root $x$ put
$y=x^{M/4}$. In the dyadic integers the only terms contributing are
at $kM/4$, $1\le k\le6$, and
$$
  M F_n(x)/y^4\equiv1+2(y^{-2}-y^2)+4(y^{-3}+y^{-1}+y)\pmod8.
$$
Pairing $x,x^{-1}$ cancels the normalization, including the odd square
$(L/M)^2$ modulo 8. The product of the two displayed expressions is
$1+4(y^3+y^{-3}+y^4+y^{-4})$. Summing over pairs gives Ramanujan
sums $c_n(3)+c_n(4)=0$, since $q^{2a-1}$ divides neither 3 nor 4.
This proves the congruence.

Also $3\nmid W$. For $q=3$ use §5. Otherwise with $t$ the largest power
of 3 up to $n$, the reduction of $A$ is a unit times $X^t$ or
$X^t(1-X^t)$, so it has no nontrivial $n$-th root. In the second case,
taking the product over primitive $n$-th roots gives $S\equiv\Phi_n(1)=q$
modulo 3. This proves the automatic nonsquare test in §1.

Suppose now $W$ is square and $S$ nonsquare. Let $B$ be the nonempty
set of primes with $v_p(S)$ odd. For each $p\in B$ we have an odd contact
of odd residue degree $f=\mathrm{ord}_n(p)$ at the top, and at least
one odd contact of odd degree below it by (5). Let
$$
 f_0=\mathrm{ord}_q(p),\quad X=p^{f_0},\quad u=f/f_0,\quad D=n/u.
$$
Here $u$ is a power of $q$, possibly 1, and $D\mid X-1$ by lifting the
exponent in $X^u-1$. In particular $D\ge q$ and $X\ge2D+1$.
The pair contributes at least $X^{(u+1)/2}$ to $C$, since the lower
degree is at least $f_0$. This is at least $2n+1$, using
$X^{(u-1)/2}\ge u$ for odd $u$ and $X\ge7$ (induct in steps of two).

Two different primes in $B$ suffice for $C>n^2$. For $|B|=1$, if
there is any further odd-degree odd contact in the top layer after
using the first one, the remaining such contacts can be paired within
each prime there. One extra pair contributes at least $2n+1$.
All these estimates count disjoint sets of places with even total
degree over each prime, so their contributions multiply even at the
same prime.

In the last case there is exactly one odd-degree odd contact in the
top layer. If $u=1$, (7) gives $X>n^2$. If $u\ge3$, $S\equiv1\bmod8$
and $|B|=1$ imply $p\equiv1\bmod8$, so $X\ge8D+1$. Thus
$$
 X^{(u+1)/2}>(8D)^2\,25^{(u-3)/2}>D^2 u^2=n^2 .
$$
The last inequality starts at $u=3$ and persists on increasing $u$ by two.
This proves the first part of Theorem 2.

## 7. Two conductors when $m=q\ge29$

We recall why every $p\mid S$ has $\mathrm{ord}_{q^2}(p)=\mathrm{ord}_q(p)$,
as in [#997](https://github.com/porarrirr/yamamura-conjecture/blob/6bc62656d397c254878e16d63658d91a55e9d71a/research/strategies/full-square-fibre.md).
Otherwise a Frobenius orbit of a common zero $x$ contains all $q$-th
roots of $y=x^q$. Reducing $A$ modulo $X^q-y$ gives zero in every row.
If $p\le n$, its largest power $t\le n$ is greater than $q$ since
$n<pt\le t^2$. The row of $t$ is nonconstant and has just one unit
coefficient before summing, as $q\nmid t$ and there are fewer than
$q$ positive multiples of $t$. For $p>n$ the rows give
$\sum_{j=0}^{q-1}y^j/(T+qj)=0$ at $T=1,\ldots,q-1$. Clearing denominators
gives a polynomial of degree at most $q-2$ since $\sum y^j=0$, nonzero
at 0. Both cases are impossible.

Consequently above each prime the odd-degree odd contacts have the
same degree in both layers if both are represented. For square $W$
they pair off at that prime. A pair involving the top contributes
$X=p^f=1+2kn$ to $C$, $k\ge1$, $k\not\equiv1\bmod3$ because
$3\nmid W$ and $n\equiv1\bmod3$. Here $X\equiv p\bmod8$ as $f$ is odd.
A lower-only pair contributes at least $2q+1$. An even-degree odd
contact in either layer contributes at least $2q-1$ separately.

* For $|B|\ge3$ the cost is at least $(4n+1)^3$.
* For $|B|=2$, $S\equiv1\bmod8$ gives $p_1p_2\equiv1\bmod8$, hence
  $k_1\equiv k_2\bmod4$. The distinct primes give distinct $X$ by unique
  factorization. Thus the smaller $k$ is at least 2 and the larger at
  least 6, proving (2).
* For $|B|=1$, $X\equiv1\bmod8$ makes $4\mid k$, with $k=4$ excluded
  modulo 3. If there is another pair in the top layer, the cost is
  at least $(16n+1)(4n+1)$. Otherwise (7) gives $X>n^2$. There must be
  a further odd contact somewhere. Indeed if the common pair were
  the only two contacts, its single edge could be erased in §3, in
  contradiction with (3). The extra cost is at least $2q-1$ by the
  parity and degree calculations above. Finally
  $n^2(2q-1)>(4n+1)(12n+1)$ for $q\ge29$.

This proves (2) for prime roots. In particular the argument allows an arbitrary number
of other odd contacts when the top has a single odd-degree one. The
quantity bounded in (2) includes within-layer collisions. It need not
equal the common divisor of the two layer norms.

### Extension of (2) to all prime-power roots $m=q^a\ge29$

In fact the same threshold holds for every odd prime power in this
range. Keep $S$ nonsquare and $W$ square. Write $T=(4n+1)(12n+1)$,
so $T<49n^2$ as $n\ge841$. We give the details because the residue
degrees in different layers can now differ.

For each $p\in B$ reserve one pair as in §6, of cost at least
$X^{(u+1)/2}$. If $u>1$, then
$$
            X^{(u+1)/2}\ge(2D)^2\,7^{(u-3)/2}
                         \ge 4n^2/9 .
$$
The second inequality follows by induction in steps of two from $u=3$.
For $|B|\ge3$ the bound $(2n+1)^3$ suffices. For $|B|=2$ any $u>1$
suffices by multiplication by $2n+1$. Each selection uses disjoint
places with even total degree in each column.

Here is a useful extra contribution for $q=3$. We have $9<n$ and
$R_9\equiv5\bmod8$ by $c_9(3)=-3$, $c_9(4)=0$. If $|B|=1$,
its prime is 1 modulo 8. If $|B|=2$, both primes have the same odd
residue modulo 8. Except when this residue is 5, no product of a subset
of $B$ is 5 modulo 8. Thus in these cases some $\ell\notin B$
has $v_\ell(R_9)$ odd. Pair one odd-degree odd contact there with one
at another **lower** conductor above $\ell$, possible since the total
and top valuations are even. This pair contributes at least 19 by the
argument of §6 with 9 in place of $n$ (the companion degree is at least
$\mathrm{ord}_3(\ell)$). The contribution is independent of both
the reserved pairs and extra pairs confined to the top.

For $|B|=2$ with both $u=1$ write $X_i=1+2k_i n$. The $k_i$ are
distinct and congruent modulo 4. For $q\ne3$ the proof for two primes
in §7 applies unchanged. For $q=3$ the same minimum $k_1\ge2,k_2\ge6$
in increasing order holds if both primes are 5 modulo 8. Otherwise
even $(2n+1)^2$ times the extra 19 suffices.

Now $B=\{p\}$. For $u>1$ use $X\ge8D+1$. If $q\ge5$, then $u\ge5$,
$D\ge5$ and $64\cdot41^{(u-3)/2}>49u^2$, first at $u=5$ and then
by induction. If $q=3$, the bound $64n^2/9$ follows as above with
$8D$ in place of $2D$, and the extra 19 applies.

Suppose $u=1$. We have $X\equiv1\bmod 8n$. An additional odd-degree
odd contact in the top requires an additional pair there, contributing
at least $2n+1$. For $q=3$ use $X\ge8n+1$ and the extra 19.
For $q\ne3$ we have $X\ge16n+1$ since $8n+1$ is divisible by 3, and
the additional pair costs at least $4n+1$, also by reduction modulo 3.

In the remaining case the top has exactly one odd-degree odd contact.
Its field has size $X\equiv1\bmod8$. The constant sign in (7) permits
the doubled construction of §3 for **either** sign, giving
$X\ge(2n-1)^2$. A further factor of at least 13 suffices for $T$.
For $q=3$ use the extra 19. For $q\ge5$, the reserved pair cannot be
the only contacts by (3) and §3. Any additional even-degree contact
costs at least $2q-1$ and any additional pair of odd-degree contacts
costs at least $2q+1$. This proves the claim for $q\ge7$.

For $q=5$, the only possible additional cost below 13 is 11. Indeed
a half-degree power of an even-degree place is $-1\bmod 5$, and 9
is excluded by $3\nmid W$. A pair of odd-degree places costing 11
must be two degree-one places above 11 in conductor 5 because
$25\nmid 10$. To rule out precisely this case, let $t$ be the largest
power of 11 up to $n$. Modulo 11 the polynomial $A$ is a nonzero
scalar times $H_k(X^t)$ with $H_k=\sum_{i=1}^k X^i/i$ and
$k=\lfloor n/t\rfloor$. On roots of order 5, $X^t=X$.
For $k=1,\ldots,10$ the primitive fifth roots where $H_k$ vanishes are

| $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| roots | ∅ | 9 | 3 | 5 | 4 | ∅ | 3 | ∅ | 3, 9 | ∅ |

The only pair has
$(\frac{1-3}{11})(\frac{1-9}{11})=+1$. Erase the reserved pair
after aligning its projections of order 5. The two remaining contacts
would have to give $-1$ for **every** exponent in (3), so choose the
exponent undoing the rotation at 5. This is impossible. This completes
the extension, including all cases $q=3,5$.

## 8. Checks and first open goal

[OddContactCost.lean](../../Yamamura/Research/OddContactCost.lean)
proves the counting step (§3), the numerical allocation inequality
and the product implication (`4). The doubled calculation uses
`projective_card` with reciprocals of the differences and `weighted_le`
with weights $2r-1$. The double product in (4b) uses `component_even`. The `Block` hypotheses specify the
finite ring and signs, or the bounds at a ramified orbit.
[OddContactGalois.lean](../../Yamamura/Research/OddContactGalois.lean)
applies the small-product implication to the actual absolute conductor
product, using `conductor-odd` and `OddSquare.galois_iff`. The choice of
block data, (3), (5), and the prime-power refinements remain on paper.

Run the [exact checks](../../Yamamura/Research/check_odd_contact_cost.py)
with CPython 3.12.16 and python-flint 0.9.0, and the formal checks
with Lean and Mathlib 4.36.0.

```sh
python3 Yamamura/Research/check_odd_contact_cost.py
lake build Yamamura.Research.OddContactCost Yamamura.Research.OddContactGalois
python3 scripts/verify.py --report .lake/contacts.json
```

| $m$ | bits of $W$ | $C$ | radicals | tests of (3) |
|---|---:|---:|---|---:|
| 5 | 830 | 31 | 5 | 32 |
| 7 | 3425 | 1 | 7 | 72 |
| 21 | 279393 | 1 | 3, 7, 21 | 1040 |

For each block these run over all nonzero exponents and all unit
rotations of one conductor at a time, counting repeated identities.
The norms are pairwise coprime and prime to $m$ in each example.
To check without factoring, compute $B_d=R_d A^{-1}\bmod\Phi_d$
over the rationals. This is the adjugate of multiplication by $A$
applied to 1. The script checks that its leading coordinate is a unit
modulo the tested part $D$ of $R_d$. At each $p\mid D$ this forces
corank one, since corank at least two makes the adjugate zero.
The script verifies a common root modulo $D$ directly. Its reduction
is the unique degree-one place at each such $p$, so the Jacobi symbol
modulo $D$ counts precisely the odd depths. The only removed primary
part is $31^2\parallel R_5$ at $m=5$. There are two distinct common
roots 2 and 4 modulo 31, hence both depths are one and their characters
are included separately. In particular $m=21$ has at least three
distinct odd valuations by §4.

At $m=117$, the whole gcd modulo 3 is $(X-1)^{80}$, testing the
ramified root 1 in §4. Five finite-field controls test the injection, including both
constant signs. Six more check the projected sets and every ordered
pair, including products of two fields at orders 5, 7, 9, 15 and 21
where neither character is constant on the initial differences. The
ten rows for 11 in §7 are exhausted directly. These finite-field
controls make no claim of harmonic contacts. All tested $m$ lie
outside the residual range and do not address its size.

**Open.** For a residual root one still needs to contradict the
necessary lower bound or obtain a witness by another argument. In
particular, for a prime-power root of size at least 29 with $S$ nonsquare, it would suffice to
bound $C$ below the threshold (2), including primes larger than $n$
and multiple roots in the same layer. For a prime root with $S$ square, a lower-layer
odd valuation suffices, but its existence is open. Neither `odd-prime-witness`
nor `odd-composite-witness` is discharged here.
