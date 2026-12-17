# Counting simultaneous images of three primes in the upper layer

Research candidate for [#870](https://github.com/porarrirr/yamamura-conjecture/issues/870)
and [#871](https://github.com/porarrirr/yamamura-conjecture/issues/871).
The previous [third moment bound, §8](https://github.com/porarrirr/yamamura-conjecture/blob/8836ef6a5fbf98b242929a110c00eb75a35dcfae/research/strategies/upper-frequency.md)
gave exponent $4/7$ for fixed $C$. We get **$8/15$** by counting
distinct triples moved by the same multiplier. The main estimate counts
short integer relations by composing two of them modulo a prime.
There is no hypothesis on zeros of L-functions or on the distribution
of the roots $q$.

## 1. Scope

Let $q$ be an odd prime, $Q=q^2$ and $C$ a positive integer. With
$A_n=\operatorname{lcm}(1,\ldots,n)F_n$ and
$R_d(n)=\operatorname{Res}(\Phi_d,A_n)$, let

$$
 \mathcal P(C,q)=
 \{p\ \text{prime}: \exists n,d\ge1,\quad
 p\le n\le C Q,\quad q^2\mid d\mid n,\quad p\mid R_d(n)\}.
$$

Then, uniformly for $C\ge1$, for each $\epsilon>0$,

$$
 |\mathcal P(C,q)| \ll_\epsilon
 q^\epsilon\left(C+C^{3/4}q^{1/2}+C^{3/5}q^{8/15}\right). \tag{1}
$$

For $C=1$ this counts **all** prime divisors through the degree
of $R_{q^2}(q^2)$, including even valuations. For $m=bq$, use $C=b^2$
to cover every conductor containing $q^2$ at degree $m^2$, even in
the union over all such roots up to $bq$. The sum of $\log p$ for
these distinct primes costs at most another factor $\log(CQ)$.
The comparison in powers with the previous
$O_\epsilon(q^\epsilon(C+C^{4/7}q^{4/7}))$ improves both nontrivial
terms for $C\le q^{2/5-\delta}$, for any fixed $\delta>0$.
For faster growth of $C$ one can take the smaller bound.

## 2. Order and interval

Here are the order restrictions from the preceding paper for completeness.
Count $p=q$ separately. For $p\ne q$ choose $p^e\le n<p^{e+1}$ and set
$j=\lfloor n/p^e\rfloor$. As $e\ge1$, reduction of $A_n$ modulo $p$
retains just the denominators divisible by $p^e$, giving a nonzero
scalar multiple of $(\sum_{i=1}^j X^i/i)^{p^e}$. Since $\Phi_d$ is
monic with constant term one, vanishing of the resultant supplies a
nonzero common root $x$ in the algebraic closure. The integral divisibility
$\Phi_d(X)\mid\Phi_Q(X^{d/Q})$ shows that $x^{d/Q}$ has exact order
$Q$, including when $p\mid d$. Dividing the inner polynomial by $X$
therefore gives

$$
 f=\operatorname{ord}_Q(p)\le [\mathbb F_p(x):\mathbb F_p]
 \le j-1<\min(p,CQ/p).
$$

Now $f\mid q(q-1)$. If $f=qh$ with $h\mid q-1$, then $h<\sqrt C$,
$p<Cq/h$, and $p^h=1\bmod q$. For each $h$ this gives at most
$h(C/h+1)\le2C$ candidates. If $f\mid q-1$, the roots of $X^f=1$
in the units modulo $Q$ form a group $H$ of order $f$ by simple
lifting from the field modulo $q$. For $f\le C$ the representatives
up to $CQ/f$ number at most $C+f\le2C$. Otherwise $p<Q$ and all
candidates are distinct modulo $Q$.

In this last case take a dyadic interval $(U,2U]$, $U$ a power of two,
with a set $P$ of candidate primes in it. Write $M=|P|$. We have

$$
 M\le f\le q,\qquad fU\le CQ,\qquad
 M^2\le 2f(4U^2/Q+1). \tag{2}
$$

The final inequality follows by counting unordered products of two
members of $P$ with repetition. They are distinct integers by unique
factorization, lie in $H$ modulo $Q$ and are at most $4U^2$.
For $U<q$ this already gives $M^2\le10q$. For $U\ge q$ it gives

$$
 M^2\le10 C U. \tag{3}
$$

We can assume $M>1600C$ for the remaining argument. There are
$O(\log(2Q))$ intervals for each of at most $\tau(q-1)$ orders in
this case. Throughout, $q^{o(1)}$ comes from logarithms and the
elementary divisor bound on integers of size $q^{O(1)}$, uniformly
in $C$. For example for every $\eta>0$, in $\tau(n)/n^\eta$ a
prime $l\ge2^{1/\eta}$ with exponent $a$ contributes at most one
since $a+1\le2^a$, and each smaller prime contributes a bounded factor.

## 3. Remove the identity before counting triples

Regard $P$ as a subset of $H$. Put
$r_x=|\{p\in P:xp\bmod Q\in P\}|$ for $x\in H$. Then
$\sum_x r_x=M^2$, $r_1=M$. Define

$$
 E=\sum_{x\in H\setminus\{1\}} r_x(r_x-1)(r_x-2).
$$

If $M^2<2(M+2f)$ then $M^2\le6q$ and we are done. Otherwise
$\sum_{x\ne1}(r_x-2)_+\ge M^2-M-2f\ge M^2/2$. Hölder gives

$$
 M^6\le 8 f^2 E. \tag{4}
$$

For an ordered triple $v=(p_1,p_2,p_3)$ of **distinct** members of $P$,
let $S_v$ consist of all its images in $P^3$ under one multiplier
$x\in H$, including $v$ itself. Each coordinate is a unit modulo $Q$
and each residue has at most one representative in $P$. Thus each
image determines its multiplier. All its coordinates are distinct.
Consequently $E=\sum_v (|S_v|-1)$. All vectors of $S_v$ are primitive
and positive. Two distinct ones cannot be parallel, so rank one
contributes zero. Write $E_i$ for the contribution from rank $i$
of the real span.

## 4. Ranks three and two

All these images lie in $\Lambda_v=\mathbb Z v+Q\mathbb Z^3$,
of index $Q^2$ in $\mathbb Z^3$ by reduction modulo $Q$.
At rank three choose three images of largest absolute determinant
$\Delta>0$. Each image has coordinates in $[-1,1]^3$ in that basis
by Cramer's rule and maximality. The generated sublattice has index
$\Delta/Q^2$ in $\Lambda_v$. In each coset the coordinates differ by
integers, so there are at most $3^3$ images per coset. Since
$\Delta\le 6(2U)^3$,

$$
 E_3\le 1296 M^3 U^3/Q^2. \tag{5}
$$

At rank two let $n_v=(a,b,c)$ be a primitive integer normal and
$h_v=\max(|a|,|b|,|c|)$. All three coefficients are nonzero.
Otherwise a pair of coordinates has fixed ratio for every image.
These are distinct primes, hence already coprime, so the pair itself
is fixed. Even one fixed coordinate forces the identity multiplier.

The cross product of any two distinct images is a nonzero multiple of
$Q n_v$. Indeed all its entries are divisible by $Q$ by proportionality
modulo $Q$, and after division it is still an integer vector parallel to
the primitive $n_v$. Use the two coordinates complementary to a largest
entry of $n_v$ as numerator and denominator. Their ratios lie in $(0,2)$
and the gap between distinct ones is at least $Qh_v/(2U)^2$. Thus

$$
 |S_v|-1\le\frac{8U^2}{Qh_v},\qquad
 E_2\le\frac{8U^2}{Q}\sum_{\text{rank two }v}\frac1{h_v}. \tag{6}
$$

Subtracting the identity in §3 lets us use this gap without a term of
size $M^3$ in the upper bound for $E$.

## 5. Count short normals by walks of length two

We claim that

$$
 \sum_{\text{rank two }v}1/h_v\ll q^{o(1)} C^{1/4} M^{9/4}. \tag{7}
$$

Set $Z=M^{3/4} C^{-1/4}$. Heights at least $Z$ contribute at most
$M^3/Z$, as desired. Group the rest in dyadic intervals $B/2<h_v\le B$,
where $1\le B\le 2Z$. Fix the third prime $\ell=p_3$ and put
$A=P\setminus\{\ell\}$. Its members represent distinct nonzero residues
modulo $\ell$ since the interval has length $U<\ell$. By (3),

$$
 \ell> U\ge M^2/(10 C),\qquad
 B^2/\ell < 40\sqrt{C/M}<1. \tag{8}
$$

On $A$ join distinct $t,w$ when $u t\equiv v w\bmod \ell$ for some
signed integers $1\le |u|,|v|\le B$. This symmetric relation includes
$(p_1,p_2)$ from every triple under consideration, by reducing the
normal equation modulo $\ell$. Count edges with both orientations
and denote this count by $J$. A bound for $J$ suffices even if a
pair admits many integer relations, since the three primes determine
the whole triple and its plane.

### Endpoint count

For a fixed $t\in A$, first count signed pairs $r,s$ with
$1\le |r|,|s|\le B^2$ and $rt\equiv sz\bmod\ell$ for some $z\in A$.
Each pair has a unique such $z$ if any. Divide by the common gcd
and normalize the sign so the reduced denominator is positive.
At reduced height $d$ (larger absolute entry) there are at most
$2 B^2/d$ signed multiples per direction. Reduction preserves the
congruence by (8).

In a dyadic block $L/2<d\le L$, $L\le2 B^2$, there are $O(L^2)$
directions in all. For fixed $z$ there are $O(1+L^2/\ell)$.
Indeed the determinant of two distinct reduced directions for
$t,z$ is a nonzero multiple of $\ell$. Separate the sign of the
numerator and whether to invert the absolute ratio so it is in
$[0,1]$. Within each of the four classes the absolute determinant
is unchanged, and the new denominators are at most $L$. Thus
successive ratios differ by at least $\ell/L^2$.

It follows that the number of pairs for the fixed start is

$$
 \begin{aligned}
 &\ll B^2\sum_L\min\{L,\ M/L+ML/\ell\}\\
 &\ll B^2\left(\sqrt M+M B^2/\ell\right)
 \ll B^2\sqrt{CM}. \tag{9}
 \end{aligned}
$$

For the second line sum $L$ up to $\sqrt M$ and $M/L$ above it,
and use the geometric sum of all $L$ in the last term. The last
inequality uses (8). The two counts in the minimum are both needed
when a reduced direction has many signed multiples.

### Recovering a walk

Choose one witnessing pair $(u,v)$ for each oriented edge. A walk
$t\to w\to z$ produces $(r,s)=(u_1 u_2,v_1 v_2)$ as above.
For a fixed start and pair there are at most
$4\tau(|r|)\tau(|s|)=q^{o(1)}$ choices of the two ordered pairs
of factors. The first edge then determines $w$ because $v_1$ is
invertible and the residues of $A$ are distinct. The same argument
determines $z$. This includes walks returning to the start.

By (9) the number of walks per start is at most
$q^{o(1)}B^2\sqrt{CM}$. By symmetry the total is the sum of squared
degrees, at least $J^2/M$ by Cauchy–Schwarz. Therefore

$$
 J\ll q^{o(1)} B C^{1/4} M^{5/4}. \tag{10}
$$

Multiply by $M$ choices for $\ell$ and by $2/B$ for the reciprocal
height. Summing over $O(\log(2q))$ blocks proves (7).

## 6. Exponents, application and remaining problem

If $E\le2 E_3$, (2), (4) and (5) imply
$M^4\ll M f^2 U^3/Q^2\le C^3 Q$. If $E\le2 E_2$, then (6) and (7)
give

$$
 M^{15/4} \ll q^{o(1)} C^{1/4}(fU)^2/Q
 \le q^{o(1)} C^{9/4} Q.
$$

One alternative must hold. Taking roots, adding the small cases
and summing as in §2 proves (1).

For the odd-square task write $T$ for the product of the $R_d(m^2)$
over $q^2\mid d\mid m^2$, $D$ for the remaining product with $d>1$.
If $DT$ is a square, every prime occurring to odd valuation in $D$
also occurs to odd valuation in $T$. For fixed $b$, **all** such
primes through $m^2=(bq)^2$ must fit in the set of size
$q^{8/15+o(1)}$ above. For $b=1$ this applies to the two individual
layers. For example, a lower bound $q^{8/15+\delta}$, with fixed
$\delta>0$, on the number of distinct odd-valuation primes of $D$
through the degree would suffice for all sufficiently large $q$.
We have no such lower bound. The argument also leaves primes above
the degree unrestricted and permits both products to be squares.
The first open arithmetic goal remains to separate the two parity
supports at each residual root.

## 7. Verification boundary

[The Lean file](../../Yamamura/Research/UpperProjectiveTriples.lean)
checks the following finite inequalities.

* `sum_hits`, `triple_lower` prove (4) for arbitrary finite groups.
* `direction_count`, `plane_excess` count directions by an integer
  bin index from the indicated determinant separation. In (6)
  the gap is $Qh_v$. In §5 use gap $\ell$ in each of the four classes.
* `path_bound`, `compressed_paths` recover the two edges from their
  labels and start, count by the code image and the maximal fibre,
  and pass to the edge count. Here use vertices in the units modulo
  $\ell$, labels $(u,v)$ of value $u/v$, and code $(u_1u_2,v_1v_2)$.
  The arithmetic bounds on code counts and fibre sizes are inputs.
* `exponent`, `subgroup_bound` combine the small case and (4)
  with a disjunction of geometric bounds. To apply the latter theorem,
  use $CQ$ for its modulus parameter, a constant times $C^2$ for
  its first bound coefficient and $C^5 q^{o(1)}$ for its second,
  rounded up. Indeed $(CQ)^2 E\ll C^2 M^3 U^3$ in the first case
  and $(CQ E)^4\ll q^{o(1)} C^5 U^8 M^9$ in the second.

The resultant and subgroup reductions, the passage to lattice ranks,
the arithmetic estimates for the walks, the height sum and the
asymptotic conclusion are paper arguments. No node here discharges
`odd-prime-witness` or `odd-composite-witness`.

Reproduce with Lean 4.36.0, the pinned Mathlib and CPython 3.12.16.

~~~sh
lake build Yamamura.Research.UpperProjectiveTriples
python3 Yamamura/Research/check_upper_projective_triples.py
python3 -m unittest discover -s tests
python3 scripts/generate_status.py
python3 scripts/verify.py --report .lake/triples-audit.json
~~~

[Integer controls](../../Yamamura/Research/check_upper_projective_triples.py)
test the following auxiliary statements.

* For all odd primes $q\le251$, all $f\mid q-1$ and all dyadic
  $1\le U\le Q/f$, take all primes $f<p\le Q/f$ in the interval
  with $p^f=1\bmod Q$. The 4,581 sets pass (2), the applicable (3)
  and the hit count. **None** contain three primes. This test alone
  would give no check of either geometric case.
* For a nonempty check take the full unit group, all primes in
  $(U,2U]$ and $(q,U)=(7,32),(11,96),(13,144),(17,256)$.
  These controls deliberately drop the order and interval-product
  restrictions. They check the hit identities, (4) when applicable,
  and the individual determinant and image bounds in §4. Of 97,620
  ordered triples there are 40,692 of rank one, 36,666 of rank two
  and 20,262 of rank three, with 87,192 extra images in total.
* Take all interval primes for $U=32,64,128,256$, each possible
  third prime $\ell$, and every power of two $1\le B\le16$ with
  $B^2<\ell$. For 380 graphs, 94,020 oriented edges and 2,416,914
  walks, check endpoint recovery, factor multiplicities, determinant
  gaps in the four classes and the degree inequalities. These finite
  checks do not establish any asymptotic estimate.
