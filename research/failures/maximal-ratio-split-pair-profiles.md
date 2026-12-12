# Fixed Hilbert marks still admit sparse nonreciprocal pairs of maximal ratio order

Research note for [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7640156428). Combines #698's split-pair obstruction with the Euler/rotation cuts in [this branch](../strategies/reflected-euler-capacity.md). This is an obstruction to a method, not a counterexample to the conjecture.

At any prescribed strict-Q3 odd square, the synthetic paired profiles of
#698 can be chosen so that **no pair is reciprocal, and the ratio of its
two roots has the largest possible order**: the common conductor if
they are in the same conductor, or $9u$ if the pair joins $3u$ to $9u$.
All their other properties remain: distinct fully level-split primes
above the degree and outside any finite excluded set, exactly two
degree-one sites of odd depth per prime, rational local determinant
square, and reproduction of the simultaneous fixed Hilbert and trace
Hasse marks. This does not assert two genuine harmonic zeros.

## Connectivity with restricted ratios

For an odd conductor $d>1$ put $G=(\mathbb Z/d)^\times$ and label its
primitive roots by $a\in G$. The edge from $a$ to $at$ has ratio of
order $d$ precisely when $\gcd(t-1,d)=1$. It is reciprocal precisely
when $t=-1$. Thus use the Cayley graph with steps
$$
T=\{ t\in G:t\not\equiv1\bmod q\text{ for all primes }q\mid d,\quad
                  t\ne-1\bmod d\}.
$$
This set is closed under inversion. The graph is connected except
at $d=3,15$, and both exceptions can be joined in their existing
dyadic components.

Indeed take $H=G$ if $3\nmid d$, or the kernel of reduction modulo 3
otherwise. For any $g\in H$, try to write $g=(gu)u^{-1}$ with $gu,u\in T$.
At $q^a\parallel d$, before excluding the exact inverse steps, the unit
$u$ need only avoid residues $1,g^{-1}\pmod q$. For $q\ge5$ there are
at least $q^{a-1}(q-3)$ such units; at 3 there are exactly $3^{a-1}$
because $g=1$ modulo 3. The product of these lower bounds is at least 3
except for $d=3,5,15$. Excluding $u=-1$ and $gu=-1$ removes at most
two global units, so all of $H$ is generated. When $3\mid d$, a
step $t\in T$ itself lies outside $H$, so the graph is connected.
For $d=5$, the step 2 is a generator. At $d=3$ there are no such
edges, and at $d=15$ the two steps 2 and 8 generate a subgroup of
order four, giving two components.

Use the canonical dyadic components of #698. At a pair of conductors
$3u,9u$ ($u$ squarefree and prime to 3), every label on the lower
conductor can be joined to a label of the upper conductor with ratio
of order $9u$. Indeed in $\mu_{9u}$ choose exponents $3a$ and $b$ with
$a$ a unit mod $3u$, $b$ a unit mod $9u$, and $b\not\equiv3a\bmod q$
for all $q\mid u$. This is possible by CRT since $q\ge5$; the exponent
difference is automatically a unit modulo 3. Distinct orders ensure
nonreciprocity. Thus $d=3$ is joined to the connected $d=9$, and
both components of $d=15$ to the connected $d=45$. These pairs exist
whenever the lower conductor divides the odd square degree.
All allowed-edge graphs are now connected within their canonical
dyadic component.

## Consequence for the sign-only strategy

Apply the connected-edge version of #698 to these graphs, taking
its additional global $1-z$ probe when matching both Hasse signs.
It realizes the full dyadic test vector by pairs of these types.
The compensating unit in a third site still lets the two full
Hasse products match without changing which sites have odd depth.
At each chosen prime there are only two sites and their reciprocal
subset is empty. Every full-binomial fibre size greater than 1
would be at least 3, since the degree is odd. Thus the reflected
Euler and reflected rotation tests are entirely compatible with
these synthetic profiles, as are the ordinary rotation degree
bounds for a set of just two roots at $n\ge25$.

This identifies a family of **abstract remaining sparse
configurations**: neither removing short ratios and reciprocal
pairs nor checking more fixed Hilbert signs forces a rational odd
valuation. For the actual polynomial, a proof would still need to
restrict genuine simultaneous maximal-ratio zeros and local
angles, or obtain a nonsquare witness independently. No claims are
made that these profiles survive that actual arithmetic.

    python3 Yamamura/Research/check_maximal_ratio_profiles.py

The infinite connectivity and its number-field application are
paper proofs. The finite checker checks all odd conductors through
501 and the cross-conductor exceptions, including maximal order of
the ratio and absence of reciprocal edges.

## Exact constant deformation with the same primitive conductor

There is also a stricter control keeping the genuine harmonic
derivative (but not the constant). At degree $49$ and the fully
level-split prime $883=18\cdot49+1$, constant $3807$ modulo $883^2$
gives the two contact roots $865,782$, **both of order 49**, with
ratio of order 49 and not inverse. Their true divided digits for
$L F$ are 204 and 762; the regular product is 865 and the full
unit is $163$, a square. The two Hasse signs are $(-1,+1)$.

This can be made the **complete** odd collision support. The
critical-value pencil of the constant-one degree has coprime first
two coefficients (also a control of #696). Every collision at a
prime away from the degree divides its nonzero pencil discriminant.
Use a CRT constant congruent to 1 modulo 8 and every prime of
that discriminant other than 883, and congruent to 3807 modulo
$883^2$. The exact gcd with the universal discriminant has support
$\{883\}$; the degree prime 7 remains first-band monomial. This
is the same CRT idea as #695/#698, but now with two **same primitive
conductor, maximal-ratio, nonreciprocal** roots at a completely
split prime. It is not an actual Yamamura counterexample: the
constant is deliberately changed, and the Band-2 nonsquare unit
3 at $p=19$ survives every integral constant shift. The actual
constant-one degree has none of these collisions.

    python3 Yamamura/Research/check_maximal_ratio_shift.py
