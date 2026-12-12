# The global Hasse ratio forces a nonzero prime-order pushdown defect

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7656946964). Extends the local relative identity of [#825](https://github.com/porarrirr/yamamura-conjecture/pull/825), using the two actual Hasse products of #693 and unit reciprocity of #804/#821. Target and graph unchanged. Main point: **perfect Frobenius-oriented matching cannot account for the simultaneously square collision places and both signs**, for any prescribed strict-Q3 prime square. No proof that all candidate degrees meet the matching hypothesis is claimed.

## Odd-depth pushdown and its global absolute word

Let $q$ be odd prime and $n=q^{2e}$ be strict Q3, with the actual constant-one $F_n$ and $A=L_nF_n$. At an odd $p\ne q$, for each conductor $q^j$ consider the distinct residue-field Frobenius orbits of stationary roots of that order at odd depth. Write a representative as $z$, its residue field as $k_z$, and $\lambda_z=z^{q^{j-1}}$ (order $q$). Let a quadratic-character bit be $0$ for a square and $1$ for a nonsquare. All words below are in $\mathbb F_2$.

Define the **absolute pushdown word**
$$
  M_p(a)=\sum_{\text{odd }z}\operatorname{bit}_{k_z}(1-\lambda_z^a),
      \qquad a\in(\mathbb Z/q)^\times .
$$
Restriction of the character to the order-$q$ residue field does not change it: the extension degree is a power of the odd prime $q$. Consequently this word depends only on the parity of multiplicities in the pushed **Frobenius-oriented** orbit profile. It does not require a choice of representative within an orbit.

Let $U_{j,p}(b)$ denote the unit word
$$
   \sum_{\text{odd }z\text{ of order }q^j}
       \operatorname{bit}_{k_z}\!\left(\frac{1-z^b}{1-z}\right).
$$
The fibre of $a\bmod q$ consists of $a+kq$, $0\le k<q^{j-1}$. Multiplying its unit evaluations gives
$$
 \prod_{k=0}^{q^{j-1}-1}\frac{1-z^{a+kq}}{1-z}
     =\frac{1-\lambda_z^a}{(1-z)^{q^{j-1}}}.
$$
Thus, putting $\rho_p=\sum_{\text{odd }z}\operatorname{bit}_{k_z}(1-z)$, the sum, over conductors and relative lifts, of $U_{j,p}$ is exactly $M_p(a)+\rho_p$. This includes the case $j=1$ with a one-element fibre.

The sign $(-1)^{\rho_p}$ is the old Hasse ratio $\epsilon_p(V)/\epsilon_p(U)$ **also when the full local determinant is nonsquare**. Indeed each unramified component of degree $f_i$ at depth $d_i$ has a diagonal unimodular unit part scaled by $p^{d_i}$, before and after twisting by $1-z_i$. Set $r=\sum_i f_i d_i$. The tame Hilbert formula gives exponent $r-d_i$ on the character of its twisting determinant $N(1-z_i)$. The product of these determinants is $n$, a rational square, so the $r$ term cancels and the residual exponent is $d_i\bmod2$.

At $q$, the actual normalized weight $q^{2e}F_n(z)$ reduces to $1$ in every conductor and is a local square. One common scalar relates it to $A$. The total unweighted trace on the nonidentity roots is hyperbolic at this place: the cyclic algebra on all roots has one line of coefficient $n$ and inverse-pair hyperbolic planes; removal of the identity line removes $\langle1\rangle\simeq\langle n\rangle$. The twisted form is also hyperbolic: multiply $1-z$ by the odd-torsion square $z^{-1/2}$ to make the weight anti-invariant under inversion, so the fixed-field subspace is half-dimensional isotropic in each cyclotomic component. Common scalar multiplication preserves hyperbolicity. Thus the degree prime contributes no Hasse-ratio bit. The two products of #693 give $\sum_{p\ne 2,q}\rho_p=1$.

For each conductor and unit exponent $b$, the sum of its ordinary unit word over odd $p\ne q$ is zero. This is the packetwise Hilbert reciprocity of #804/#821: dyadic inversion gives trivial total symbol; the weight is a unit at $q$; all archimedean places there are complex. Summing the fibre identity proves the **unconditional** equation
$$
             \boxed{\ \sum_{p\ne2,q} M_p(a)=1
             \quad\text{for every }a\in(\mathbb Z/q)^\times.\ }
$$

## Consequence for the simultaneous square obstruction

For $n=q^2$, the pushdown word is the absolute character word of the mod-two difference between the lower odd-depth orbit profile and the $q$-power pushdown of the upper one. At a noncollision prime (at most one geometric stationary root), if the determinant is square there, its depth is even and its word is zero. Therefore if all collision places have locally square determinant and their lower and upper profiles match after Frobenius-oriented pushdown, at least one noncollision prime has an odd valuation. Otherwise the boxed equation contradicts matching. The same conclusion holds if the **sum** of the collision absolute mismatch words is zero, even without pointwise matching. This is a conditional avoidance of the full simultaneous square-and-two-sign scenario, not only a local test.

If matching is known only **after inverse folding**, the mismatch profile comes in pairs $\lambda,\lambda^{-1}$ (a self-inverse Frobenius orbit has zero discrepancy by itself). A pair contributes the constant bit $\operatorname{bit}_{k_\lambda}(-1)$, since $\lambda$ has odd order. Thus folded matching must leave an odd number of orientation defects at primes $p\equiv3\bmod4$ with odd residue degree, or a genuine extra rational nonsquare. In particular folded matching with all such orientation bits balanced is impossible under local square at every place. Without a zero-mismatch proof, the boxed equation leaves a real global obstruction, not a contradiction by itself.

### A common twist is enough; two incompatible sites are necessary otherwise

In the fibre identity one can replace $a$ by $a\,b_j$ separately at every conductor, for any fixed $b_j\in(\mathbb Z/q)^\times$ that is **independent of the rational prime**. The ordinary unit words still sum to zero at each fixed exponent, so the absolute global word is still 1 for every independently twisted list of exponents. In particular for $q^2$, we may leave lower labels unchanged and multiply all upper pushdown labels by one fixed unit $b$. Having a *common* alignment twist suffices; the twist need not be the identity.

There is an exact cross-prime formulation. At any collision prime let $B_p$ be the set of units $b$ that match the two pushed parity profiles. Use Frobenius orbits as the label space, and allow inverse identification as well when $p\equiv1\bmod4$ (then this loses no absolute bit). For even residue degree, inversion is already a Frobenius power in the prime-order field. The group of units modulo $q$ is cyclic and acts on either label space. Therefore $B_p$ is either empty or a coset of the stabilizer of the upper parity profile. Finite cosets of subgroups of a cyclic group have the pairwise intersection property: writing them as integer congruences, the generalized Chinese remainder theorem says that compatibility modulo every pairwise gcd is sufficient.

Thus the following stronger disjunction holds at every strict-Q3 $q^2$. Either there is a rational nonsquare witness (and if all collision places are locally square, one with odd depth **outside** the collision set); or some collision prime has no alignment twist at all; or **two collision primes have incompatible alignment cosets**. Under the square-discriminant hypothesis, if every site can align individually then the last outcome is necessary. For fully split sites with a single odd lower and a single odd upper contact, the coset condition reduces to their explicit ratio of order-$q$ labels, modulo the permitted inverse sign. This makes the missing obstruction cross-prime: a single mixed site cannot satisfy it by itself.

### Multi-level matching: a forest cannot absorb the global defect

In $n=q^{2e}$, suppose every collision with odd-depth data has exactly two odd Frobenius orbits at distinct conductors. Join their two level indices by an edge labelled with the rational prime. A twist $b_j$ is allowed separately at each level, but not separately at each prime. On each edge the two resulting order-$q$ labels must agree modulo lower Frobenius, also allowing inversion at $p\equiv1\bmod4$. In a cyclic exponent coordinate for $(\mathbb Z/q)^\times$, an edge from $i$ to $j$ imposes one congruence
$$
             x_j-x_i\equiv c_{\mathrm{edge}}\pmod{m_{\mathrm{edge}}},
              \qquad m_{\mathrm{edge}}\mid(q-1).
$$
Each single edge can always be satisfied. The whole system is solvable exactly when, for every prime power $\ell^k\mid q-1$, every oriented cycle in the subgraph of edges with $\ell^k\mid m_{\mathrm{edge}}$ has signed sum of labels zero modulo $\ell^k$. Necessity is telescoping. For sufficiency, solve first modulo each $\ell$ by path sums. To lift from $\ell^k$ to $\ell^{k+1}$, impose corrections only on the higher-modulus edges; the cycle errors divided by $\ell^k$ sum to zero modulo $\ell$, so path sums give the lift in each connected component. Combine the prime-power solutions by CRT.

If the collision graph is a forest, its orientations can therefore all be aligned by common per-level twists. The absolute pushdown identity forces a noncollision odd valuation. More generally a hypothetical full rational square in this two-orbit sector needs an **inconsistent cycle in a specified modulus**, not merely an unequal sign at one site. At $q^2$ the graph has two vertices and the relevant cycles are parallel edges, recovering the incompatible-coset condition. This formulation does not assume every actual collision has only two odd orbits; those with a different profile remain another possible obstruction.

### One exceptional collider can also be detected by its primitive word

The global word is constant, so its projection to any nontrivial odd character is zero. More precisely, average the local absolute mismatch word over a section of the 2-part modulo inversion, as in #821, and project to a primitive character of the cyclic odd part of the order-$q$ label group. If $f_q(p)$ is even, inversion is a Frobenius power, so the ordinary order-$q$ ratios $U_a$ are squares and the absolute word is constant. If $f_q(p)$ is odd, it is an odd Frobenius period of the absolute word, and faithfulness of the primitive character kills it unless $p\equiv1\bmod q$. Therefore if one exceptional collider has nonzero primitive mismatch and **all other colliders have zero primitive component** for the same fixed global twist, another contributing prime must lie outside the collider set, completely split at the lower conductor. Such a prime has a unique geometric odd contact and gives a genuine rational odd valuation. The component does not need to vanish locally at all the other primes, only at the other known colliders.

For safe $q=2\ell+1$, $\ell$ an odd prime, a simple sufficient certificate at the exception is: $p\equiv1\bmod4$ and $p\equiv1\bmod q$, exactly two leftover real labels, and the absolute mismatch bit at exponent 1 is negative. Since $\chi(-1)=+1$, both labels can be taken in the order-$\ell$ subgroup. The mismatch is the sum of two translates of the same base character word, so its total over the odd subgroup is zero. Its value at exponent 1 is one; it is therefore nonconstant. Since $\ell$ is prime, this means precisely that its primitive component is nonzero. More generally the even-weight argument works for any even number of residual real labels, for the safe-prime case, when the value at 1 is one. This gives a route to handle a single unaligned collider; no assertion is made that there is at most one at arbitrary degrees.

### Composite square roots: the explicit ramified correction

Let now $n=s^2$ be any odd strict-Q3 square. An upper conductor $d\mid s^2$ with $d\nmid s$ pushes down by $t_d=d/\gcd(d,s)$, to order $\gcd(d,s)$; lower conductors $d\mid s$ are left unchanged. This is the **exponent-fibre** pushdown, not necessarily the map $X\mapsto X^s$ on critical roots. Since $\gcd(d,s)$ retains every prime divisor of $d$, the cyclotomic extension degree on each of these pushdowns is odd. For $a$ prime to $s$, all $s$ lifts $a+ks$ are units modulo every $d\mid s^2$, and in each upper conductor
$$
   \prod_{k=0}^{s-1} U_{a+ks}(z)
       =\frac{(1-z^{a t_d})^{\,s/t_d}}{(1-z)^s}.
$$
Indeed $z^s$ has order $t_d$ and the fibre enumerates each such root $s/t_d$ times. Both displayed exponents $s$ and $s/t_d$ are odd. At an unramified prime $p\nmid s$ the Hasse-ratio and absolute-word proof is unchanged with this pushdown.

Write $C_p(a)$ for the total tame **unit** Hilbert bit at a degree prime $p\mid s$, with the exponent average just used on upper conductors and ordinary $U_a$ on the lower ones. Let $\rho_p$ be the actual Hasse-ratio bit there, including ramification. The exact correction to the global identity is
$$
   \sum_{p\nmid 2s} M_p(a)
      =1+\sum_{p\mid s}\bigl(C_p(a)+\rho_p\bigr).
$$
This follows from packetwise reciprocity of units including the degree primes, and the unconditional full odd-place ratio. No hyperbolicity assumption at the ramified places of a mixed degree is used. At a ramified place, reducing $\zeta_d$ to $y$, the unit $U_b$ reduces to $U_b(y)$ if $y\ne1$, and to $b\bmod p$ if $y=1$. In the first case the averaged unit word is independent of the $p$-primary component of $a\bmod s$ (change its representative by choosing the new lift congruent modulo the prime-to-$p$ part of $s^2$). In the second case its quadratic bit is unchanged under the **odd** units of the $p$-primary component. Consequently any odd-order label character nontrivial on the odd component for **each** prime divisor of $s$ kills every ramified correction, giving zero total projected mismatch on the unramified primes. This projection is only available when such a character exists. The scalar correction and the common-twist compatibility for a noncyclic label group are separate issues.

## Aligned local pair, but unequal signs

A local aligned collision *can* have locally square determinant and unequal signs; the assertion of local impossibility is false. If the only odd profiles occupy adjacent conductors $q^j,q^{j+1}$ and are matched under $\beta\mapsto\beta^q$, their upper unit word over the kernel $K=1+q^j\mathbb Z/q^{j+1}$ has sum $\rho_p$. Its identity value is zero. Hence when $\rho_p=1$ this word is nonconstant; it cannot be cancelled globally using only relative-nonsplit places, because relative-nonsplit Frobenius contains this kernel and makes its word constant there. This conclusion holds for any number of aligned matched orbits under the stated two-packet hypothesis, and extends the fibre identity without requiring a first-order angular assumption.

At the actual strict-Q3 $n=37^{57634}$ and $p=5477$ the only stationary contacts are split depth-one roots $\alpha=375$ of order 37 and $\beta=3695$ of order $37^2$, with $\beta^{37}=\alpha$ exactly. The leading digits are $(293,1979)$, normalization exponent 24175, angular digits 3046 and 3677, and regular norm 3947. The product unit is $1260$, a square. The first Hasse sign is $\chi_p(-3046\cdot3677)=-1$, and the ratio bit is 1, giving the pair $(-,+)$. This is an explicit counterexample to ruling out local unequal signs by exact relative alignment alone; the **global** matching constraint above is essential.

The kernel word has 25 ones among its 37 entries, with cyclic primitive rank 36 because 2 has order 36 modulo 37. The full upper odd-part word (order 333, with the section of the 2-part modulo inversion) has cyclic span 332, and is relatively prime to $\Phi_{333}$. The primitive projection of #821 forces another fully split upper odd-depth contributor at conductor 1369; isolation is not shown for that forced contributor. Independently at 11 the no-contact unit 2 is nonsquare, so this actual degree is not a counterexample to Yamamura. The local pair and independent witness persist on an unbounded subsequence of even powers of 37 by simultaneous open logarithmic recurrence in bases 2, 5477 and 11 and the checked finite-field periods, as for #825.

Replay Yamamura/Research/check_aligned_pushdown_hasse_defect.py with python-flint 0.9. The Lean kernel checks the sum identity in characteristic two, the nonconstant kernel implication and actual residue values, not the cyclotomic/Hilbert linkage. The first remaining uniform step is to control the unmatched real profiles and orientation bits at actual fully split collisions, or isolate a forced companion as a rational odd valuation. This PR does not settle arbitrary $q^2$.
