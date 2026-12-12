# Private above-degree odd valuations and residual signatures at 157² and 167²

[Scope on #1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7657010127). Actual fixed coefficients. Related to the above-degree private witness of #832, to the two signs of #693, and to earlier pointwise bounds in #659/#661 and #663. Not a new proof for arbitrary prescribed prime squares; both degrees were already known to be nonsquare.

## Isolated high primes

For $q=157,167$ the complete check of odd unramified $p\le q^2$ has no geometric stationary contact at all. Explicitly, for $P=p^\nu\le n<pP$ and $b=\lfloor n/P\rfloor$ the normalized reduction is $H_b(X^P)$, $H_b(T)=\sum_{j=1}^b T^j/j$. Exact gcds with $X^n-1$, with the identity root removed, are all 1 (2727 and 3041 odd unramified primes, respectively; $b=1$ is automatic). At $p=q$, $q^2F_n(\zeta)\equiv1$ at all cyclotomic residue places, giving even rational valuation; the two Hasse forms are hyperbolic there by the normalization and inversion proof in #825. In particular no odd prime at or below the degree has odd rational discriminant valuation.

The following direct certificates use the entire gcd of $F_n$ with $X^n-1$, not just a chosen packet. It is exactly $X-x$ in each row. At the Teichmüller lift of $x$, evaluate the original rational $F_n$ modulo $p^2$; its value is $p$ times the listed divided digit. Since no other geometric root contributes, the rational valuation is exactly one.

| $q$ | Prime $p>q^2$ | $x$ | Divided digit | Full leading unit | $p\bmod8$ | $(\epsilon_p(U),\epsilon_p(V))$ for $L_nF_n$ |
|---:|---:|---:|---:|---:|---:|---|
| 157 | 23066441 | 7057576 | 14434447 | 19408084 | 1 | $(-,-)$ |
| 157 | 237266251 | 132975696 | 52576656 | 66836060 | 3 | $(-,+)$ |
| 167 | 278891 | 157808 | 45711 | 38137 | 3 | $(+,-)$ |
| 167 | 4120559 | 1533413 | 879930 | 2206885 | 7 | $(-,+)$ |

The first, second and fourth are independent exact certificates; the third is the earlier prime of #663, rechecked here. The new primes split the lower conductor but are not $1\bmod q^2$, so #305/#811 independently rules out upper contact. For the signs, let $c$ be the regular norm for $F_n$, i.e. the resultant on the derivative factors other than $X-x$. The trace form over the entire nonidentity algebra has unweighted determinant a square (the cyclic-root trace, with the identity line removed); the unweighted regular determinant remains a square after excluding one split factor. In the tame Hilbert symbol formula there is one odd Jordan line, so the first sign of the actual integer weight $L_nF_n$ is $\chi_p(c L_n)$, since the complementary dimension is odd. The twist ratio is $\chi_p(1-x)$ since the complete twist norm is $n$. The code checks both values independently from the divided digit.

## A dyadic trace identity forces another above-degree prime

The positive rational discriminant has square class with odd squarefree representative $D_0\equiv1\bmod8$ in strict Q3. Here is a trace proof of the needed squareclass congruence. Let $P=2^\nu$ be the largest dyadic power below $n$. In the algebra of all nonidentity $n$-th roots, after extracting the norm-one monomial $X^P$, the normalized weight $PF_n$ is
$$
  1+2U+4V\bmod8,\qquad
  U=X^{-P/2}+3X^{P/2},\quad
  V=X^{-3P/4}+X^{-P/4}+X^{P/4}.
$$
The trace of every displayed nonzero exponent, and of $X^{\pm P}$, is $-1$. Hence $\operatorname{Tr}U=-4$, $\operatorname{Tr}V=-3$, and $\operatorname{Tr}U^2=6n-16$. The second elementary coefficient of $U$ is $16-3n$ by the trace-square identity. The norm is therefore
$$
 1+2\operatorname{Tr}U+4(\operatorname{Tr}V+e_2(U))
   \equiv 45-12n\equiv1\bmod8.
$$
Monomial extraction and denominator normalization do not change the rational squareclass for odd square degree. Positivity follows from the conjugate stationary pairs (none of the values is zero). Thus the product of the residue classes of all odd-valuation primes is 1 modulo 8.

At $157^2$ the two displayed primes have product $3\bmod8$, and at $167^2$ they have product $5\bmod8$. In each case the remaining odd-valuation primes must have product respectively 3 and 5 modulo 8. All occur above the degree by the low contact cut. In particular **each degree has at least a third distinct above-degree odd rational valuation**, even though no identity for the additional prime is needed. At $157^2$ a remaining prime is $3\bmod4$; at $167^2$ a remaining prime has $(2/p)=-1$. This uses dyadic squareclass parity, not a conjectured density of private primes.

## Conditional Hasse signature of the remaining isolated witnesses

Under the collision-product condition in #693, the product of the Hasse pairs at noncollision primes must be $(+,+)$: the total odd products are $(-,+)$ and the collision products are assumed the same. A contact-free odd prime gives $(+,+)$, and the same holds for a solitary even-depth contact. The two displayed isolated pairs multiply to $(+,-)$ at $157^2$ and $(-,-)$ at $167^2$. Consequently **if the stated collision signs hold**, the remaining noncollision product at $157^2$ is $(+,-)$ and therefore at least one *additional* isolated above-degree odd witness must have unequal Hasse signs. At $167^2$ the remaining product is $(-,-)$, so at least one extra isolated above-degree odd witness has negative first sign (and at least one negative second sign, possibly the same prime). These conditional signed assertions are stronger than saying there is another odd prime; the unconditional dyadic existence result does not say the extra prime is isolated.

## Primitive pushdown deficit at the same anchors

The all-one absolute pushdown word of #834 has zero primitive component in the odd part of the label group. To project, sum over representatives of the 2-part modulo inversion, and reduce the resulting odd-period polynomial modulo the corresponding odd cyclotomic polynomial. Any constant inversion change drops out of the primitive part. At a place whose order modulo $q$ is even, inversion is a Frobenius power and all order-$q$ unit ratios are square, so its absolute pushdown word is constant. At an odd nonsplit real degree the word is periodic under the odd Frobenius shift. A faithful character of the odd group eliminates those terms as well. Thus a nonzero primitive residual can be supplied only by a place completely split **in the lower conductor**.

For each of the two actual degrees above, the pushdown words of the two displayed private primes have a sum relatively prime to the odd primitive polynomial: $\Phi_{39}$ for 157 and $\Phi_{83}$ for 167. At 167 the root of the older upper prime must first be raised to 167. This forces yet another above-degree **fully split lower** place with nonzero odd pushdown mismatch in each case. This assertion does not identify its prime and does not claim that its full rational valuation is odd. The prime required by the preceding dyadic parity budget and the one required by this angular budget need not be the same. If all other colliders align in the tested primitive projection, this forced contributor is outside the collision set and does have odd rational valuation. This statement uses an actual two-prime residual, not a density claim about all degrees.

The primitive problem at these two anchors is unchanged by allowing a **common global twist** in the comparison of upper and lower profiles, as in #834. At 157 both known odd contributions are lower and do not move. At 167 the upper word rotates relative to the lower word along the cyclic odd subgroup, and the other orientation only adds a constant. The exact Hamming weights of their sums, over all 83 rotations, lie in $[33,55]$; in particular none is zero or 83, so none is constant. Thus for **every** common twist, if all colliders other than the listed private primes are invisible in the primitive mismatch projection, there is another isolated above-degree odd witness fully split in the lower conductor. This is the residual condition at these specific degrees, not proof of such invisibility.

Replay Yamamura/Research/check_above_degree_odd_sign_deficits.py with python-flint. Lean checks the exact residues, divided-digit arithmetic and the modulo-eight deficits. The tame trace, dyadic trace and rational support arguments are written proofs. The all-degree problem remains open: there is still no way to select the first above-degree odd witness uniformly at arbitrary prime squares, so these residual signatures cannot alone solve the general obstruction.
