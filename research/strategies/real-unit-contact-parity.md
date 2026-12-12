# Residual rank in the four layers of the two actual gap-two collisions

Refs [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7662036661), #694 (rational character span), #719 (difference/overlap), [#858 (pinned collisions)](https://github.com/porarrirr/yamamura-conjecture/tree/4ba5602924decae6ac23cdbd7b461a5acff8d777) and [#860 (pinned angular families)](https://github.com/porarrirr/yamamura-conjecture/tree/df39b25b10aec0368119fbfde593a8902463f099). No endpoint, route or verifier edits.

**Rational claim.** In each of the 256 infinite #860 sign families, the four layers of orders 9,27,63,189 have linearly independent rational valuation-parity vectors after discarding the two known collision primes 109 and 379. There must be at least four *distinct rational primes* outside that pair with a nonzero parity vector across the four layers. At least one has odd valuation in the product of all four layers. Thus the four known colliding layers cannot extinguish all their odd rational valuations among themselves. Cancellation in the full discriminant at every such prime would require contributions from other conductors.

## The live four-column test

Let $n=s^2$ be in the pinned family, $L=\operatorname{lcm}(1,\dots,n)$, $A=L F_n$, and $W_d=\operatorname{Res}(\Phi_d,A)$. These are positive integers from pairs of complex conjugate roots. None is zero: the 2-adic reduction of $2^kF_n$ is $X^{2^k}$, nonzero at any odd root of unity. At primes 109 and 379 the complete stationary-root lists and separate lifts from #858 give these valuation rows for $d=(9,27,63,189)$:
~~~
109 : (3,1,0,0)
379 : (0,0,3,1).
~~~
All four conductors in the test are actual divisors of $n$. Define $R_d=W_d/P_d$, where $P_d=109$ for 9,27 and $P_d=379$ for 63,189. The residual exponents at both known primes are all even.

Let $p$ be an odd marker with $Q=p^e\le n<pQ$, $e\ge1$, and $b=\lfloor n/Q\rfloor$. In $\mathbf F_p[X]$ the reduction of $QF_n$ is $H_b(X)^Q$, with $H_b=\sum_{i=1}^b X^i/i$. Monicity of the cyclotomic polynomial implies that the resultant specializes, and the factor $(L/Q)^{\varphi(d)}$ is a square $p$-adic unit. Powering by $Q$ acts trivially on the final residue in $\mathbf F_p$. If the marker values below are nonzero,
$$
 \left(\frac{R_d}{p}\right)
 =\left(\frac{P_d\,\operatorname{Res}_{\mathbf F_p}(\Phi_d,H_b)}{p}\right).
$$
This is independent of the degree's phase modulo the root orders of $H_b$. That independence does **not** hold for the full discriminant at a prescribed $p$, because its derivative polynomial changes with $n$. The exact log windows are the same as in #860; every scaled recurrence used there preserves the marker bands.

| p | b | units before multiplying by the known prime, in packet order | row, 1 = negative |
|---:|---:|---|---|
| 13 | 5 | 8, 11, 4, 11 | 0 0 1 0 |
| 29 | 24 | 16, 17, 6, 6 | 0 1 1 1 |
| 37 | 15 | 3, 31, 23, 6 | 1 0 1 1 |
| 71 | 21 | 1, 7, 51, 38 | 0 1 1 0 |

Both a direct modular resultant and the independent FLINT path agree on all 16 residues. For invertibility, use the first row to remove the third-column entries in the other rows; the reduced fourth row gives the second unit vector, then the reduced second row gives the fourth, and the reduced third row gives the first. Equivalently the four rows separate every nonempty layer selection, also checked by Lean. If the finitely many rational prime columns of the $R_d$ failed to span $\mathbf F_2^4$, a nonzero selection orthogonal to them all would have positive square product and all four symbols +1, a contradiction. Thus at least four primes outside 109 and 379 are needed, and each nonempty selection has a prime of odd rational valuation outside that pair. The eight contact-free sites of #860 and its external angular witness 79 are not these new odd-valuation primes. The latter is detected by a nonsquare **unit**, which is a different kind of witness. On the refined subfamilies retaining the two extra bands below, 3 and 7 are also excluded.

This proves rank for the selected four columns, not independence from all other conductors. It does not assert that all four new rational primes have odd valuation in the *full* discriminant, that they were individually identified, or that every prescribed strict-Q3 degree has this pattern.

## An independent real-unit conservation law, uniform in the degree

For odd $d>1$ dividing $n$, let $K=\mathbf Q(z)$ with $z$ primitive of order $d$, and $K^+=\mathbf Q(z+z^{-1})$. Put $B_d=F_n(z)F_n(z^{-1})\in K^+$. For any real algebraic unit $u\in\mathcal O_{K^+}^\times$, **if $3\cdot2^{k-1}<n<2^{k+1}$ and $k\ge2$**, then
$$
 \prod_{\mathfrak p\nmid 2}\chi_{\mathfrak p}(u)^{v_{\mathfrak p}(B_d)}=1.
$$
Here $\chi_{\mathfrak p}$ is the residue quadratic character and $v_{\mathfrak p}$ has value 1 at a local uniformizer. This applies in particular to strict Q3, including places ramified in $K^+$; the exponents are ideal valuations, not rational valuations.

Proof: $B_d$ is totally positive. With $M=2^k$, normalizing $M F_n(z)z^{-M}$ mod 4 keeps only the term of index $M$ and the two indices $M/2,3M/2$, giving
$$
 MF_n(z)z^{-M}\equiv 1+2(z^{-M/2}+z^{M/2})\pmod4.
$$
Its image under inversion has the same residue, so $M^2B_d\equiv1\pmod4$ at every dyadic place of $K^+$. Integrality of $(M^2 B_d-1)/4$ upstairs implies integrality downstairs. Over a dyadic completion write $M^2B_d=1+4t$ with integral $t$; the polynomial $Y^2-Y-t$ is separable mod the residue field. Its roots generate either the split or an unramified quadratic algebra. The dyadic Hilbert symbol $(B_d,u)$ is then +1 since units are norms in an unramified extension and $M^2$ is a square. At real places it is +1 by positivity. At odd places the tame unit formula is $(B_d,u)=\chi(u)^{v(B_d)}$. Apply the global Hilbert product formula over $K^+$ (e.g. [Milne, Class Field Theory, section on the Hilbert symbol](https://www.math.ucsd.edu/~csorense/teaching/math204B_W19/Milne_CFT.pdf)). The construction is not a norm-one CM unit twist: the unit is in the real field.

For the pinned collision rows, the choices $u_a=z^{-(a-1)/2}(1-z^a)/(1-z)$ with $(a,d)=1$ and $a$ odd are real integral units: the geometric sum for an inverse exponent $b$ with $ab\equiv1\bmod d$, evaluated at $z^a$, inverts the uncentered sum, and the centering factor is a root-of-unity unit.
~~~
d  collision p,z  a   u_a(z) in F_p, all nonsquare
9       109,27    5    6
27      109,80    5    72
63      379,196   11   186
189     379,225   5    299
~~~
For each $d$, at its one known odd contact $z$ the inverse root is not a contact; the underlying real prime has residue field $\mathbf F_p$, and its exponent in $B_d$ is the displayed odd depth because the relative extension is split there. Its contribution to the product is -1. The other known collision prime has no contact in that layer. At the conductor primes 3 and 7 the fixed bands are respectively 1 and 6; there the reduction of a primitive root has order equal to the prime-to-$p$ part of $d$. The exact $\gcd(H_b,\Phi_{d_{p'}})=1$ checks show $B_d$, after multiplication by the rational square $Q^2$, is a unit there. For the infinite-family statement retain the base-3 and base-7 band windows via the same simultaneous near-returns (add two coordinates); they contain the full pinned interval strictly. Thus a second, distinct, marked odd real prime is forced in each layer, above a rational prime outside 109,379,3,7. An inert place of the quadratic extension $K/K^+$ cannot furnish this odd exponent, since the relative norm at an unramified inert place has even valuation. This unit argument detects actual odd ideal depths but by itself does not guarantee odd contribution to the rational norm; that stronger conclusion for the four layers is given by the independent rank test.

## Checks and next step

~~~sh
python3 -m pip install python-flint==0.9.0 sympy==1.14.0
python3 Yamamura/Research/check_real_unit_contact_parity.py
lake env lean Yamamura/Research/RealUnitContactParity.lean
python3 -m unittest discover -s tests
python3 scripts/verify.py --report /tmp/real-unit-imports.json
~~~

Exact controls: six strict log-band inclusions, 16 duplicate marker resultants, four integral real-unit/norm and finite-field checks, eight conductor-prime gcds, 168 literal mod-4 packet comparisons. The pinned #858 collision core and #860 CRT cube have independent replays at the indicated commits. Lean checks the geometric-unit inverse, paired mod-4 expansion, finite parity escape, and separation of all 15 nonempty selections. The global Hilbert product and mathematical links to the actual harmonic polynomials are written proofs.

First unresolved: show that a degree-adaptive collection of layers and character rows forces some rational parity outside the span of the complementary layers for every prescribed strict-Q3 odd square, or otherwise force angular nonsquareness. The rank of one selected block is not a proof of that pointwise claim.
