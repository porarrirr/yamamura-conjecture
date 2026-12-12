# Composite CRT sign folds and an exact tame ambiguity

Scope: [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7660537009).
This extends the collision-only fold of
[#852](https://github.com/porarrirr/yamamura-conjecture/pull/852)
and the inversion cut of [#850](https://github.com/porarrirr/yamamura-conjecture/pull/850).
It identifies precisely when a CRT character can recover one parity
in the Hasse ratio, and shows by an exact integral cyclotomic model
why the resulting square-root residue does not suffice in general.

## The signed CRT projection

Let \(n=s^2>1\) be odd and suppose every degree prime \(q_j\mid n\)
is \(3\bmod4\). Put \(H=\operatorname{oddpart}(\phi(n))\).
For a tame odd prime \(p\), let \(b_p\in\mathbb F_2^r\) be the
CRT sign vector of \(p^H\bmod n\), with bit 1 at \(-1\). This is
well-defined prime-power-wise: the 2-Sylow is elementary, so
\(b_p=0\) exactly at primes of odd order modulo \(n\).

Let \(\mathcal C\) be the complete tame odd collision support of
the stationary norm \(W\), or any selected subset of it.
Assume the valuations \(v_p(W)\) are even on \(\mathcal C\).
This follows from the user's simultaneous local-square condition,
but we need not assume the angular units square for the identity.
Set \(t_p=v_p(W)/2\), \(S=\prod_{\mathcal C}p^{t_p}\).
Then \(S^H\bmod n\) has bit vector \(B=\sum_{\mathcal C}t_p b_p\),
which is available from the integer square root of the saturated
norm part without splitting it into Frobenius sectors.

Here is the exact correction when the Frobenius involution is
partial, not the common inversion of #852. In a residue orbit of
even size \(2m\), \(m\) is odd. Write its odd-order root
\(z=ab\), where \(a^{p^m}=a\), \(b^{p^m}=b^{-1}\), and \(b\ne1\).
The two coordinates exist by using the half-powers of \(zz^{p^m}\)
and \(z/z^{p^m}\) in the odd-order group. Put
\(T_a=a+a^{-1}\), \(T_b=b+b^{-1}\). Then
\[
 (1-ab)(1-ab^{-1})=a(T_a-T_b).
\]
The norm character of the fixed coordinate \(a\) is trivial
because its order is odd. Divide the orbit's ratio marker by
the pure-inversion marker \(-\chi_p(-1)=\chi_{p^m}(2-T_b)\).
The remaining multiplier is
\(\chi_{p^m}((T_a-T_b)/(2-T_b))\), with both values nonzero.
This is the mixed involution identity of
[#759](https://github.com/porarrirr/yamamura-conjecture/pull/759)
with the inversion baseline explicitly removed.

At depth odd take the product of those mixed multipliers over
even orbits, denoted \(M_p\); let \(R_{o,p}\) be the product of
the usual \(1-z\) norm characters on odd-size odd-depth orbits.
Let \(v_{o,p}\) sum all depths weighted by their odd orbit sizes.
The even-orbit valuation is even, so \(v_{o,p}\) is even as well.
For \(b_p\ne0\), the even-orbit odd-depth count has parity
\((v_p-v_{o,p})/2\), since the half-sizes of even orbits are odd.
For \(b_p=0\) there are no even orbits. Thus define
\[
 C_p=
 \begin{cases}
 R_{o,p}\chi_p(-1)^{t_p},& b_p=0,\\
 M_p R_{o,p}(-\chi_p(-1))^{v_{o,p}/2},& b_p\ne0.
 \end{cases}
\]
Writing \(\rho_p\) for the ratio of the two tame Hasse signs
as in [#846](https://github.com/porarrirr/yamamura-conjecture/pull/846),
one gets
\[
 \prod_{\mathcal C}\rho_p
 =\left(\frac{-1}{S}\right)\prod_{\mathcal C}C_p
   \ (-1)^{\lambda(B)+\sum_{p:\ b_p\ne0,\ \lambda(b_p)=0} t_p}
 \tag{*}
\]
for **any** binary linear functional \(\lambda\).
The exponent is simply the parity of the nonzero-pattern
half-valuations. This formula does not discard odd-size orbits
at primes with \(b_p\ne0\); they can carry the entire correction.

## Optimal criterion for eliminating the defect

The last sum of (*) vanishes if \(\lambda\) hits every **active**
nonzero pattern \(b_p\) for which \(t_p\) is odd. More generally,
for a known allowed pattern set \(U\subseteq\mathbb F_2^r-\{0\}\),
the parity of the half-valuations over its sectors is determined
by \(B\) for every assignment of parity weights if and only if
there is a linear \(\lambda\) with \(\lambda(u)=1\) for all \(u\in U\).
Indeed equality of projections means their difference lies in
the space of binary relations among \(U\); the parity of a
difference must be zero. Equivalently the assignment \(u\mapsto1\)
respects all relations and extends from the span. Thus exactly
an **odd relation** among the distinct patterns obstructs the fold.

For three degree primes an odd relation is equivalent to a
triple \(a,b,a+b\) of active nonzero patterns. A shortest odd
relation has no proper relation (a proper even one could be
deleted), hence has at most four elements by the rank bound.
It cannot have one element and therefore has three.
The Lean declaration checks the equivalent finite statement
on all 128 subsets in the three-dimensional cube.

## Complete tame synthetic countercontrol at the actual degree \(231^2\)

This is **not** the harmonic polynomial. It isolates a genuine
information loss in the global square-root residue even if
every tame collision place is locally square and the mixed and
odd-orbit corrections are trivial.

Take primes \(p_1=166013,\ p_2=87121,\ p_3=253133\). All are
\(1\bmod4\); their mod-\(n\) CRT sign patterns are \(1,2,3\)
(ordered coordinates \(3,7,11\)), already with exact \(+1\) or
\(-1\) at each corresponding prime power, before projection.
Thus \(p_1p_2p_3\equiv1\bmod4n\).
In the stationary cyclotomic algebra prescribe values:
* \(p_1p_3\) on order 3;
* \(37+50T+26T^2\) on order 7, \(T=X+X^{-1}\);
* \(1\) on every other order.

The polynomials \(\Phi_d\) are pairwise comaximal over
\(\mathbb Z[1/n]\), since for each \(p\nmid n\) they are
disjoint factors of the squarefree \(X^n-1\bmod p\).
Therefore the prescriptions have a polynomial representative
over \(\mathbb Z[1/n]\), whose denominator can be cleared by a
power of \(n\). Multiplying by this scalar only adds degree-prime
support and is a unit at the three tame primes.

On order 3 the norm is \((p_1p_3)^2\). On order 7 the real
trace satisfies \(T^3+T^2-2T-1=0\); the displayed element has
real norm \(87121\), checked by an exact integer resultant
and by the three-by-three multiplication determinant in Lean.
Thus its complex norm is \(87121^2\).
The **entire tame collision support** is the three listed primes.
Each has one degree-two orbit at depth one: order 3 at \(p_1,p_3\);
order 7 at \(p_2\) (the latter has exactly one real root of
the value polynomial and is inert in its reciprocal pair).
The divided angular value is in \(\mathbb F_p^\times\)
in each degree-two block, hence has square norm. The full
norm is a square, including after denominator clearing
(\(n-1\) is even), so each tame angular unit is square.
The untwisted sign is \(-1\) by the nonsquare discriminant
of the degree-two block at \(p\equiv1\bmod4\), and the ratio
is \(-1\). The two **tame** products are therefore \((-1,+1)\).
No ramified Hasse signs are prescribed. The constant-one
weight has no tame collisions and gives \((+1,+1)\) with the
same \(S\bmod4n=1\). Consequently even the **full** residue
\(S\bmod4n\), not just its projected bits, can lose this
parity for general cyclotomic weights.

**Uniform synthetic extension.**
For every odd square \(n\) divisible by \(21^2\), choose
the three primes by Dirichlet in the classes with sign patterns
\((-,+),(+,-),(-,-)\) on the full 3- and 7-power parts, respectively,
all \(+1\) on every other degree-prime power, and \(+1\bmod4\).
Their product is \(1\bmod4n\) and their order-3 or order-7
reciprocal pairs are inert. The prime \(p_2\) splits in
the real order-seven cubic since \(p_2\equiv-1\bmod7\).
The cubic trace polynomial has discriminant \(49\), so the
totally real cubic has Minkowski bound at most
\((3!/3^3)\sqrt{49}=14/9<2\); its class number is one.
A generator of any degree-one prime above \(p_2\) therefore
has real norm \(\pm p_2\), and lies in the localized trace
algebra over \(\mathbb Z[1/n]\) because the trace order
index divides 7. Use it instead of the displayed
polynomial; the identical calculation gives the complete
tame signs \((-1,+1)\) with square norm and \(S\bmod4n=1\).
For an independent exact control at \(n=441\), the primes
are \(197,7741,881\) and the real trace generator
\(-17-18T+4T^2\) has norm 7741.
This extension concerns synthetic cyclotomic weights only;
it puts no additional restriction on the actual harmonic weights.

## Actual harmonic anchors and verification

At actual \(231^2,p=43\), \(b_p=4\), but both contacts of
orders 7 and 21 are odd-size orbits. Exact depth-one lifts give
divided units \(41,36\); the full angular unit is square,
the ratio is \(-1\), and the correction \(C_p=-1\).
The scalar part for this single prime is \(+1\), so the entire
ratio comes from a correction even though the *global*
Frobenius pattern is nonzero.
At actual \(237^2,p=1423\) the pattern is zero, the roots
1054 and 1205 have divided units 243 and 905, the ratio is
\(-1\), and \(C_p=+1\). This does not assert that these are
the only collision primes at either degree.

Assuming even valuations at all actual collision places, the
complete odd-prime census through \(10^5\) of #846 has a useful
consequence for the affine test. At \(231^2\), the only known
active nonzero tame pattern is \(4\) from \(p=43\).
Failure of an affine character requires either two new
colliders above \(10^5\) with distinct active patterns whose
XOR is 4, or a triple of new colliders. At \(237^2\) the only
known tame pattern is zero, so failure requires three new
active nonzero patterns and therefore three new colliders
above that bound. These are conditional search constraints,
not a proof that the affine character exists in either actual degree.

Replay with Python-FLINT and SymPy:
```sh
python3 Yamamura/Research/check_affine_frobenius_collision_fold.py
```
The finite orbit tests include 162 aggregate assignments
(83 without an affine character), checks of the mixed trace
markers over finite fields, both actual prime profiles, and
the exact order-seven norm/valuation control. Lean checks
rank-three enumeration, the scalar mixed trace factor, and
the exact determinant anchor; the local field and CRT
realization arguments are written.
The main missing step remains an actual arithmetic constraint
on active patterns and corrections at every collision prime,
or a complete actual counterexample. No progress table,
target, or route is changed.
