# Fold the Hasse ratio using only the square-supported collision norm

Scope: [#1](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7660205278).
This strengthens the scope of the prime-square global fold in
[#791](https://github.com/porarrirr/yamamura-conjecture/pull/791),
which starts with a square root of the full odd norm.
Here **only the collision part** is assumed to have even valuations.
In particular an odd singleton valuation does not prevent using the
fold. There is also an unconditional common-inversion-sector
formula for arbitrary odd squares, not just prime squares.
This is a reduction for the ratio of the two signs, not a proof
of the requested simultaneous exclusion.

## A common-inversion sector without any squareness assumption

Let \(n>1\) be an odd square, and use the actual LCM-cleared
harmonic norm \(W\) for \((X^n-1)/(X-1)\).
At an odd prime \(p\nmid n\) write its contact depths as
\(d_{p,i}\) on Frobenius orbits of sizes \(f_{p,i}\), so
\(v_p(W)=\sum_i f_{p,i}d_{p,i}\). Orbits of depth zero can be included.
The ratio of the two local Hasse signs is
\(\rho_p=\chi_p(g_p(1))\), where \(g_p\) is the product of the
odd-depth contact factors; this is the tame ratio in
[#844](https://github.com/porarrirr/yamamura-conjecture/pull/844).
Write \(H={\rm oddpart}(\phi(n))\).

Choose any set \(E\) of prime divisors \(p\nmid2n\) of \(W\) whose
Frobenius on \(\mu_n\) has a power equal to inversion.
Equivalently, if \(F=\operatorname{ord}_n(p)\), then \(F\) is even
and \(p^{F/2}=-1\bmod n\); \(F/2\) may be **even**.
For an orbit of roots of order \(d\mid n\), \(d>1\), its size
\(f=\operatorname{ord}_d(p)\) is even and \(F/f\) is odd,
since inversion is nonidentity also on that orbit.
In particular every prime of \(E\) is a geometric collider
and has even \(v_p(W)\). Furthermore
\[
 (p^{f/2})^H\equiv-1\bmod n.
\]
Its square is 1 because \(F\mid fH\); its odd \(F/f\)-th power
is \(-1\), establishing the assertion in the composite ring as well.

For an orbit of size \(f=2m\) inversion is \(p^m\), and for an
orbit root \(z\) the contribution at odd depth is
\[
 \chi_p(N(1-z))
 =(1-z)^{(p^{2m}-1)/2}
 =(-z^{-1})^{(p^m+1)/2}
 =-\chi_p(-1)^m .
\]
Here the odd order of \(z\) divides \((p^m+1)/2\).
Let \(k_p\) count the odd-depth orbits. Across the orbit set the
ratio is \((-1)^{k_p}\chi_p(-1)^{v_p(W)/2}\) and
\((p^{v_p(W)/2})^H=(-1)^{k_p}\bmod n\).
Thus for \(S_E=\prod_{p\in E}p^{v_p(W)/2}\) one has the exact fold
\[
 \prod_{p\in E}\rho_p
 =\operatorname{sign}_n(S_E^H)\,(-1/S_E),
 \qquad \operatorname{sign}_n(\pm1)=\pm1 .
\]
The last factor is the Jacobi symbol with odd positive denominator.
The identity needs \(S_E\), not a factorization once that integer
is supplied. It does not itself extract \(S_E\) from an
arbitrary unfactored integer norm.

## Prime-square fold on the hypothesis the user actually needs

Let \(n=q^2\), \(q\) odd prime. Even order modulo \(q\) implies
even order modulo \(q^2\) with the same 2-part, hence its
halfway power is the unique order-two element \(-1\).
Odd order modulo \(q\) stays odd modulo \(q^2\).
Thus **all** even-order prime divisors of the tame norm are
included in the common-inversion sector. The degree prime
\(q\) is not a collider in the actual harmonic input:
its leading normalized band is a monomial \(X^{q^2}\)
on the degree-prime fibre and is a unit; see the degree-prime
corank calculation of [#846](https://github.com/porarrirr/yamamura-conjecture/pull/846).

Let \(W_C\) be the saturated part of \(W\) supported on the
odd collision primes, and assume \(W_C\) is an integer square.
This is necessary if the discriminant is locally square at
every odd collision prime. It does **not** assume that the
regular angular units are squares, and does not impose
anything on singleton valuations. Put \(S=\sqrt{W_C}>0\),
\(h={\rm oddpart}(q-1)\); let \(O\) be the odd-order collision
primes. The \(O\)-part of \(S\) has \(h\)-th power 1 modulo \(q\),
so \(S^h\bmod q\) is already a sign. Consequently
\[
 \boxed{\quad
 \prod_{p\text{ odd collider}}\rho_p
 =\operatorname{sign}_q(S^h)(-1/S)
       \prod_{p\in O}\chi_p\bigl((-1)^{v_p(W)/2}g_p(1)\bigr).
 \quad}
\]
Here \(S\) can be computed by an integer square root once
\(W_C\) is extracted by the first-jet saturation in
[#847](https://github.com/porarrirr/yamamura-conjecture/pull/847).
No factorization or local depth recovery in the **even-order**
sector is needed for this fold. For \(q\equiv3\bmod4\)
quadratic reciprocity replaces the first two factors by
\((q/S)\). The required Hasse products \((-1,+1)\) force
the right side to be \(-1\).
The two individual signs and the angular-square tests remain
separate obligations.

At an odd-order \(p\), if inversion matches all depths
modulo four, its \(O\)-correction is \(+1\).
Indeed the orbits form disjoint reciprocal pairs of the same
odd degree. For a pair, its half-valuation modulo two is the
common depth parity when the depths agree modulo four.
The \(g_p(1)\) factor is absent for even depths and is
\(\chi_p(-1)\) for odd depths, since
\(N(1-z^{-1})/N(1-z)=N(-z^{-1})\), with \(N(z)\)
of odd order. The two contributions cancel.
Stability of the odd-depth set by itself is not sufficient:
over \(\mathbb F_{23}\) two reciprocal degree-three factors
of order 7 with depths \(1,3\) have correction \(-1\);
depths \(1,5\) instead give \(+1\).

## Exact demonstration of the weaker assumption

At the actual strict-Q3 \(n=25\), the norm and its first jet
by exact integer resultants give full odd collision support
\(\{31\}\), with \(W_C=31^2\). The full norm is **not**
square: \(v_{11}(W)=1\) outside the collision support.
The two roots 2 and 4 lift to depth one at 31, and the
odd-order correction is positive. The fold from \(S=31\)
correctly gives ratio \(-1\). The local angular unit at 31
is nonsquare, so this is **not** a counterexample to the
simultaneous exclusion. It demonstrates that the fold is
valid for collision data even when the full square hypothesis
of #791 is unavailable.

Replay with Python-FLINT and SymPy:
```sh
python3 Yamamura/Research/check_collision_only_ratio_fold.py
```
The Lean module checks the group product fold, the odd-degree
parity, and the depth-pair arithmetic. Cyclotomic, Frobenius
and local Hasse arguments above are written, not Lean endpoints.
The unresolved uniform step is controlling the actual
odd-order corrections together with the angular squareclasses
and both individual signs.
