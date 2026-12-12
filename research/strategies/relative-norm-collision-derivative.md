# Exact complete collision support by relative norm dual numbers

Scope #1 comment 7649078152, actual constant-one input throughout.
The scalar collision criterion is from #697/#699, and #717 already
uses a conductor drop for the norm alone. This work propagates
both norm and first jet during conductor drops without inversion or
resultant reconstruction, and yields complete additional audits.
No target, result, verifier or graph edits.

For an odd degree n set A=L_n F_n and
G=(X^n−1)/(X−1). Write
D(T)=Res(G,A+T), W=D(0), J=D'(0). The old collision-prime
certificate is C=gcd(W,J). We compute these two exact integers
by treating T as a dual number epsilon with epsilon²=0.
Multiplication is simply (a,b)(c,d)=(ac,ad+bc). The operation
is valid even after reductions where some factors are nonunits.

For d|n and d>1, start with the cyclic reduction of A and with
derivative 1 in Z[X]/Φ_d. If q²|d, let r=d/q. The generator
sigma:X↦X^(1+r) gives Gal(Q(ζ_d)/Q(ζ_r)) of size q:
modulo d its kth power is 1+kr, since r² is divisible by d.
Compute the q-conjugate product by binary orbit doubling,
keeping the pair in the power basis modulo Φ_d at each step.
Both components are invariant under sigma. Since
Φ_d(X)=Φ_r(X^q), equivalently
1,X,…,X^(q−1) is a basis over Q(X^q), every nonmultiple-of-q
coefficient in each reduced component is zero. Delete all
those coordinates and reindex the surviving exponents /q.
The result is the relative norm of the dual number. The
implementation checks every discarded coordinate exactly.

Repeat until the conductor is squarefree. There compute the
remaining norm with the cyclic local components of
(Z/d)^×, using the CRT to make a local generator act
as identity on the other components. Arithmetic is over Z
in each cyclotomic power basis. Products for the different
conductors give (W,J). This does not require a rational
polynomial inverse, a precision bound for a dyadic inverse,
or constructing the higher pencil coefficients. The
smallest wild layers are not all multiplied at full
cyclotomic dimension.

## What the two integers certify

Over an algebraic closure of the residue field the critical
pencil is a product (A(z)+T) over critical roots counted
with multiplicity. Both the constant and first coefficients
vanish exactly when at least two entries A(z) vanish.
For p∤n this is the actual corank≥2 criterion of #697,
and multiplication by 1−X does not change that corank.

For odd p|n, write n=p^s m (p∤m). The reduction of A is a
nonzero scalar times H_b(X)^(p^h) with h≥s, where b is the
leading p-digit. Any zero primary critical component is
therefore zero throughout, since its multiplicity in G is at
most p^s. Thus the multiplicity criterion still counts the
corank. If A has no zero there, the extra factor 1−X creates
just a one-dimensional kernel at the identity, not a
collision. If A has any zero component, its corank is already
at least two because p is odd. For p=2 the monomial reduction
of A makes W odd. This recovers the existing complete support
criterion at both tame and degree primes.

If C=1, each p dividing W has exactly one stationary zero
over the algebraic closure; at an odd square degree it
cannot be a degree prime, and that zero must be fixed by
residue Frobenius. Hence p belongs to exactly one conductor
d and p≡1 mod d. The different packet norms are then pairwise
coprime, and an odd norm valuation in any packet is a private
odd full discriminant valuation.

## Actual strict-Q3 audits

At n=41²=1681, 57²=3249, 59²=3481 and 81²=6561 the complete collision
content is 1. Therefore the two products over collision primes
give (+,+), not the required (−,+), in each case. The exact
isolated part is nonsquare, independently giving a private
odd valuation. This is stronger than checking a range of
small collision primes, but is still a result at named
degrees, not all strict-Q3 squares.

For n=3249 and 6561, the eight actual packet norms separately
retain a nonsquare part after completely dividing all primes
at most n. At 3249 the only below-degree factor is 229 of
depth one in conductor 19; at 6561 it is 487 of depth one in
conductor 243. The collision result shows there are **eight
distinct above-degree private rational odd valuations** in the
full discriminant at each input, one for each conductor, all
in the corresponding fully split residue class. No identities
of these sixteen above-degree primes are asserted. At each of
n=1681 and n=3481, both packets similarly provide private
above-degree odd valuations. The only below-degree factors
there are respectively 83 in conductor 41 and 827 in conductor
59, each at depth one. Below-degree factors are checked with
actual integer valuations rather than presumed split.

Eight small exact multiplication-matrix characteristic
pencils cross-check (W,J) including mixed and prime-power
conductors. Two direct Horner evaluations on wholly split finite fields per
large input also check the residue pair without any conductor
drop. The independent #699 full dyadic inverse at n=1681 was
stopped by the environment at its final high precision; no
completed independent full-inverse replay is asserted.
The new relative solver has no such dyadic input.

```sh
python3 Yamamura/Research/check_relative_collision_derivative.py
python3 Yamamura/Research/check_relative_collision_derivative.py --verify-split 1681 3249 3481 6561
python3 Yamamura/Research/check_relative_collision_derivative.py --packet-cut 3249 1681 3481 6561
python3 scripts/verify.py
```

Lean verifies the dual product merge, the square-zero generator
arithmetic, the invariant nontrivial-coordinate erasure, and
the abstract exact two-zero detection. The cyclotomic norm
links and the harmonic reduction are written arguments.
Remaining: a uniform bound or exclusion for the actual
collision content, or independent forced noncancellation for
every prescribed degree, in particular when this content is
not 1.
