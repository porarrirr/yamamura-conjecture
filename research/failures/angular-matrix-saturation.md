# Exact saturation of finite cyclotomic angular matrices

Refs #1, [scope](https://github.com/porarrirr/yamamura-conjecture/issues/1#issuecomment-7577082514),
#475, #535, #536. This rules out a class of **auxiliary cancellation
arguments**, not the Yamamura conjecture.

**Exact statement (prose).** Fix any finite nonempty list of odd positive
conductors d_i, and any positive modulus M. Prescribe one unit
u_i in (Z/MZ)^× per conductor. Assume u_i is 1 modulo gcd(M,d_i).
There are positive norms coprime to M N_i of algebraic integers in
Q(ζ_{d_i}) with all these residues. Moreover:

* There is such a tuple with square total product if and only if
  the product of the u_i is a square in (Z/MZ)^×.
* There is always such a tuple with nonsquare product.
* In the square construction one can require all prime divisors to be
  above any specified bound, to split completely in the fields in
  which they occur, and to have one of just two incidence patterns:
  exponent 1 in exactly two columns, or exponent 2 in one column.
  The nonsquare version can be made by introducing a single additional
  fresh split prime into one column.

The congruences modulo gcd(M,d_i) are necessary by #535/#536, applied
to complete prime-free parts. This also applies to the angular data
of genuine harmonic norms when each norm is first stripped of all
prime powers at the primes dividing M. Indeed, for a fixed q|M the
full powers stripped at primes r≠q are themselves 1 modulo
q^min(v_q(M),v_q(d_i)) by the primary-component statement in #536.

## Principal split primes in a residue class

For finitely many selected cyclotomic fields F_i, put d=lcm(d_i),
F=Q(ζ_d), and B=Q(ζ_lcm(d,M)). Let H be the compositum of their
Hilbert class fields, including F. Then H/F is unramified at every
finite prime (unramified local extensions remain unramified after
base change and compositum). Also H is Galois over Q: the Hilbert
class field is preserved by every automorphism of its Galois base
field over Q. The intersection H∩B is exactly F. In fact, the
cyclotomic Galois group of B is the direct product of its prime-power
unit groups, with inertia at each rational prime corresponding to its
own coordinate. The kernel of restriction to F is the product of
its intersections with those inertia groups. Any quotient of that
kernel giving an unramified intermediate extension over F kills all
these generating inertia subgroups, so is trivial.

Consequently any compatible pair of congruences p≡v mod M and
p≡1 mod d with v a unit can be imposed together with splitting in H.
The corresponding element of Gal(B/Q) restricts to identity on F,
so extends to an element acting trivially on H by the intersection
equality. Chebotarev for BH/Q gives infinitely many primes with that
conjugacy class; the two restrictions are conjugacy invariant.
A degree-one prime of F_i above such p splits in its Hilbert class
field, so has trivial ideal class. Its generator has absolute norm p.
This proves the claimed existence, with a freely chosen finite
exclusion set. Relevant references: [MIT global class field theory,
Hilbert class fields](https://math.mit.edu/classes/18.785/2021fa/LectureNotes24.pdf)
and [MIT Chebotarev](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf).

## Constructing the square and nonsquare tuples

Work one row q^b || M at a time. For each column put
a_i=min(b,v_q(d_i)). Choose a pivot j minimizing a_i. The permitted
residue subgroups H_i=ker((Z/q^bZ)^×→(Z/q^{a_i}Z)^×) satisfy
H_i⊆H_j; when a_i=0 the subgroup is the whole unit group. If the
row product is a square, find a square root w in H_j. When a_j=0
this is just the hypothesis. Otherwise q is odd (all conductors
are odd) and H_j is a finite group of odd order q^(b−a_j), so squaring
is bijective there. Working in H_j instead of the full unit group is
essential to meet the compatibility condition for the prime used in
the correction.

For each i≠j use the following paired transfer. Every prime used
has residue 1 in all other rows of M:

* Choose P_i of residue u_i and put it once in both columns.
* Put one additional **squared** prime Q_i in the pivot with residue
  adjustment u_i^(-2) (its base residue is u_i^(-1)); it need only split principally in the pivot.

The update is u_i in column i and u_i^(-1) in column j. The total
contribution is the rational square (P_i Q_i)^2. A private squared
prime of base residue w in the pivot restores its residue to
w² ∏_{i≠j}u_i^(-1)=u_j. Carry this out independently at each row
and multiply. It gives the desired square total with paired and
private-square primes only. Necessity follows by reducing a square
total modulo M.

To realize arbitrary compatible rows without the square hypothesis,
choose one split principal prime of residue u_i modulo M just for
column i. To get a nonsquare total in all cases, inspect the resulting
total and, if square, multiply a single column by a fresh principal
split prime congruent to 1 modulo M. The same fresh-prime step changes
the square construction into a congruent nonsquare one whenever the
square hypothesis holds.

## Sharp boundary and reproduction

The theorem is distinct from #475: it describes an entire finite
residue image (not just mimics of one already realized input), gives
a paired-support normal form with all new primes arbitrarily large
and completely split, and matches prime-free residue matrices only.
It does **not** preserve arbitrary separate local valuations, field
jets, heights, or the exact harmonic coefficient relations at new
primes. In particular it cannot explain away a proven odd rational
valuation. A successful universal argument must use such extra data,
or show a negative product character for every degree with a
degree-dependent modulus; testing more factorwise congruences whose
total remains a square cannot by itself force nonsquareness.

Lean checks the group reconstruction and the odd-order correction;
the Hilbert/Chebotarev argument remains in prose. The exact replay
compares both constructions with genuine n=25 prime-free residues
modulo 8·25·13·53 and verifies explicit principal prime norms by
integer cyclotomic resultants. It also exhausts small residue rows,
including nontrivial nested 3-primary kernels.

```sh
python3 Yamamura/Research/check_angular_matrix_saturation.py
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
```

## Positive route: angular signs after a proved collision cut

Let q be an odd test prime (it need not divide the degree), and take
a graph on the actual q-free conductors. Require an edge between any
two conductors that have odd valuations at a common rational prime r
with Legendre sign (r/q)=-1. The graph may be a supergraph obtained
from rigorous gcd or collision caps. If one connected component's
product of q-free angular units is a nonsquare modulo q, #536 extracts
such an r with odd valuation in that component. An odd contribution
at a q-divisible conductor is impossible by the inertia divisibility.
Any odd contribution at a q-free conductor outside the component
would create an edge from an odd column inside the component. Hence
the total actual norm has odd valuation at r. This criterion can work
even if the **total** q-angular unit is square.

Conversely, at precision one, for any proposed collision graph, if
every q-free component sign-product is square, the abstract square
construction can be made to use paired primes only on edges of that
graph. Route the transfers to a component pivot along a spanning
tree, by removing each leaf after transferring its current residue.
An edge within the q-free component allows every q-row unit by the
principal split-prime lemma, and all other rows remain 1. Each pivot
then receives a private square correction. Rows at q-divisible
conductors are already 1. This characterizes what the angular signs
and the prescribed pair graph alone can prove in the abstract model;
the higher-precision version here is only proved without edge
restrictions.

Two exact controls: at n=25 (q=29) and n=49 (q=53), the two actual
cyclotomic resultants have gcd 1 and **both** have negative angular
sign. The full angular sign is +1, but the two columns cannot share
a negative prime and the component criterion supplies a witness
without factoring either norm. These are controls of the criterion,
not new unresolved degree coverage.

## Lean verification status

`Yamamura.Research.AngularMatrixSaturation` compiles under Lean 4.36 and is kernel-checked: pivot reconstruction of the unit matrix from principal positive norms, paired transfer totals along the collision graph, squareness of odd-order corrections, and the key survival theorem — a negative angular sign on any connected component survives all external cancellation. Registered as graph node `angular-matrix-saturation-input`. Simultaneous principal splitting through Chebotarev, class-field realizations, and the graph bound for hard degrees remain unformalized.
