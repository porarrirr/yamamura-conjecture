# Distinct labelled collisions forced by an actual conductor minor

Refs #871, #260, #255, #272, #376, #395, #406, #908, #917. This is a conditional
pointwise obstruction, not a proof that a useful minor exists or a
collision tree is impossible at every residual degree. It changes
neither the fixed target nor the graph. Base f03c66209b2ae7667d3f4849f5307fc3eaca7c2f.

Let n=m^2 for odd m>=3. Put R_d=abs Res(Phi_d,L_n F_n), d>1
dividing n, W=product R_d. The initial Lean statements take nonvanishing explicitly;
the quantitative extension below discharges it. Choose ANY set K of t packet indices,
including nonsquarefree indices if desired. Label each integer
u>0 by t signs c_j(u) in F_2, additive under multiplication.
For example one may use valuation parity or the quadratic sign of
the q-free part modulo an odd prime q (negative = 1). In the
latter case c_j(q)=0; q need not be coprime to n. Form the matrix

    M_{i,j}=c_j(R_i), i in K.

Suppose det M is nonzero. If W is a square then the following
objects must exist **simultaneously**:

* t distinct rational primes p_j, all dividing the selected product;
* two nonsingular t-by-t matrices whose jth columns are the
  odd-depth incidence vector (v_{p_j}(R_i) mod 2) over K, and the
  prime-label vector (c_i(p_j)) over the t probes, respectively;
* one edge for each p_j joining two different packets of odd
  p_j-valuation, with at least one end in K. After contracting the
  complement of K to a root, these t edges form a tree. An edge
  can reach the root only if the **sum** of the omitted valuations
  there is odd, and at least one original omitted packet then has
  odd valuation.

For primes q|m and a probe c=(q-free unit/q), a nonzero c(p)
forbids every q-bearing endpoint for that label. Indeed p!=q,
ord_q(p) is even, and the packet norm factors through Q(zeta_q).
Even ramification in the larger field at p does not change the
even multiplier from the residue degree in Q(zeta_q). More
generally every q dividing either endpoint, q!=p, must have
ord_q(p) odd, not just positive quadratic character. These are
paper applications of the norm restriction in #260/#536, not
new formal number-field results.

## Why the same labels work

Write x_p for the low incidence column, y_p for the probe column.
Then M=sum x_p y_p^T, directly by multiplicativity of the signs.
The Lean proof of joint_minor expands the determinant by columns,
groups terms by the image of the choice function, and chooses
one image with nonzero sum. Every nonzero term uses an injection
because repeating a prime repeats a scaled column. Thus its
image has t labels. In the restricted sum on this image every
other nonzero term has the same image by cardinality. The
restricted matrix is the product of the two selected square
matrices, one transposed. Its nonzero determinant forces both
determinants nonzero. Choosing two separate independent sets of
labels without this argument would not suffice.

For each selected prime append the omitted parity as a root
coordinate. Under the square hypothesis the resulting column
sums to zero. Choose any marked low coordinate as centre. Its
root-deleted column is the sum of the star edges from that centre
to all active coordinates, with the zero self-edge allowed in
the expansion. This is a vector statement over F_2, not the
assertion that there are only two odd contacts. Multilinearity
and the already nonzero incidence determinant pick one edge of
each star with nonzero joint determinant. Therefore a binary
vertex colouring which is zero at the root and constant along
each selected edge must vanish everywhere (every_cut). This
is exactly connectivity, and t edges suffice for a tree on
t+1 vertices. Even omitted multiplicity never manufactures a
spurious root edge.

The Lean conclusions odd_actual_of_no_tree and
discr_not_isSquare_of_no_tree use the full actual product of
TruncatedLogConductorProduct. If no such tree exists, a prime
of the selected product has odd valuation in W, and the actual
rational discriminant is nonsquare. No density or CRT independence
hypothesis is present. Proving the particular norm/Legendre
constraints that rule out a tree remains an arithmetic problem.

## Verification and limits

Lean 4.36.0 with the pinned Mathlib, direct compile using
warningAsError and autoImplicit=false, and single-module
leanchecker replay passed. The reported axioms for joint_minor,
select_edges, every_cut, untie and discr_not_isSquare_of_no_tree
are propext, Classical.choice and Quot.sound. Reproduce in a
prepared checkout:

    lake build Yamamura.Research.CompositeRainbowCuts
    lake env leanchecker --verbose Yamamura.Research.CompositeRainbowCuts
    python3 scripts/verify.py

Full repository verification was not run for this checkpoint.
No result for every residual input is claimed. In particular the
fixed-s density construction of #917 does not supply a nonsingular
minor at an arbitrary m; the #908 examples caution against
inferring impossible collisions from scalar signs alone.

## Removing known collisions without losing the original buckets

Fix the same K and probes throughout. Write Omega for the prime
support of the selected product, and let S be any certified subset
of Omega. Compute

    M' = M + sum_{p in S} x_p y_p^T = observed(Omega \ S).

If det M' is nonzero, joint_minor supplies t NEW primes outside S
with independent incidence and independent sign columns, even
without a square hypothesis. If W is square, linked_tree_of_even
on Omega \ S forces a tree using only those remaining primes.
The same conclusion follows if just those remaining valuations
of W are even. If S already supplied a tree, the second tree is
label-disjoint, not necessarily disjoint as a set of unlabelled
edges. No new labelling, choice of probes, or contraction is
allowed in that subtraction. Equivalently, if no such second tree
exists, odd_of_no_linked_tree on Omega \ S and buckets_prod supply
an odd valuation of the full W outside S. This application of the
Lean lemmas is a paper corollary, not a formal computation of the
packet values below.

## Two exact controls

The script in this directory tests two fixed roots, not a scan or
a residual-coverage assertion. Bit i of a column refers to row i
in the stated order, starting at zero. A bit 1 is a negative sign.
Run without -O using CPython 3.12.16, python-flint 0.9.0 (FLINT 3.6.0):

    python3 -m pip install python-flint==0.9.0
    python3 -B research/strategies/check_composite_rainbow_cuts.py

Here is the reduction used for the large inputs. For p<=n prime,
k=floor(log_p n) and b=floor(n/p^k), the reduction of L_n F_n is

    (L_n/p^k)/b * (X h(X))^(p^k),   h(X)=b sum_{i=1}^b X^(i-1)/i.

This follows by keeping exactly the indices with valuation k.
On each Phi_d and on G_n=(X^n-1)/(X-1) the scalar contributes an
even power, the X factor has resultant 1, and the Frobenius
power is odd. Thus the raw Legendre inputs, up to squares, are
Res(Phi_d,h) and Res(h,G_n). This is valid also for p|n by
multiplicities. The complex norm equals its absolute value by
pairing the nonreal roots with their conjugates. In the controls
a nonzero full residue also proves that all packets are nonzero.
Polynomial geometric sums modulo h avoid cancelling X-1.

**No tree.** At n=21^2 all eight integer packet norms, in order
(3,7,9,21,49,63,147,441), are computed by folding L_n F_n modulo
X^d-1. All 28 pairwise gcds are 1. At the seven probes
(149,151,163,179,181,191,11) the actual columns are
(15,29,65,48,132,172,235), agreeing separately with the
small-polynomial calculation. All seven full signs are positive,
but the first seven rows have rank 7. A tree is impossible: not
even one pair shares a prime. In fact the seven distinct labels
from joint_minor all have odd full valuation. This control lies
below the residual threshold and makes no new range claim.

**A tree exists, but does not exhaust the minor.** Take

    m = 62242503189724334177821901201147136587836426980466485,
    n = m^2, K = (9,21,25), Q = (59,79,113), S = (19,43,151).

Here 9|m, each q in Q divides m, and n lies strictly inside the
third dyadic quarter. For each q use the q-free unit sign. The
leading digits b and the three raw packet inputs followed by
the full raw input are:

    q      b     9    21    25    full
    59    12    44    48    11      22
    79    16    62    69    48      65
    113    7     9    46     1      97

All full signs here are positive and nonzero. The following are
ALL contacts at each p in S; each triple is (order,z,u). The
prefix B is floor(n/p^(k-1)).

    p      k    b      B     contacts
    19    82    5    102     (3,7,15)   (9,17,10)
    43    64   11    478     (3,36,15)  (21,9,38)
    151   48    9   1500     (5,19,58)  (25,86,55)

Indeed p does not divide n and gcd(h,X^n-1) equals the product
of precisely the two displayed linear factors; this rules out
nonsplit contacts too. All n-th roots are simple modulo p.
At a listed residue z the lift w=z^p mod p^2 is the root of
unity of the same order. For k>=2 the constant disappears, and

    p^k F_n(w) = sum_{i=1}^b w^i/i
                 + p sum_{1<=i<=B, p not dividing i} z^i/i  mod p^2.

Its residue divided by p is the displayed u, always nonzero.
The factor L_n/p^k is a unit. Consequently each listed packet
has depth exactly 1, every other packet depth 0, and all three
full depths are 2. Each of these labels has exactly one omitted
endpoint. Thus X=I and the contracted edges really form a star.

With the stated K and Q the columns of M, the contribution
X Y^T of these same three primes, and the remainder M' are

    M=(5,6,2),     X Y^T=(6,2,7),     M'=(3,4,5).

All three have rank 3. The observed star has independent sign
labels as well as independent low depths. The remainder forces
at least three further distinct prime labels with independent
low depths and sign labels. Complete cancellation would require
a SECOND tree on exactly the same four vertices, disjoint from
the first in prime labels. This is genuinely conditional, not
an assertion of a second tree or of three odd full valuations:
at p=53 the leading digit is 2, n=9 mod 52, and
3(2^n+1)=2 mod 53 is a nonsquare. This m is NOT residual.

**The second control recurs infinitely often.** This is a paper
argument. For every p in S, Q or {53}, let b be its displayed
leading digit (2 at 53), and take the product D of all these p
and all the numbers p^j-1 for 1<=j<=b-1 at each p. Put C=1+2D.
Replacing m by m C^a leaves n unchanged modulo these numbers.
Every root of h has nonzero residue and degree at most b-1, so
its n-th power is unchanged whenever b is unchanged. For q in
Q and 53, h(1) is nonzero; therefore the full resultant via G_n
is unchanged even with multiplicity. For p in S the contact gcd
is unchanged since p still does not divide n. The packet inputs
and contact units remain the same if the stated prefixes remain
the same. Simultaneous recurrence of a times the finite vector
(2 log_r C)_r modulo one, for r=2 and the listed primes, gives
unbounded positive a arbitrarily close to zero on the torus:
take differences in a convergent subsequence with unbounded
index gaps. All the specified intervals are strict at the base
point, so sufficiently close returns preserve the dyadic quarter,
the one-digit windows at Q and 53, and both digits at S. This
extends the example, including its separate 53 witness, not the
coverage of the residual set.

What is missing pointwise for odd-composite-witness (#871) is
an actual nonzero minor after any deletions used in the argument,
and an arithmetic obstruction to a linked tree on that same
remaining support. Neither #917's varying-family independence
nor #908's scalar-free controls supply these facts.

## Follow-up: an unconditional rank-minus-capacity bound

Base for this follow-up: #919 at
d3d88bb265691b70a94e87d6bb8cdaadf23d177c.
The paper argument in [#406](https://github.com/porarrirr/yamamura-conjecture/blob/d6368608833b391693122828d32cef9c96545193/research/strategies/residual-smith-rainbow-forest.md)
already proves the rooted rainbow forest under the square
hypothesis and includes lcm budgets. The initial part of this
module formalizes the previously unformalized simultaneous-minor,
multilinearity and rooted-cut steps for one contracted root, with
the actual conductor endpoint. It does not formalize all of #406's
other claims. Compare [#376](https://github.com/porarrirr/yamamura-conjecture/blob/b7bb127879e3af550dbe858a4af83cd03b226d19/research/strategies/joint-character-labelled-cancellation-dual.md)
for the joint edge span and #395 for prime-wise clique constraints.

The extension below assumes neither that W is a square nor that
the observed matrix is nonsingular. Its conclusion counts distinct
odd valuations of the FULL product, even when other labels really
do cancel. It is independent of GRH. It need not give a positive
count at every root.

### Exact statement

Keep the same notation, including the root for all packets outside
K. Let D be any finite deletion set and s=Omega \ D. Define

    M_D = M - sum_{p in D intersect Omega} x_p y_p^T
        = sum_{p in s} x_p y_p^T,                 r = rank(M_D).

The sign family is indexed by K, as in the Lean type. It is
permissible to pad it with zero signs or linear combinations.
M_D and its rank depend on the chosen rows K, probes and deletions,
not on a free choice of signs for omitted packets. Changing K
changes the contraction and generally the support as well.

For a prime p in s, call (a,b) a genuine pair when a and b are
different buckets, both of odd p-valuation. A root occurrence
requires **odd total omitted depth**, not mere omitted support.
Let k be the maximum j in {0,...,|s|} with this property:

* There are j distinct prime labels from s, each with a genuine pair.
* For these same labels each of three families of columns is
  independent over the two-element field: the low depths x_p,
  the prime signs y_p, and the root-deleted edge columns e_b-e_a
  (where e_root=0).

This is ForestSize and capacity. It is the maximum over **all**
such choices, not just one list encountered by a search. The
definition neither requires even full valuations nor requires that
the family extend to a basis or a tree. Thus even an edge on a
three-way odd support is counted if eligible. The empty family
works, so the maximum is defined even at zero rank.

For every n, K contained in the nontrivial divisors of n,
additive sign family and finite D, one has

    #{p in s : v_p(W) is odd} >= max(0, r-k).

Moreover one can select at least this many surviving primes with
independent x_p and y_p and assign them distinct K-vertices of odd
depth. These are actual_defect_bound and actual_defect_witnesses.
The nonzero condition is discharged by all_packets_nonzero, using
the existing binary monomial proof. For n an odd square, r>k
gives the rational endpoint discr_not_isSquare_of_rank_excess.

### Why singular matrices work

Compress to the observed rank by matrices A and B such that
A M_D B^T=I_r, using rank normal form. The simultaneous-minor
lemma chooses r distinct prime labels giving nonsingular
compressed matrices of A x_p and B y_p. Linear independence
pulls back to the original vectors. For each label complete its
low depth column to sum zero by appending minus the sum of the
low coordinates. For an even full depth this is the true root
coordinate. Use a marked low centre in this case. For an odd
full depth it need not be the true coordinate. Use the root as
centre in this case, even if its corrected mark vanishes.

Expand the star sums **after applying A**. Multilinearity gives
one edge per label whose images under A are independent, hence
the original edge columns are independent. The even-depth labels
give genuine edges. The others give auxiliary edges from the
root to genuine marked low vertices, distinct since repeated
edge columns violate independence. In particular the auxiliary
edges never assert odd omitted depth. At most k selected labels
have even full depth, proving the lower bound. At r<|K| the
selected edges are a forest and need not form a spanning tree.

The lemma capacity_le_of_cover allows an upper bound without
finding an optimal forest. Take subspaces X,Y,E of the low,
sign and edge spaces. Suppose every genuine pair at any label
in s satisfies at least one of

    x_p in X,    y_p in Y,    e_b-e_a in E.

Then k <= dim X + dim Y + dim E by independence on each
subfamily. One may cover a proven superset of candidates. For
example, if a partition into c blocks of the |K|+1 vertices
has every crossing label in a sign space of dimension h, take
E to be the span of internal edges, of dimension |K|+1-c.
This gives k <= |K|+1-c+h. The subspace bound is formal; the
partition interpretation is a paper specialization.

### What is bounded for the actual controls

At 441 the 28 gcds make k=0 and rank 7 gives at least seven
distinct odd full valuations. On the large example above with
three probes and no deletions, the certified star gives k>=3
and ambient dimension gives k<=3. Thus the deficit is zero,
not a proof of squareness. Deleting S leaves rank 3 but the
exact remaining capacity is **not** computed.

To test a singular matrix with k>0 and r>k at the same large
root, use the following extra singleton contacts. The same
gcd and two-digit checks as above prove there are no other
contacts, even over extensions, at each listed prime.

    p      k    b      B     (order,z,u)
    67    57   31   2128     (11,40,38)
    163   47   41   6722     (27,65,62)
    271   43    9   2532     (135,103,49)

Enlarge K in order to (9,21,25,11,27,135). After the first
three Q probes append v_67+v_271, v_163+v_271 and v_67+v_163
modulo two. Each of these vanishes on W, as do the original
three probes. These are additive signs in the stated sense.
No genuine pair can use the three singleton labels, and all
other labels have their last three sign coordinates zero.
Thus k<=3 by the sign-space bound, over **all** primes, not
only those checked in a finite range. The original three
star labels attain 3, even after deleting any of the singleton
labels. With the printed column convention the results are:

    D                columns of M_D          r   k   r-k
    empty            61 38  2 40 48 24       5   3    2
    67               53 38 10 32 48 16       5   3    2
    67,163           53 38 10 32 32  0       4   3    1
    67,163,271       53  6 42  0  0  0       3   3    0

The three extra probes were designed using known singletons;
this is a control of the quantitative mechanism, not a new
method for finding those primes. The examples make no assertion
that this capacity is typical. The original nonsquare witness
at 53 still excludes this root from the residual set.

### Evidence boundary

The pinned Lean 4.36.0 direct build, warnings as errors, took
5.495 s, max RSS 2,132,312 KiB. Single-module kernel replay took
2.651 s (child high-water mark 3,454,848 KiB). The axioms for
completed_selection, capacity_le_of_cover, actual_defect_witnesses,
actual_defect_bound and discr_not_isSquare_of_rank_excess are
only propext, Classical.choice and Quot.sound. The checker tests
the exact arithmetic inputs to these controls separately; the
integer calculations are not Lean certificates. Use the same
replay commands as above. No proof-graph, target or verification
changes. Full repository verification is still unrun here.

The outstanding pointwise task is to force r>k, or another
witness, for every prescribed residual composite root. A theorem
with an unconditionally valid but possibly zero lower bound does
not resolve this task.
