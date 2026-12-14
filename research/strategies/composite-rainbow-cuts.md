# Distinct labelled collisions forced by an actual conductor minor

Refs #871, #260, #255, #272, #908, #917. This is a conditional
pointwise obstruction, not a proof that a minor exists or that a
collision tree is impossible at every residual degree. It changes
neither the fixed target nor the graph. Base f03c66209b2ae7667d3f4849f5307fc3eaca7c2f.

Let n=m^2 for odd m>=3. Put R_d=abs Res(Phi_d,L_n F_n), d>1
dividing n, W=product R_d. The nonzero hypothesis on W in the
Lean interface is explicit. Choose ANY set K of t packet indices,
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
