# Contract the last relative collision-jet step before expanding it

Scope #1 comment 7649562497; follow-up to #755. This is an exact
memory-reduction method for the computation of the first
critical-value jet, not a new uniform noncancellation claim.
No target, result, graph or verifier edits.

Let q²|d, write Y=X^q, and work in Z[X]/Φ_d, represented by
the basis X^i over Z[Y]/Φ_(d/q) for 0≤i<q. In the relative
subgroup, split the q orbit factors into two consecutive
halves, one of size (q−1)/2 and the other of size (q+1)/2.
Write the two products P and Q using sections P_i(Y) and
Q_j(Y), and retain their first derivatives in the dual
number algebra. The final product is fixed, so all
positive channels are zero. Its zero channel is

    P_0 Q_0 + Y Σ_(1≤i<q) P_i Q_(q−i),

reduced in the lower cyclotomic basis. The contribution at
i=0 has no carry; the remainder needs exactly one carry Y.
The derivatives follow by the product rule in each small
pair. This computes the exact lower norm jet without
creating q−1 output sections that will be discarded.
For small conductors, an independent original full-orbit
step checks every discarded coordinate and compares both
retained coefficients.

There is a separate bounded-chunk multiplication for the
prefix products: partition the inputs as contiguous blocks
and stream each product shifted into a cyclic degree-d
accumulator. This is exact because Φ_d divides X^d−1.
The budget estimates the two inputs' packed size per
multiplication (not the total process RSS), and can be
shrunk to 256 bytes in tests to force the blocked route.
This bounds the workspace of each multiplication without
requiring any large CRT reconstruction; it does not remove
the full upper coefficient arrays for the half-orbits.

The prior #755 direct q=79 run and the initial contraction
without the blocked prefix both exited 137 while working
on the upper packet. Neither is a verification of any
collision content at 79². The exact proof below is for the
algorithm, not a report that the 79² or 83² audit passed.

```sh
YAMAMURA_JET_BLOCK_BYTES=256 python3 Yamamura/Research/check_contracted_collision_jet.py
python3 scripts/verify.py
```

The small direct controls include prime-power and mixed
conductors. Lean checks the two cases in the zero channel
and the exact carry exponent; the cyclotomic invariant
argument and correctness of the streamed reductions are
written mathematics. The first unresolved computational
obligation is to complete the blocked large prefix under
the available limit, or move that prefix itself to a more
aggressively checkpointed fixed-field method. The general
noncancellation obligation is unchanged.
