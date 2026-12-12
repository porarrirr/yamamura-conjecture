# Two limits of unmodified cyclic projectors

Refs #1, #706, and [composite projection](../strategies/composite-translate-projection.md).

**The rejected extension:** for every conductor, either a single order-two difference kills every even nonsplit Frobenius word, or multiplying separate differences for all order-two generators does. For conductor 21 the group contains the distinct involutions $8,13,20$, with $8\cdot13=20\bmod21$. A word supported on $\{1,8\}$ is invariant by $\langle8\rangle$ but its difference by 20 is nonzero. Multiplying differences for all three is identically zero in characteristic two and therefore also kills the actual nonzero word of the $231^2$ anchor after all desired filtering. The correct operation is the full coset sum $1+[8]+[13]+[20]$, not the product of all three differences.

**A precise independent limitation:** when the odd part of the Galois group is noncyclic, every linear operator on arbitrary word data that must kill all nonsplit invariant words is zero. The sum of their subspaces is the entire group algebra, by the odd character proof in the strategy note. For example the quotient has dimension zero at conductors 63 and 711. This obstruction does not rule out a nonlinear method, a proper conductor projection, or a linear operation that additionally exploits constraints of the actual polynomial's words.

Replay the finite support checks and independent binary ranks with
    python3 Yamamura/Research/check_composite_translate_projection.py
