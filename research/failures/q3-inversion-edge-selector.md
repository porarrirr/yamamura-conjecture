# The prime 2n−1 does not universally detect strict Q3 squares

Refs #1, #64, #653, #667 and [the exact norm-one reduction](../strategies/q3-norm-one-chord-quotients.md).

Even when p=2n−1 is prime and above n, the actual rational
discriminant can be a square in Q_p. At n=3481=59² (strict Q3),
p=6961, the complete gcd of F_n with the nonidentity critical
polynomial is 1 modulo p. Its actual reciprocal-pair product
is 4698; the factor n changes the unit to 2349, whose Euler
character is +1. The independent full resultant agrees.
The same degree has the actual nonsquare normalized unit 3 at 19.
Thus this refutes only the proposed edge selector.

At tower degrees 3481·6961^(2b), b≥1, the constant-free
leading packet is instead 3414 mod6961, Euler character −1;
the identity residue is 4253 and contributes even multiplicity.
So this prime becomes a valid detector there. Neither behaviour
may be inferred from the other by keeping the constant term
incorrectly in the ramified leading reduction.

Replay: python3 Yamamura/Research/check_norm_one_chord_quotients.py.
