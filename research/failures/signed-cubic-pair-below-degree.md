# Signed cubic collision exclusion fails below degree

Refs #1 (target), #465. The proposed auxiliary statement was: when the
actual harmonic pushforward to a cubic conductor subfield has exactly two
odd places above the same split prime, their product of ratio characters
is positive, at least for a dyadic contrast that is nonzero. This would
have turned the Hilbert reciprocity cut into rational odd support.

At the actual third-quartile odd square n=(31·951427)^2 and p=311,
the two conductor-31 roots are in distinct cubic labels and both have
depth one. The two ratio characters are opposite for contrast beta_0,
whose dyadic contrast is 1; all other conductors have no singular roots.
Thus the rational valuation is even while the signed column is negative.
Fixing the first two base-311 digits gives infinitely many such
actual Q3 degrees by PNT in a fixed progression.

See [the proof and interval construction](../strategies/dyadic-class-field-cut.md).
Replay: python3 Yamamura/Research/check_dyadic_class_field_cut.py.
The counterexample is below degree. It neither refutes the Yamamura
conjecture nor rules out a signed pair restriction for p>n.
