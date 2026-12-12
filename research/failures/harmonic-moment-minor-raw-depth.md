# Raw harmonic moment minors can overstate the minimum depth

For #1 and the companion harmonic-positive-moment-minors strategy.
Rejected claim: the valuation of every leading moment minor is the
sum of the corresponding number of lowest actual fibre depths, so
a vanishing scalar Gram trace implies no surviving inverse pair.

At \(n=3579^2,\ p=19,\ x=11\), use the size-three fibre
\(y^3=x\) and normalize \(A=19^5 F_n\). With true weights
\(W(y)=A(y)A(y^{-1})\), their depths are \(0,0,1\).
The first Toeplitz minor (the reciprocal Gram trace divided
by three) has depth one, not the minimum zero. The unique
least-term argument only holds at a strict depth gap and the
two endpoints of the determinant chain; at a tie, minimal
terms can cancel. The lower convex envelope still has slopes
\(0,0,1\). In the same fibre, a Hankel minor on the bare
reciprocal population also rises from depth zero to one.

Replay:

    python3 Yamamura/Research/check_harmonic_moment_minors.py --sizes 5

This rules out reading the raw minor list as the ordered spectrum,
not the use of vanishing minors as necessary support conditions
or of their lower convex envelope. It is not a counterexample
to discriminant nonsquareness.
