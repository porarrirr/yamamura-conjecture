# Quartic phases can be identically blind at a whole inverse sector

For #1/#830. Rejected auxiliary claim: at a specified Frobenius,
the complete quartic inverse-ratio unit word determines the full
normalized rational discriminant sign.

At \(p\equiv-1\bmod n,\ p\equiv1\bmod4\), the inverse ratios
have the form \(x/x^p\) after normalization in \(\mathbb F_{p^2}\).
The exponent \(1-p\) is divisible by four, so every quartic phase
is one. Actual strict-Q3 \(n=25\) at 149 and 349 gives opposite
scalar signs with that same complete word. In the mixed sector
at \(n=441,\ p=7253\), invisible orders 3 and 9 contribute all
the negative scalar, despite the product of visible signs being
positive. Neither case is a counterexample to the conjecture.

Replay:

    python3 Yamamura/Research/check_nonsplit_scalar_observation.py

The companion strategy gives the exact minimal phase order and
the Kummer criterion for prescribed Frobenius. Raising precision
restores observation but does not give a negative actual scalar
for every prescribed degree.
