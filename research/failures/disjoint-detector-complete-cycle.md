# Complete-cycle CRT counts cannot prove pointwise selection

Refs #1 (target exploration), #581 and
[disjoint adaptive orders](../strategies/disjoint-short-detectors.md).

For a fixed set of \(r\) adaptive Gaussian Band-2 probes with pairwise
coprime odd orders \(M_i>1\), the specific negative unit-sign
criterion misses a proportion \((1+1/D_i)/2\ge1/2\) in the full
\(i\)-th period, where \(D_i=\operatorname{ceilRoot}(2,M_i)\).
CRT therefore gives *at least* \(2^{-r}\prod_i M_i\) missed classes
per complete product cycle. Discarding ramified root parameters from
the criterion cannot decrease this number. Any window long enough
to contain a complete cycle contains some roots missed by these
particular probes. These misses are not asserted to have square
discriminant or even to miss other probes.

One might instead increase \(r\) to make the heuristic expected
number \(H2^{-r}\) less than one. But that requires \(2^r>H\),
in which case the period product is at least \(3^r>H\).
The complete-cycle estimate and its incomplete-cycle error
therefore do not prove the desired empty exception set in that
regime. This rules out that inference, not a direct distribution
estimate for the short incomplete cycle or a pointwise
degree-adaptive selector on the remaining residues.
