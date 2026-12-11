# Neither actual cross index dominates the other away from the degree

Refs #1, #262, #275, #367 and [the monotone real trace cut](../strategies/monotone-real-trace-crosscuts.md).

At the actual strict-Q3 degree \(n=25\), with conductors 5 and 25 and constant shift 1, the ordinary complex divided-difference index is zero mod 101 but the new real one is 61 mod 101. At 599 the complex index is 527 but the real one is zero. Both primes exceed the degree, so the cyclotomic cross denominators are units.

Thus the claim that the prime support of either scalar index always contains the other's is false. These are comparisons between necessary collision filters and do not exhibit an actual odd/odd collision or refute Yamamura. It is still valid, and stronger, to intersect the two filters when both are available.

Replay: the Python checker in the linked strategy produces the two exact indices using companion characteristic polynomials and checks both reductions. The real index is independently obtained from an exact shift polynomial interpolation.
