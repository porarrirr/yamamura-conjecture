# Structural inertia cancellation

Refs #1, #151, #143, #227 and [structural tame/affine route](../strategies/structural-tame-inertia-pairs.md). Candidate mathematical evidence, not formal.

False auxiliary claim: at p>n, one double root with critical value valuation one is sufficient for odd inertia without controlling other double roots. At n=25,p=31, gcd(F,F')=(X-2)(X-4) modulo p, and evaluations are 310 and 186 modulo p^2. Both pairs ramify; inertia is a product of two transpositions, even. Replay python3 Yamamura/Research/check_structural_tame_pairs.py (Python 3.13.5, SymPy 1.14.0; local script PASS, 4.14s/165224 KiB).

Second obstruction: at odd p<n<p^2, p not dividing odd n, with H_b squarefree and gcd(H_b,F')=1, each p-root cluster contributes the same affine inertia character, and the r reciprocal roots contribute that character if r is even. Since b+r is odd, the product is even. In particular first-band primes cannot provide odd inertia, and for odd square n their Frobenius sign is also even. See the proof in the strategy note. This does not exclude witnesses at singular smaller primes, or odd Frobenius in other bands, or odd inertia at p>n. No universal witness-existence claim.
