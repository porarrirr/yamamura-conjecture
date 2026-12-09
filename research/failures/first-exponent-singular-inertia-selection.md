# First-exponent singular inertia selection is not universal

Refs #1, target (exploration), and [structural inertia parity](../strategies/structural-inertia-cluster-parity.md).

Rejected auxiliary claim: for every hard-quarter odd square n, there exists an odd prime sqrt(n)<p<n with H_floor(n/p) squarefree and a geometric common root of H_floor(n/p) and G_n mod p. This would be necessary (but not sufficient) for the restricted singular-cluster route.

Counterexample n=49 (b=6). The entire prime interval is 11,13,17,19,23,29,31,37,41,43,47. The gcd of H_floor(49/p) with G_49 has degree zero for every one. H_m is squarefree except at p=13, where its derivative gcd has degree one. Exact modular gcd checks performed in Python 3.13.5/SymPy 1.14.0. Replay python3 Yamamura/Research/check_structural_inertia.py. This rules out the stated selection claim, not odd inertia at p=13 or at primes outside the interval, nor odd Frobenius, nor Yamamura's conjecture. No formal verification run.
