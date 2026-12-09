# Full harmonic-modulus Jacobi signs do not give pointwise coverage at a=±1

Refs #1 (target/exploration), companion strategy harmonic-value-jacobi-witness.md.

The sufficient assertion "for every hard-quarter odd square n, one of the two full positive moduli G_n(1), G_n(-1) has negative Jacobi symbol of the integral critical resultant P" is false.

At n=841=29², b=6, both moduli are odd, coprime to L=lcm(1,...,841), and give Jacobi(P,G_n(1))=+1 and Jacobi(P,G_n(-1))=+1. The moduli have 368 and 366 digits, respectively. Exact replay: python3 Yamamura/Research/check_harmonic_value_jacobi.py (Python 3.13.5, SymPy 1.14.0). The same degree is certified at a=3 by a negative Jacobi symbol modulo the odd part of G_n(3) stripped of 729. All computations use the divided-difference resultant congruence, with unit-leading Euclidean steps.

This refutes only the two full-modulus sign test, not the existence of a negative-character prime factor of either modulus. A positive Jacobi symbol can hide an even number of negative prime characters: n=25 has positive symbol modulo G_25(1)/3 but explicit negative primes 73 and 277. No inference that the discriminant is a square follows. No Lean verification claimed.
