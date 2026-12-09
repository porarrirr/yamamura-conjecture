# Failure of universal singular exponent-one second-band coverage

Refs #1 (target, exploration), #151, #227; companion strategy [local-inertia-affine-clusters](../strategies/local-inertia-affine-clusters.md).

Exact rejected auxiliary claim: for every odd square n>1 in the third dyadic quarter there is a prime p>3 with 2p<n<3p and (-2)^n=1 mod p. This is the singular second-band (exponent one) prerequisite of Theorem B in the companion note.

Counterexample n=841=29^2, in [768,896). A singular p in that interval would have ord_p(-2)=29, since the order divides 29^2, is not 1, and is at most p-1<29^2. Hence p=1 mod 29. The only such prime in (841/3,841/2) is 349, and (-2)^29=325 mod 349, not 1. The standalone checker also exhausts the entire prime interval independently.

Replay: python3 Yamamura/Research/check_local_inertia_affine_clusters.py (Python 3.13.5, local standalone PASS). This refutes only the universal existence of a singular exponent-one second-band prime. Theorem B remains valid wherever its hypotheses hold; nonsingular primes, higher powers, and primes above n are not excluded. No counterexample to the conjecture is claimed. No graph change or formal verification.
