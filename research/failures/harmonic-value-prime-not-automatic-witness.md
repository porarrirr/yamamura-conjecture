# Harmonic numerator prime does not automatically witness discriminant nonsquareness

Refs #1 (target/exploration), #227, #151. Exact refutation of the auxiliary implication: for odd square n in the hard third dyadic quarter and p>n prime dividing L_n F_n(1), the actual discriminant is necessarily nonsquare in Q_p. The implication is FALSE; the existence of some filtered harmonic witness is not refuted.

Let L_n=lcm(1,...,n), A=L_n(1+sum_{k=1}^n 1/k), P=Res(G_n,L_n F_n), and G_n=1+X+...+X^(n-1). For odd square n, D_n=n L_n^(-(n-1))P, so [D_n]=[P] in every local field. For p>n the denominators are units. If p divides A then 1 is a root of F_n mod p, but F_n'(1)=n is a unit, hence this root is simple. It does not force a common root with G_n.

Exact counterexamples and positive control (Euler signs of nonzero P mod p):

| n | p | P mod p | sign |
| --- | --- | --- | --- |
| 49 | 1427 | 382 | +1 |
| 25 | 2125327 | 838592 | +1 |
| 25 | 73 | 33 | -1 |

Both degrees satisfy b=6. Each p is prime by exhaustive trial division up to sqrt(p); each divides A, with p>n. The first two rows are genuine local squares by the odd-prime unit criterion; they are not counterexamples to Yamamura. The last row confirms that harmonic primes may still be useful if an independent negative character is available. This refutes only automatic transfer from a divisor of A, not the weaker existential harmonic-pool claim.

Replay: python3 Yamamura/Research/check_power_band_singular_uniform.py --limit 1201 --max-m 9. Uses exact modular polynomial resultants and Euler tests, Python 3.13.5/SymPy 1.14.0, PASS. Lean and fresh-checkout repository tests/verifier NOT RUN. For a future proof, an additional argument forcing the negative character (or an actual odd valuation) at at least one harmonic prime is necessary.
