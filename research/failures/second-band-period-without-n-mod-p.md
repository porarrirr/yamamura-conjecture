# Second-band periodicity needs the factor n modulo p

Refs #1, #2, #51; see research/strategies/exponential-polynomial-shared-witness.md.

Rejected shortcut: for all odd n=1 mod4 with p not dividing n, preserving n modulo p-1 alone preserves the second-band discriminant character. The character is chi_p(n(2^n+1)/3), not merely chi_p((2^n+1)/3).

Exact counterexample: p=29 and n_t=5*85^t. Both t=12 and t=15 have n_t=5 mod28 and lie in leading band 2 (e=16 and 20 respectively). Euler residues for n_t(2^n_t+1)/3 are 28 and 1, respectively. The base 85=1 mod28 but is a nonsquare mod29. Thus the shortcut gives a false nonsquare certificate at t=15. This is not a counterexample to Yamamura's conjecture or to the odd-square version of the shortcut.

Repair: require n modulo p as well, or require the ratio of degrees to be a nonzero square modulo p. Replay: python3 Yamamura/Research/exponential_polynomial_shared_witness.py. Exact integer checks, no numerical logs. Lean not run.
