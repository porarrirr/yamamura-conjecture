# Parity-boundary nonsingularity shortcut is false

Refs #1, #202, concurrent #240, and ../strategies/square-exponent-trace-boundary.md.

Exact rejected claim: for a nonsingular-or-singular odd-square leading-band instance, coprimality of the odd-multiplicity trace boundary E with the centered geometric sum K_s suffices to certify a nonzero normalized resultant. It does not: an even-multiplicity common factor may vanish before parity extraction.

At n=12321=111^2 in b=6, p=37, e=2, m=9, both t+1 and t-2 are singular in TU with multiplicity two. The full gcd(TU,K_s) has degree four while gcd(E,K_s)=1 and Res(E,K_s)=23 mod 37 (nonresidue). Direct Res(h,G_n)=0 mod 37. The reduced sign therefore cannot be used as the nonsingular band criterion. This does not refute a separate implication from that sign to true nonsquareness by some other argument, or establish the true local class; exact singular factors must be retained. At n=625, p=11, e=2, m=5, E=1 even though the true leading residue is zero.

Replay: python3 Yamamura/Research/check_square_exponent_trace_boundary.py (Python 3.13.5, SymPy 1.14.0). Local replay passed; Lean and repository verifier not run. This is a restricted auxiliary failure, not a counterexample to Yamamura. No proof graph edits.
