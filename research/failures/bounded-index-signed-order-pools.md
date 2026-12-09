# Bounded-index signed-order pools cannot cover all hard-quarter squares

Refs #1, #52, #142, #151, #202, #212, #215, #219, #225. See [proof and exact hypotheses](../strategies/bounded-index-signed-order-obstruction.md).

Rejected auxiliary claim: for some finite shift set C and fixed K, every sufficiently large odd square n in the hard dyadic quarter admits a local nonsquare witness p with d=(n+c)/k integral for c in C, 1<=k<=K and d dividing p^f-1, p^f or p^f+1 for some f>=1 with p^f<=n.

Obstruction: polynomial prime divisors and CRT force all eligible p into a finite set S. Simultaneous band-one / dyadic-third-quarter blocks make every prime in S and 2 genuine local squares; intersect with the progression. This is not a counterexample to Yamamura. It does not exclude growing complementary indices, other order relations, higher residue degrees with p^f>n, primes greater than n, or different singular valuation arguments.

Replay: python3 Yamamura/Research/check_bounded_index_order.py (Python 3.13.5, exact CRT and hard-block arithmetic controls passed locally; fresh checkout unavailable). Lean and standard verification not run. Candidate proof, not kernel checked.
