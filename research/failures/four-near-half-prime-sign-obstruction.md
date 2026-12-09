# Four near-half prime candidates can all fail in the hard dyadic quarter

Refs #1, #68, #142; see research/strategies/near-half-offset-character-independence.md.

Refuted auxiliary claim: for every odd square n=s² in the hard third dyadic quarter for which the four numbers p_k=(n-k)/2, k=11,15,27,35, are primes, at least one p_k has negative normalized discriminant unit character.

Counterexample: prime s=1346243, n=1812370215049. The four numbers p_k are respectively 906185107519, 906185107517, 906185107511, 906185107507, all prime, all in (n/3,n/2). With Q=2^40 one has 3Q/2<=n<7Q/4. Each Legendre symbol (3(2^(k+2)+1)/p_k)=+1. Thus each is locally square, not singular. Direct exact modular exponentiation certifies the signs (Euler criterion); primality is checked deterministically by SymPy below 2^64.

Replay: python3 Yamamura/Research/check_near_half_offset_characters.py. The scan stops at the first recorded hard-quarter all-positive example at or above root 10^6; root range 3..1346243. Local replay passed with Python 3.13.5/SymPy 1.14.0. No claim about other offsets, other bands or global squareclass; not a counterexample to the target.

This separates sign obstruction from the composite-candidate obstruction in #68. Under Schinzel H the general CRT construction in the strategy note yields infinite all-positive families for suitably chosen finite offset tuples, but the hypothesis is unproved and does not establish hard-quarter placement. Variable-offset methods remain possible. Lean and repository harness not run.
