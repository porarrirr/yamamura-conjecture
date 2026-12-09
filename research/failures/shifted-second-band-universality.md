# Shifted second-band pools are not universal

Refs #1 (target, exploration), research/strategies/shifted-divisor-second-band.md, #177.

Refuted auxiliary claim: every odd square n>1 admits a nonsingular second-band witness from at least one of the six new shifted-divisor sign classes or the relaxed #177 plus-one class. In fact at n=25 no nonsingular second-band witness of any kind exists for p>=5.

Proof: 2p^e<=25<3p^e forces e=1 (p>=5), and the only prime in (25/3,25/2] is 11. Since 2^25=-1 mod11, C=(2^25+1)/3=0 mod11. The normalized resultant is zero mod11; there is no negative Legendre sign. This does not decide the higher valuation or unit of that resultant and is not a counterexample to Yamamura. n=25 is in the hard dyadic quarter [24,28).

Reproduce: python3 Yamamura/Research/check_shifted_divisor_band.py 1001 301 (exact Python 3.13.5, SymPy 1.14.0; local replay passed). The scan finds 254 of 500 roots in the combined classes and explicitly asserts n=25 is absent. The proof above is independent of the program.

Remaining: admissible prime existence for every degree requires a different idea, e.g. singular second-band valuations, other bands, or a global squareclass argument. No route selection or graph edit.
