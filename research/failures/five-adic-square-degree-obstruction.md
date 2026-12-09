# No 5-adic witness for odd square degrees

Refs #1, target node. Candidate mathematical obstruction (Lean not run).

Rejected auxiliary claim: some odd square n>1 has disc(F_n) nonsquare in Q_5, possibly via higher precision in a singular normalized resultant.

The exact 5-adic classification in [the strategy note](../strategies/exact-five-adic-squareclass.md) gives even valuation and square unit residue for every odd square n: v_5(n) is even, the prime-to-5 part d is a square, and the unit is d, d^2, or 4d^2. The odd-prime local square criterion proves the obstruction for all such n, including singular leading digit 4. This is not a refutation of the target. For nonsquare n, the same classification gives a useful witness whenever v_5(n) is odd, or the leading digit is at most 3 and d is a nonresidue mod 5.

Replay `python3 Yamamura/Research/five_adic_squareclass.py`: 11 direct rational discriminants, 30 independent mod-5^8 determinants, and a formula sweep of 499 odd squares <= 10^6 all agree. The formula sweep is not an independent exact-discriminant computation. Lean and standard verification not run (toolchain unavailable).

Next: exclude this branch of local searches for square degrees; pursue adaptive primes other than 3 and 5 or global square-class arguments. No graph state change: target remains open.