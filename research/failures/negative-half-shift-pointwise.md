# Failure of pointwise negative-half-shift band admissibility

Refs #1 (target/exploration), negative-half-shift strategy in this branch. Exact auxiliary claim rejected: for every odd square n>1 one of the primitive negative-character primes constructed from squarefree r>1 dividing the prime-to-3 radical of 2n+1, or r=9d with d dividing that radical and 9|2n+1, belongs to the second band 2p^e<=n<3p^e.

Take n=121. Then 2n+1=243=3^5. The only allowed r is 9. Phi_9(-2)=57=3*19; p=3 has order 1 and p=19 has order 9, and U_121 is a nonzero nonsquare modulo 19. But 3*19=57<121<722=2*19^2, so no e>=1 works. Reproduce with python3 Yamamura/Research/check_negative_half_shift.py.

This refutes the stated restricted route, not Yamamura's conjecture, nor all order indices dividing 243. #186 independently gives p=43 in band two for n=121. Remaining goal: an admissibility theorem combining different order families or an alternative full-discriminant argument.