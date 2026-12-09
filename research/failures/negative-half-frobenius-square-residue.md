# A negative half-Frobenius character is not by itself a square-degree witness

Refs #1 (target/exploration), #202/#259, [half-Frobenius strategy](../strategies/fourth-band-half-frobenius.md).

False shortcut: if p≡13 mod16 and the unique linear root of U has D, v and C all nonsquare as in the strategy, then an odd square n can have n≡-(p+1)/2 modulo the shared root period M.

Counterexample: p=397, a=96, quadratic cofactor X²+362X+215, linear root order A=36 and quadratic root order B=157608. The three signs are negative, but n≡-199 mod M with M=157608 forces n≡2 mod3. No integer square satisfies this. The exact odd-prime test repairs the construction, as illustrated by p=733 where the smaller actual M works even though p²-1 does not. This is not a counterexample to Yamamura's conjecture or to existential selection across different primes.

Exact hosted replay: `node Yamamura/Research/check_fourth_band_half_frobenius.js` produced the p=397 control and 25 other CRT failures within the stated p<14000 scope. No Lean or repository verification run.
