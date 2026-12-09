# Fixed finite local square-class tests cannot cover all degrees

Refs #1, #2, #7; target node, exploratory evidence, no graph status change. Exact rejected auxiliary claim: there is a finite set S of rational primes such that for every odd square n>1, D_n=disc(F_n) is nonsquare in at least one Q_p with p in S or in R. The stronger full-precision version of the claim fails, not merely a particular modular computation.

The proof candidate in [dyadic-discriminant-mod8.md](../strategies/dyadic-discriminant-mod8.md) uses simultaneous approximation of log(2)/log(p) for the odd primes in S to align their largest powers with a=2^k, then selects an odd square n between 3a/2 and 7a/4. Every odd-prime normalized resultant is 1 mod p because the reduced polynomial is a monomial. The exact 2-adic resultant formula gives 1 mod 8. Real positivity follows by pairing complex conjugate roots. Hence infinitely many such n are local squares at all the fixed places, without implying they are rational squares.

Reproduce the dyadic identity checks with `python3 Yamamura/Research/dyadic_discriminant_mod8.py` (97 checks, Python 3.13.5). The simultaneous approximation argument is mathematical, not a finite numerical test. Lean verification and independent review remain outstanding. Adaptive prime witnesses with a bound depending on n, or global arithmetic methods, remain possible.
