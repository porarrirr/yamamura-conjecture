# Pointwise obstruction to plus-one primitive witnesses

Refs #1 / target / exploration. This is a refutation of a restricted auxiliary witness assertion, not Yamamura's conjecture.

False assertion: for every odd square n>1 in the third dyadic quarter there exist a nontrivial squarefree divisor r of (n+1)/2, a prime p of exact order ord_p(2)=2r with p=3 mod 8, and e>=1 with 2p^e<=n<3p^e.

If (n+1)/2 is prime, the sole possible r is (n+1)/2. Fermat's theorem forces 2r|p-1, hence p>=2r+1=n+2. No positive exponent can satisfy 2p^e<=n. Explicit third-quarter examples n=25 (r=13) and n=841 (r=421), both primes by trial division. Both degrees have other witnesses, so this says nothing against the target. No infinitude of prime values of (s^2+1)/2 is claimed.

Reproduce: `python3 Yamamura/Research/check_plus_one_cyclotomic_band.py`. The criterion is still valid whenever admissibility holds, and provides arbitrarily many simultaneous witnesses on infinite square-degree families. See `research/strategies/plus-one-primitive-cyclotomic-band.md`.
