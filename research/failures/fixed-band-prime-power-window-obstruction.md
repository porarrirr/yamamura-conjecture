# Fixed-prime and simultaneous short prime-power windows cannot cover every degree

Ref #1 (target/exploration), #87, #68, #93, #103. The rejected auxiliary route is uniform coverage of all odd square n using fixed local primes and witnesses at a prime p satisfying |n-m p^e|=O(log n) for some 1<=m<=M (M fixed, e>=1 arbitrary). The [strategy](../strategies/all-band-prime-power-gap.md) gives a candidate stronger two-sided superlogarithmic gap simultaneously for all these bands, with D_n square at prescribed fixed primes. It is not a counterexample to Yamamura. It does not rule out degree-dependent primes away from these windows, unbounded multipliers, or global arguments.

Exact finite replay on Python 3.13.5 / SymPy 1.14.0:
```
python3 Yamamura/Research/check_all_band_power_gap.py 100 1000 10000
independent dyadic resultant controls 9
x=100 M=12 Y=360 initial=381 large=46 smooth=256 modulus_bits=6622 degree_bits=13254 offsets=720 zero_primes=[17, 19]
x=1000 M=12 Y=2933 initial=1368 large=254 smooth=781 modulus_bits=27635 degree_bits=55286 offsets=5866 zero_primes=[17, 19]
x=10000 M=12 Y=27835 initial=6199 large=1811 smooth=2120 modulus_bits=117214 degree_bits=234460 offsets=55670 zero_primes=[17, 19]
```
All 62,256 nonzero offset checks and three zero offset controls pass, with exact CRT and q-primary parts. These are three explicit constructions, not an exhaustive check of degrees up to the enormous bit lengths. The first-band constraints were checked exactly at 3,5,7,11; the dyadic third-band constraint was checked at all three constructed degrees. Nine separate small dyadic resultants provide finite controls for the determinant congruence. Analytic bounds and the Lean candidate are unverified formally. Lean/cache/tests/verifier NOT RUN. First formal goal: Yamamura.Research.AllBandPowerGap.excluded_of_bounded_primary_part; next run lake exe cache get; lake env lean Yamamura/Research/AllBandPowerGap.lean; python3 -m unittest discover -s tests; python3 scripts/verify.py.
