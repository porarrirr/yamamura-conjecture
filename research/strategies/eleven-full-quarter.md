# A full hard quarter at every 11-adic scale

For every e>=1, put q=11^e. For an odd root s with s^2=9 mod 120
and 11 not dividing s, one common witness at p=11 works throughout
2q<=s^2<5q. Bands two and three are from #350. In band four the
monic harmonic factor is X^3+5X^2+2X+4. In its quotient, X^120=1
and G_120=0; thus G_n has period 120, and the monic resultant is 6
at n=9 mod 120. All arithmetic is kernel-checked. The proof-producing
finite-radius method checks both components and then transfers the exact
period to every exponent; it does not recompute a huge exponent.

For m=2^floor(log2 q), choose dyadic base P=2m if 4q<=6m, and
P=4m otherwise. Then 8q<=6P and 7P<=20q. Hence the whole third
quarter for this P is contained in [2q,5q), not merely a subinterval.
All roots of that quarter with s=3 or 27 mod 30 and 11 not dividing s
have the witness. For e>=8 an explicit nonempty progression within the
quarter has roots s0+330j for 0<=j<=floor(sqrt(q)/200000). For
example, n=29373^2=862773129 is in band four at e=8, and k=29.

Fifth-band unit obstruction: H5's monic harmonic factor is
(X-4)^2(X^2+X+1). The repeated factor contributes a square. For a square
exponent n, the cube factor contributes 0 if 3 divides n and 1
otherwise. The exact normalized monic residue is therefore square.
This says nothing about higher valuations or normalized units when
the leading residue vanishes. Neither result is a universal witness.

## Reproduction

Exact reused sources by blob:

- `BandResultantCompression.lean`: `531f5d5269297903d7335b185c27612a94176405`
- `BandResultantIntegration.lean`: `f5f31efe640c6e61ff130d8dc7e9341030d7ae02`
- `PAdicBandReduction.lean`: `6eccea0f241193eee91dc8e907ffbff6c6d29dfc`
- `DiscriminantObstructions.lean`: `004f8374aa3d16bd959c2d72e75a3dd4b662a004`
- `BandElevenDyadicScales.lean`: `34cf1668ff1ddf05e9a2474b86e77a15737c51e7`
- `BandExecutableCertificate.lean`: `1c40efcd49ab50932b576a7f01bddd8cab8a17bc`
- `EuclideanResultant.lean`: `ad1dfce3e1592b54e62d7a4754f839802565dfed`

The first four are the exact #202/#106/#124 sources reused in #350;
BandElevenDyadicScales is from #350 at dfdb2016a51786162948a9c6a6e330cd8c11dc34.
The two executable certificates are from #347 at bd4c325408a6f0876948e1084d9bcbd2b2d7a5bd.

~~~sh
lake exe cache get Mathlib.Data.Nat.Sqrt Mathlib.Tactic
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/imports.json
python3 Yamamura/Research/check_eleven_full_quarter.py
~~~
