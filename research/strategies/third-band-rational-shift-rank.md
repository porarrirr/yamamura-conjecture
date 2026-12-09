# Third-band rational shift: ten independent squareclasses

Status: mathematical proof candidate; exact Python checks passed, elementary congruences Lean verified.
Scope: target / exploration; extends the shifted square method of #18, #27, #29 to third-band rational slope 7/4. Different from the concurrent second-band slope 3/2. No route selection.

Let F_n=1+sum_{j=1}^n X^j/j, G_n=sum_{j=0}^{n-1} X^j, D_n=disc(F_n).
For n odd with n=1 mod 4, D_n=n Res(G_n,F_n).
Let p>=5 be prime, p not in {11,13}, and 3p^E<=n<4p^E with E>=1.
Set A=p^E F_n. Its coefficients are p-integral and reduction is
H_3(X^(p^E)), H_3=X+X^2/2+X^3/3. This follows by inspecting the p^E multiples.
Consequently Res(G_n,A) mod p equals Res(G_n,H_3): in characteristic p,
H_3(X^(p^E))=H_3(X)^(p^E), and resultants are multiplicative, with
the resulting element of F_p fixed by Frobenius. No assumption p does not divide
n is needed; the identity handles multiplicities.

Put a,b roots of X^2+3X/2+3. Both nonzero and neither is 1 for the
allowed primes, since ab=3 and (a-1)(b-1)=11/2.
As n is odd, the resultant equals 3^(-(n-1)) G_n(a)G_n(b) modulo p:
the factor G_n(0)=1, and the resultant interchange sign is +1.
With S_0=2, S_1=-3, S_j=-3 S_(j-1)-12 S_(j-2) (the power sums of
2a,2b), define K_j=(2^j(3^j+1)-S_j)/11. This is an integer for positive
j: the quadratic X^2+3X+12 has 2 as a root modulo 11, hence
(2^j-(2a)^j)(2^j-(2b)^j) vanishes modulo 11.
The geometric-sum identity gives
G_n(a)G_n(b)=K_n/2^(n-1).
Thus if n is an odd square and K_n is not divisible by p,
D_n has p-adic squareclass represented by K_n: the factors n,
p^(-E(n-1)), 3^(-(n-1)), 2^(-(n-1)) are squares.
In particular (K_n/p)=-1 proves nonsquareness.

## Transfer theorem

Fix an odd c>=3 and let q=p^(8h), h>=1, q>4c-7.
Set s=7(q-1)/4+c and n=s^2. Then s is an odd integer:
q=1 mod 8, so (q-1)/4 is even. The inequalities
(7/4)q<s<2q give 3q^2<n<4q^2 (since c>=3).
Also q-1 is divisible by 4(p^2-1): factor
p^8-1=(p^2-1)(1+p^2+p^4+p^6), whose second factor is 0 mod 4,
and use p^8-1 | p^(8h)-1. Hence s=c mod (p^2-1), n=c^2 mod
(p^2-1). Both a,b lie in F_(p^2)^*, so their nth powers agree with
their c^2-th powers. The normalized resultant has nonzero nonsquare
unit whenever (K_(c^2)/p)=-1. Therefore every h satisfying the
displayed bound is certified, even when p|s.

For fixed p,c this family meets the previously difficult third
dyadic quarter infinitely often: log_2 n=16h log_2 p+log_2(49/16)+o(1).
Since p is an odd prime, log_2 p is irrational. The fractional
parts are equidistributed, also after the vanishing perturbation.
The interval [log_2(3/2),log_2(7/4)) has positive length.

## Independence certificate

Take c = 3,5,7,11,13,17,23,31,37,47, respectively with private primes
r = 13,71,25453,199,79,103,139,27901,6217,283.
Exact integer arithmetic verifies that each r is prime, has valuation
one in its own K_(c^2), and valuation zero in all nine others.
This diagonal valuation matrix proves F_2-linear independence of the
ten rational squareclasses. The associated multiquadratic extension
has degree 2^10. Chebotarev applied to its abelian Galois group shows
that the primes with at least one negative character have natural
relative prime density 1-2^(-10)=1023/1024. Discarding the finite set
of ramified primes and 2,3,11,13 does not change the density.
Every remaining prime in this set certifies at least one full tower
above (for all h>=1 because q>=5^8>4*47-7). This is a density of
primes admitting a tower, NOT a density of certified degrees or
coverage of every odd square.

## Reproduction / handoff

Run python3 Yamamura/Research/third_band_rank.py.
Exact checks in the working environment: ten private primes and 90
off-diagonal valuations; 2325 direct quadratic-algebra norm checks;
31 full normalized multiplication determinants, including 5 with
p|n; 930 tower band/congruence/norm checks. All passed.
Lean/lake/elan unavailable; standard harness NOT RUN.
`ThirdBandRationalShift.lean` now kernel-checks only the elementary
congruence ingredients, not the discriminant transfer theorem.
Next: lake exe cache get; lake env lean Yamamura/Research/ThirdBandRationalShift.lean;
python3 -m unittest discover -s tests; python3 scripts/verify.py.
First unresolved mathematical formalization goal: the normalized
resultant identity in characteristic p, including multiplicities;
then the quadratic norm identity and the Chebotarev application.
Pointwise witness selection for an arbitrary odd square remains open.
