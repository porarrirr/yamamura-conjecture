# Exact prime-harmonic density of the witness at 11

Refs #1 (exploration), #202 (actual resultant), #353/#355 (harmonic
orders and progressions), #371 (sixth/eighth singular orbit data),
#385 (tenth band), #392 (stripping a square prefactor). This is
an analysis of a **single** fixed witness prime. It neither proves
nor refutes the universal pointwise Yamamura claim.

Let q range over prime roots, and put n=q². Write H for the roots
whose squares are in the third dyadic quarter, and W for the roots
for which the true discriminant is nonsquare in ℚ₁₁. Then

    lim_(X→∞) [Σ_(q≤X, q∈H∩W) 1/q] / [Σ_(q≤X,q∈H) 1/q]
      = [ (log 2)/2 + log(7/6)/2 + log(8/7)/3
          + (409/819) log(9/8) + (161/324) log(10/9) ] / log 11
      = 0.241601075425990… .

Thus 11 alone certifies about **24.16% in prime-harmonic measure**
of the hard prime-square degrees. This is not an ordinary
unweighted prime density. In fact the unweighted count ratio does
not converge, though its liminf is positive and its limsup is
less than one.

## Exact local count

Use the monic part U_m of the harmonic polynomial in each band
m·11^e ≤ n < (m+1)·11^e. The valuation prefactor for n=q² is even.
By the resultant reduction of #202, the sign is the quadratic
character of Res(U_m,G_n) with G_n=(X^n−1)/(X−1). The factor X
and the nonzero coefficient raised to degree n−1 do not change it.
For the factor 1−X any occurrence of G_n(1)=q² has character +1.
For any other root x of fixed order T, its evaluation is
(x^(q²)−1)/(x−1) and vanishes exactly if T|q². Apart from the
finitely many primes dividing the orders or 11, all these
residues are nonzero. Thus character ±1 exactly distinguishes
a local square from a local nonsquare, not just a sufficient
filter. This also explains why singular orbits of #354, #371
and #385 do not change the prime-root asymptotic.

Factor U_m over F_11, using multiplicities, and let M be the
least common multiple of its root orders. For each reduced
residue r mod M evaluate the signs at n≡r². One field factor
contributes the quadratic character in the field containing
x, since quadratic character commutes with the field norm.
The exact census is:

| Band m | M | Square-unit residues | Nonsquare-unit residues |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 0 |
| 2 | 5 | 2 | 2 |
| 3 | 5 | 2 | 2 |
| 4 | 120 | 32 | 0 |
| 5 | 15 | 8 | 0 |
| 6 | 80,525 | 32,200 | 32,200 |
| 7 | 1,330 | 288 | 144 |
| 8 | 9,743,585 | 3,811,360 | 3,802,064 |
| 9 | 885,780 | 93,888 | 92,736 |
| 10 | 60 | 16 | 0 |

There are no zero rows in the census. The counts include
each multiplicity and the whole reduced residue group, not
only sampled primes. Notice that band 4 can give witnesses
for composite square roots but for every prime root outside
the finite exceptions its sign is positive.

### Independent exact replay

The C++ verifier first multiplies all displayed factors to check
the true U_m. For each quotient F_11[X]/f of cardinality Q it
checks a generator of order Q−1, factoring Q−1 by trial division
and testing all prime divisors. This proves the quotient is a
field: its Q−1 distinct powers are units exhausting the nonzero
elements. It independently computes the exact order of x,
then walks powers of a square generator to mark the squares.
To compute all signs, it walks powers of x by the companion
recurrence and looks up membership for x^j−1, checks 128
Euler-exponent controls per nonidentity factor with generic
binary exponentiation, then exhausts the reduced classes
0 ≤ r < M. In the large degree-seven field the square set is
just a 19,487,171-bit table. The field-size integers and the
exponent r² fit their chosen machine types.

~~~sh
g++ -O3 -std=c++17 Yamamura/Research/check_eleven_prime_root_density.cpp -o /tmp/yamamura-eleven-density
/tmp/yamamura-eleven-density
~~~

## From the finite signs to the asymptotic

In the coordinate t=log q, the hard dyadic window is periodic
with period L₂=(log 2)/2. Its fraction of a period is
log(7/6)/log 2. Band m at 11 has period L₁₁=(log 11)/2 and
fraction log((m+1)/m)/log 11. The ratio L₂/L₁₁ is irrational
by unique factorization. Hence the average of the intersection
indicator in t is the product of its two window fractions:
for a Fourier polynomial on the pair of phases, every
nonconstant exponential has bounded integral on [0,T];
approximate the interval rectangles above and below by
continuous functions and then Fourier polynomials. The same
product holds for the normalized integral with dt/t by
partial summation. Indeed a bounded indicator with
integral aT+o(T) gives a log T+o(log T) after weighting by
1/t. Initial intervals and endpoint assignments do not matter.

To transfer to prime roots in any fixed reduced progression
mod M, use the fixed-modulus prime number theorem for
arithmetic progressions. In a logarithmic cell
jδ ≤ t < (j+1)δ of fixed width δ>0, partial summation gives
the sum of 1/q in that progression as
δ/(φ(M) jδ) + o(1/j). Sandwich the two window indicators by
cells wholly contained in the intersection and cells meeting
it. The ambiguous cells lie within δ of one of a bounded
number of endpoints per period, and have total length
O(δ T) up to T. Their dt/t measure is O(δ log T)+O(1).
For each fixed δ the prime progression error sums to
o(log T). Let δ decrease to zero. This proves the desired
product of the two phase fractions and 1/φ(M) per reduced
residue, rigorously without assuming prime independence
across varying moduli. Summing the six nonzero band terms
and dividing by the hard-window fraction gives the stated
exact constant. The only analytic input about primes is
the fixed-modulus PNT in progressions (see the introduction of
[Bennett, Martin, O'Bryant and Rechnitzer, *Explicit bounds for primes in
arithmetic progressions*](https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf)).

## Why no unweighted limiting ratio

Choose an interval of a fixed positive length in the
coordinate t inside the hard dyadic window and band 2.
There are translates of such an interval arbitrarily far
out by the same irrational rotation; the interval lies
a fixed distance from both boundaries. The proportion of
witness primes in each such interval tends to 1/2 by PNT
in the fixed reduced progressions. Analogous intervals in
band 5 have proportion zero. If the ratio of unweighted
counts up to q≤X had limit L, subtracting the counts at
the two endpoints of a sequence of such intervals would
give the same L within each interval: the number of hard
primes in the interval is asymptotically a fixed positive
multiple of its endpoint divided by its logarithm, so the
two cumulative o(π(X)) errors vanish relative to that
interval count. This is a contradiction. Both the
witness and nonwitness sets have positive lower density
relative to the hard primes: the continuous irrational
rotation hits either chosen open rectangle with bounded
waiting time (a finite subcover by translates of an open
rectangle over the compact torus). Fixed-size interior
intervals in a bounded logarithmic distance preceding
each cutoff then give the lower bounds by the same PNT.

## Witness primes in every sufficiently large 11-adic scale

One quantitative corollary does not require averaging over e.
The interval of log n from log(2·11^e) to log(4·11^e) has length
log 2, exactly one hard-quarter period. Its hard portion has
total log-length log(7/6) and at most two components. Cutting
these at log(3·11^e), the boundary between bands 2 and 3, leaves
at most three subintervals. One has log-length at least
log(7/6)/3, hence root log-length at least log(7/6)/6.
In both bands the reduced classes q=2,3 mod 5 give the negative
unit (the order-five factor sees q²≡4 mod 5; any root 1
contributes q²). The fixed-ratio PNT in those two reduced
progressions then gives ≫11^(e/2)/e hard prime-square degrees
witnessed by 11 **at every sufficiently large scale e**, already
between n=2·11^e and n=4·11^e. The interval can depend on e; this
does not assert coverage of every hard quarter or degree.

## Limits

The finite arithmetic is independently executable; the analytic
argument and the census connection are mathematical proofs in
this note. Lean 4.36.0 now contains
`Yamamura.Research.ElevenPrimeRootDensity`: kernel-reduced exact
census rows, arithmetic confirming that square plus nonsquare
counts exhaust the displayed reduced-residue-group sizes, and
least-common-multiple controls for the factor-order data. The
finite-field sign enumeration, prime-harmonic measure asymptotic,
PNT transfer, and discriminant bridge remain unformalized. Local
verification: PASS exact C++ finite-field census; PASS 8
repository unit tests; `python3 scripts/verify.py --report
.lake/imports.json` passed (4196 build jobs plus kernel replay and audit). No Target or proof-graph
changes. Fixed-prime escape results such as #331 still apply;
neither the 24.16% measure nor the positive lower proportion
selects a witness for each remaining hard prime square.

## Lean verification status

`Yamamura.Research.ElevenPrimeRootDensity` now compiles under Lean 4.36 and is kernel-checked: the exact census covers the reduced-residue groups (`censusRows` phi arithmetic — square plus nonsquare unit counts equal `censusPhiRows`), band-four positivity, and factor-order lcm controls. Registered as graph node `eleven-prime-root-density-input`. The fixed-modulus PNT argument, irrational two-phase averaging, and the density connection remain unformalized.
