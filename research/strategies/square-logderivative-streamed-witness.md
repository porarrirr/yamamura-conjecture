# Sublinear modular discovery and streamed full verification at square degrees

Refs #1 (scope comments 7575107358 and 7575196798), #504/#507/#509/#518/#520/#521.
Mathematical research, exploration outside the selected route. This is a
candidate-generation and exact verification pipeline, not an assertion that
a candidate exists for every degree. The generator does not require forming
the huge exact integer norm used in #518.

## 1. Square-block logarithmic derivative

Suppose n=s² and d|s. Work over Z/MZ, where every prime dividing M is >n
(e.g. a CRT product of candidate primes; prime powers also work for the
harmonic coefficients). Fold the *original* F_n modulo X^d−1. For
r=1,...,d, the coefficient from the harmonic tail is
```
 S_r = sum_(0 <= j < n/d) 1/(r+d*j).
```
Form the monic degree-s polynomial
```
 H(T) = product_(0 <= j < s) (T+d*j).
```
Since n/d=s*(s/d), break the progression into s/d blocks of length s:
```
 S_r = sum_(0 <= k < s/d) H'(r+d*s*k) / H(r+d*s*k).
```
There are exactly s evaluation points across all r,k. All arguments
r+d*s*k+d*j are in [1,n], so every denominator is a unit, even
over a composite CRT modulus. The rule is the logarithmic derivative of
a product (the Lean theorem is stated over a commutative ring with unit
hypotheses). Add the separate constant 1 in the r=d bucket.

Balanced product and multipoint remainder trees use
O(Mul(s) log s) ring operations, where Mul(s) is the cost of
degree-s polynomial multiplication, plus O(s) ring operations and
one modular inversion for all reciprocals via prefix/suffix products.
Thus the cost is quasi-linear in sqrt(n) when using fast polynomial
arithmetic, rather than taking n inverses. This is a ring-operation
bound; the bit length of M matters in CRT batches. d must divide s
for this exact tail-free choice. The other supported
case is s|d|n: take one block of size B=n/d over each bucket,
with d evaluation points. This retains the same identity and
is quasi-linear in B+d, useful for small multiples of s.

For d=189 the checker computes the modular characteristic norm with
the relative cubic contraction 189→63 followed by the two CRT axes
29=(2,1) and 10=(1,3) in (Z/9)^* × (Z/7)^*. Their six-term subgroup
products cover all 36 conjugates in the field of conductor 63.
All reductions are by monic polynomials, so this calculation also
works over a composite CRT product. A factor of gcd(modular norm,M)
is only an *isolated* conductor candidate, not a discriminant witness.

For any d|s with p=1 mod d, the separate split-cohort filter instead
computes gcd(F_n mod (X^d−1), 1+X+...+X^(d−1)) directly over F_p.
For d=s it searches more stationary roots at a given prime than
the order-189 screen, while still using only sqrt(n) block points.
A positive mask concerns this subgroup; it must be checked against
all other conductors. The same harmonic fold modulo p² checks
a supplied subgroup root sublinearly: replace its residue z
by z^p mod p² to obtain a genuine root of X^d−1 in that ring,
then evaluate the folded polynomial. Both #518 depth digits
were reproduced this way, independently of the streamed Horner lift.

## 2. Complete stationary census at a supplied prime

Let n=3^a*7^b and p>n, with p=1 mod 3 and p=1,2,4 mod 7.
Use base Q=p if p=1 mod 7, Q=p³ otherwise. Thus Q=1 mod 21.
Set L=gcd(n,Q−1) and take a primitive L-th root w in F_Q.
For each f|n/L the irreducible factors over F_Q are exactly
```
 X^f - y, y=w^i,
 i not divisible by q for each prime q|f.
```
Omit y=1 for f=1 to remove the forbidden identity root.
To see completeness, for any root of order e|n, the odd-prime LTE
formula gives its residue degree over F_Q as
```
 ord_e(Q) = product_(q=3,7) q^max(0,v_q(e)-v_q(Q-1)).
```
Raising to that power gives a root y of order dividing L with
the full q-part of L whenever q|f. Conversely, such a y forces the
order of every root of X^f−y to have the indicated extra q-parts:
if q|f, the q-part of ord(y) is nonzero and full, so that of the
order of the root is v_q(ord(y))+v_q(f); otherwise the q-part
is unchanged. Hence all roots of the binomial have residue degree f,
proving irreducibility. Each binomial's labels are recovered
uniquely this way. The implementation checks that eligible degrees
sum to n−1, independently of any harmonic coefficients.

For X^f=y, the r=0 column, multiplied by f, is exactly
f + sum_(1<=j<=n/f) y^j/j. In particular one can test this first
at degree n/f, not n. For r>0 only the denominators r+f*j
are needed. Fold by L and use a radix-3/7 DFT while many
labels survive, then Horner evaluation on the remaining labels.
A binomial divides the reduction of F_n iff all its columns vanish.
Batched inversions over blocks of size 8192 never store an
n-entry table: the production census stores O(L+8192) words
plus at most 4096 retained output entries; its base cap is explicit.
It still counts all geometric stationary roots above that depth cap.

If a surviving binomial has degree f, lift its coefficients to
the corresponding unramified ring modulo p² and fold the original
F_n by that lifted binomial. The candidate root reduces to a
stationary root, and therefore choosing a different lift changes
its F_n value by a multiple of p². Since the residue binomial is
irreducible, a nonzero normalized column at mod p² proves
depth exactly one at all its conjugates. The cubic-base code
groups binomials into p-Frobenius orbits, so only one depth
calculation per rational orbit is needed. p² arithmetic uses two
base-p digits, also for p>2^32. If all stationary roots have
depth one, their count is the exact discriminant valuation:
F'_n=G_n is monic, n is a p-unit, and the other critical
values have valuation zero. The code makes no parity claim
for unresolved deeper roots or depth above its explicit cap.

### Independent fast geometric census, including cubic base

For fixed f and r, all n/f denominators in the column form
a grid of width L and progression step fL. Let
`m=n/(fL)`. Choose B_f|m close to sqrt(n/f), by minimizing
B_f+(n/f)/B_f over the divisors of m. Evaluate the same
logarithmic-derivative construction at (n/f)/B_f grid
points, reusing the degree-B_f block polynomial across the
rows of that f. Relative f with q|f can be restricted to
labels of full q-part first, by dividing their mask by
its gcd with X^(L/q)−1.

Although the conceptual binomial labels for Q=p³ live
in the cubic base, every column and the initial mask have
coefficients in F_p. Compute their gcd over F_p: the same
monic polynomial remains the gcd after extension to F_Q,
by the Bézout identity. Thus the *fast* geometric census
doesn't build a cubic finite field at all. This is an
independent implementation of the C++ streaming verifier,
not its wrapper. If only one row per relative f is needed,
the cost is soft-O(sqrt(n)+L τ(n/L)) field operations:
a divisor of m within a factor seven of sqrt(n/f)
exists by a prime-factor ladder when m is large
enough, and otherwise take B_f=m. Sum sqrt(n/f) over
the {3,7}-smooth f by geometric series. Later rows
are evaluated only when a mask survives, so that
one-row cost is **not** asserted for every input.

## 3. A new above-degree witness at n=26,040,609

Take n=5103²=26,040,609 in strict Q3 with k=24. The
split screen on d=7*5103=35,721 finds the prime
p=62,797,519 and one stationary root in that subgroup.
This is the 113th eligible prime p>n with p=1 mod d in
the screened interval ending there. The complete check is:

| quantity | value |
|---|---:|
| gcd(n,p−1) | 107,163 |
| unique geometric stationary root | 32,052,675 |
| root's exact order | 35,721 |
| full mask rows | 6 |
| F_n(root lift)/p mod p | 39,281,944 |

The prime-base geometric mask consists solely of the
monic linear polynomial X+30,744,844, for relative f=1.
The remaining f|243 have empty masks. C++ confirms the
same census and p² digit, while the logarithmic-derivative
tool confirms the p² digit independently with the actual
order-35,721 subgroup. Thus v_p(disc F_n)=1 exactly.
This is an above-degree witness from a **different
conductor**, not the still-unlocated conductor-189 mark
of #504 at this degree.

Fast reproducible certificate:
```
python3 Yamamura/Research/check_189_square_logderivative.py --witness-26040609
/tmp/ym-stream 26040609 62797519
```

## 4. Replays and boundaries

```
g++ -O3 -std=c++20 -Wall -Wextra -Werror Yamamura/Research/check_streamed_37_stationary.cpp -o /tmp/ym-stream
/tmp/ym-stream
python3 Yamamura/Research/check_streamed_37_stationary_small.py /tmp/ym-stream
python3 Yamamura/Research/check_189_square_logderivative.py
```

The Python fast census also checks 60 independent small direct GCDs.
The C++ controls independently compare 311 direct binomial masks,
DFT vs Horner, and p² operations against 128-bit double-and-add.
The small SymPy replay checks 150 direct polynomial gcds
(98 cubic-base cases and 5 positive masks), and 4 direct integer
resultant valuations. A synthetic relative cubic-binomial
fixture exercises nonzero/zero p² remainder in the actual
unramified cubic base (it is not an actual new harmonic witness).
Both stages independently recover the two #518 witness candidates,
and the full streamed verifier checks their odd total valuations.
The full exponent arithmetic, field/valuation bridge and numeric
runs are not Lean theorems; Lean verifies the stated ring and
field identities and the radix mass identity.

The larger #504 benchmark degrees are 26040609 and 234365481.
The pipeline accepts both cubic and linear base inputs there,
including a prime above 2^32. A negative result for a fixed p
does not rule out other primes. The separate split cohorts are
only searches over explicitly reported prime ranges and
subgroups. The continuing obstacle is producing a prime that
must pass the full noncancellation test for each residual degree.


### Representative benchmarks

The full streamed census was run on both larger degrees in
both supported base fields. The reported peak RSS is a measured
upper figure from child-process accounting on the local runner
(8,576 KiB for all four); wall time depends on the machine.

| n | p | base degree | L | rows | wall s | stationary |
|---:|---:|---:|---:|---:|---:|---:|
| 26,040,609 | 26,043,067 | 1 | 189 | 20 | 1.58 | 0 |
| 26,040,609 | 4,294,969,249 | 3 | 63 | 22 | 1.36 | 0 |
| 234,365,481 | 234,365,671 | 1 | 189 | 24 | 13.65 | 0 |
| 234,365,481 | 4,294,969,249 | 3 | 63 | 26 | 15.68 | 0 |

The two CRT norm screens using the same p pairs took about
0.094 s and 0.473 s, respectively (python-flint 0.9.0).
They correctly returned no order-189 candidate. These are
demonstrations of the algorithm at the actual target sizes,
not proof about primes outside the tested inputs.

The independent fast geometric census on the same four
benchmark inputs returned identical zero counts, with the
same row counts, in measured wall times 0.21 s, 0.256 s,
1.048 s and 0.755 s respectively. Timings are local and
vary with concurrent load; the C++ uses lower bounded
memory, and independently evaluates full p² digits.

## 5. The third concrete #504 degree: a band-2 transfer

The same projective problem at n=234,365,481=15309²
can be settled without locating an above-degree prime.
Use p=103,418,533, one of #518's above-degree primes for
the **smaller** degree 1,750,329. Here 2p≤n<3p and
p²>n, so the normal integral leading reduction is
```
 p F_n(X) = X^p + (1/2) X^(2p)
          = (1/2) [ X (X+2) ]^p    in F_p[X].
```
Indeed precisely the denominators p and 2p survive
after scaling. Let G_n = F'_n = (X^n−1)/(X−1).
Since n is an odd square, the discriminant prefactor n
is a square, the sign is positive, and the scalar
p^(n−1) used in normalizing the resultant is a square.
Taking the resultant with monic G_n, its X factor has
norm one, 1/2 is raised to even degree n−1, and the p-th
power does not change the quadratic class. The remaining
local class is G_n(−2). Explicitly:
```
 (-2)^n mod p = 85,193,674,
 G_n(-2) mod p = 75,020,642,
 75,020,642^((p-1)/2) mod p = 103,418,532 = -1 mod p.
```
It is therefore a nonsquare unit after a square
normalization. This is an exact witness for the third
degree, **below** its degree. It neither identifies the
conductor-189 mark nor forces any above-degree witness at
this n. Concurrent #523 independently gives a different
below-degree certificate at p=18,584,749; the band-2
witness here uses a different prime and a simple
geometric-series evaluation. All three concrete Q3
degree controls in #504
now have independent certificates of nonsquareness,
but they do not cover arbitrary degrees.

Replay `python3 Yamamura/Research/check_189_square_logderivative.py --band-two-transfer`.
The accompanying Lean arithmetic checks the prime via
a Lucas certificate, exact band and Q3 inequalities,
the modular powers, non-squareness of the residue, and
the generic band-two resultant identity after leading
reduction.
`SingletonCriticalResultant.lean` separately proves the
prime and prime-square divisibility bridge conditional
on the supplied linear lift and unit complementary
resultant; the large numerical masks remain checked by the
independent exact programs, not asserted as Lean axioms.

As a corollary, the same below-degree prime verifies
every n*p^(2j), j≥0: the leading exponent becomes
1+2j while its leading digit remains 2, and the residue
of the degree modulo p−1 stays unchanged. Infinitely many
of these square degrees are in strict Q3 by irrationality
of log_2(p). This gives no uniform selector on the Q3 class.

One fully exhausted upper-degree subgroup screen at this
n tested the 973 p=1 mod 15309 primes in
(234365481,400000000]; none had a stationary nonidentity
root in that subgroup. That negative screen is not the
basis of the positive band-2 certificate.

## Lean verification status

Three modules compile under Lean 4.36 and are kernel-checked: `Yamamura.Research.StreamedStationaryIdentities` (composite-ring scale rows, binomial folding, batch inverse steps, corrected inverse identities), `Yamamura.Research.SingletonCriticalResultant` (factor resultant bridge, prime and prime-square divisibility criteria), and `Yamamura.Research.BandTwoTransfer234365481` (Lucas-certified primality of `103418533`, band arithmetic, base power and Euler non-square power checks for the `15309²` transfer). Registered as graph nodes `streamed-stationary-identities-input`, `singleton-critical-resultant-input`, `band-two-transfer-input`. The large computational census, square-block folding at scale, and pointwise witness selection remain unformalized.
