# Exact rectangular DFT for split stationary companions at prime squares

Scope: #1, comment 7648855166. Dependencies #743 (one located
953² witness), #745 (second witness existence independently of this
locator), #748 (complementary nonlifted sector). This is a locator,
not a proof that an admissible prime exists at a prescribed degree.

Let q,p be primes, n=q², and p=1 mod n. Choose r of order n and put
w=r^q. For the harmonic polynomial write f_0=1+1/n and f_j=1/j
for 0<j<n after reduction modulo X^n-1. All operations are in F_p.
For i=a+qb,j=c+qd the identity
i*j=a*c+q*(a*d+b*c)+q²*b*d yields
`F_n(r^(a+qb)) = sum_c (r^(a*c) sum_d f_(c+qd) w^(a*d)) w^(b*c)`.
Each stage is q transforms of length q, plus twists. The first stage
can store outputs in the same q×q table, since different c use
disjoint cells; the second consumes one contiguous slice at a time.

For h=1/2 in Z/q, use
`w^(i*j)=w^(h*i²) w^(h*j²) w^(-h*(i-j)²)`.
One cyclic polynomial multiplication thus computes a length-q DFT,
using the fixed chirp in every row in both stages. The code computes
exact ordinary FLINT modular convolutions, then folds once at degree
q. This costs O(q M(q)+q²) field operations with M(q) multiplication
cost and uses q²+O(q) stored coefficients (plus the multiplication
workspace). No floating-point roots or approximate classification.
Rows in each pass are independent. If compiled with `-fopenmp`,
use `OMP_NUM_THREADS=6` for thread-private polynomial scratch and
a reduced checksum with the same arithmetic. On the q=7307
control p=16,551,597,191 the serial and parallel root sets agree
(empty); wall time on the test machine was about 25 s and 8 s,
respectively.
The sum of all outputs is independently checked against n f_0=n+1.

Every nontrivial stationary point occurs in the output exactly once,
because `F'_n=(X^n-1)/(X-1)` and p>n. Zero outputs are contacts, not by
themselves odd depths. The same factorization holds modulo p² or p^k, using the unique
lifted primitive n-th root. The optional fourth argument 2 runs it
modulo p² when p² fits the machine-word cap. Each inverse a^-1 starts
at v modulo p and lifts as v(2-av), since
a v (2-av)=1-(av-1)^2. Thus all depth-one digits are computed together;
digits zero remain unresolved at this cap. For a single contact, a
nonzero second digit gives exact full depth one.
For several contacts, all factors' depths must be added (and even
local parity does not decide the normalized unit). The q953 p=9082091
control recovers exactly root 6048412 and exact second digit 3292148
by both lifted DFT and a separate Horner lift. At q7307, p=5446009399, the first positive
fully split prime above degree, the complete transform reports no
contact, so this prime cannot supply the companion. The finite null
checks do not exclude later primes or nonsplit companions.

Replay (system FLINT 3, Python FLINT, SymPy):
```sh
cc -O3 -DSYSTEM_FLINT Yamamura/Research/split_stationary_dft.c -lflint -o /tmp/rectdft
python3 Yamamura/Research/check_split_stationary_dft.py /tmp/rectdft
/tmp/rectdft 953 9082091 1024 2
/tmp/rectdft 7307 5446009399 869449114
python3 scripts/verify.py
```
The 64-bit pinned python-flint 0.9.0 wheel (FLINT 3.6.0) also
works by linking the wheel's libflint directly without SYSTEM_FLINT.
Meanings of r and p are checked by the Python replay; the small C
program assumes primality. Lean checks the two exponent identities, both witness primes via trial and Lucas, and the digit bounds,
not the C implementation or resultant/rational valuation linkage.
The step still open is a mechanism forcing a private rational odd
depth for every prescribed degree, rather than accelerating the
fully split sector only.

## Actual private witness at 7307²

For n=53,392,249 and p=20,395,839,119=382n+1, deterministic trial
division certifies p and q. The primitive n-th root used in the DFT
is r=8,429,558,820. Exactly one of all n−1 nontrivial stationary
points is singular, at r^14649235=4,951,315,952. Its order is n:
raising to q is not 1. In particular the lower conductor is a unit.
The two-digit lift is 195,613,468,741,047,428,870 and the normalized
second digit of the exact stationary evaluation is 8,331,716,090.
A separate native two-limb modular kernel computes both the direct
power sum and Horner polynomial evaluation with the same independently
constructed reciprocal table. Because p>n, all harmonic
denominators, the leading coefficient, and the scaling in the
stationary discriminant formula are p-adic units. Therefore the
actual full discriminant has p-adic valuation precisely one. The
previous actual square collision at p=102299 (both old Hasse signs)
cannot cancel this distinct rational valuation. This explicitly
locates a companion counted but not identified in the earlier
existence results for this degree, and is not a universal solution.

```sh
cc -O3 -fopenmp -DSYSTEM_FLINT Yamamura/Research/split_stationary_dft.c -lflint -o /tmp/rectdft
cc -O3 Yamamura/Research/check_split_stationary_depth.c -o /tmp/depth
OMP_NUM_THREADS=6 python3 Yamamura/Research/check_q7307_private_witness.py /tmp/rectdft /tmp/depth
```
