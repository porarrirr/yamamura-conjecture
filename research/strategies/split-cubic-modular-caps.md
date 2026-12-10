# Modular cubic branches and the remaining cancellation sector at 5103²

Refs #1 (scope comment 7579763661), #525, #537, #539, #541, #543,
#550 and #553. The degree is \(n=26\,040\,609=5103^2=3^{12}7^2\)
in the third dyadic quartile. Write \(U\) for the upper \(R_3\) cofactor
from #537. We consider primes above the degree with \((p/7)=-1\).
All claims about the actual enormous integers below are exact GMP
computations, not Lean certificates.

## Factorization-free complete conductor 81

Fold the coefficients of \(D_nF_n(X)\) into a polynomial \(P\) of
degree less than 81, where \(D_n=\operatorname{lcm}(1,\ldots,n)\).
This preserves the resultant against \(\Phi_{81}\), which divides
\(X^{81}-1\). The fold is recomputed from the original harmonic sums.
It matches 27 exact coordinates projected from the earlier independent
189-fold checkpoint, and all 81 coefficients match at each of the
three primes 26041987, 26042959 and 26043607.

Over \(S=\mathbb Z/U\mathbb Z\), the fold to conductor 3 gives
\(A+BX\). Invert \(B\) and set \(y=-A/B\) in \(S\). The program checks
\(y^2+y+1=0\) and that \(2y+1\) is a unit. In fact
\[
 \Phi_{81}(X)=(X^{27}-y)(X^{27}-(-1-y))
\]
in \(S[X]\). The factors' difference is a unit, but resultant
multiplicativity already gives the product formula even without
coprimeness. This does not assume that \(U\) is squarefree or that
\(S\) is a field.

For either branch \(z\), reduce \(P\) modulo \(X^{27}-z\).
For \(h>0\), the algebra \(S[X]/(X^{3h}-z)\) is the free cubic
extension of \(S[Y]/(Y^h-z)\) obtained by imposing \(X^3=Y\).
If the reduced element is \(a(Y)+Xb(Y)+X^2c(Y)\), its relative
norm is \(a^3+Yb^3+Y^2c^3-3Yabc\). Apply the formula at
\(h=9,3,1\), always reducing coefficient arithmetic modulo \(U\).
For each monic polynomial, the quotient norm is the determinant
of multiplication and equals the resultant with that polynomial
as the first argument. Reducing the original monic resultant
modulo \(U\) is exact. Thus the gcd of the product of the two
branch residues with \(U\) equals \(\gcd(R_{81},U)\).

The direct cubic calculation, which works without splitting in the
cyclotomic quotients at levels 81, 27, 9, and 3, returned
**exactly \(\gcd(R_{81},U)=1\)**. It took 8m06s with concurrent
work. This does not rely on the canonical-root split or on
factoring any part of \(U\).

## Shortened norms and prime window

For \(a=v_3(p-1)=4\) and \(j>4\), #550 gives the necessary
shortened-norm divisibility at conductor 81 with \(t=3^{j-4}\).
In addition to the rows \(j=10,11,12\) checked in #553, the
following actual shortened norms have gcd exactly 1 with \(U\).
Each row has two independent modular root-product checks.

| \(j\) | \(t\) | \(n/t\) | norm bits |
|---:|---:|---:|---:|
| 5 | 3 | 8680203 | 676242232 |
| 6 | 9 | 2893401 | 225424452 |
| 7 | 27 | 964467 | 75136345 |
| 8 | 81 | 321489 | 25053262 |
| 9 | 243 | 107163 | 8352638 |

The extended product-gcd sieve checked every prime in
\((4\,000\,000\,000,8\,000\,000\,000]\) with \(p\equiv1\bmod3\)
and \(p\bmod 7\in\{3,5,6\}\). Precisely 44,454,814 primes in eight
contiguous windows were eligible, and every product gcd was 1.
Together with #537 and the negative 7-symbol of \(U\), this forces
an odd valuation in \(R_3\) at an eligible prime **above eight
billion**. This does not locate the prime and is not a bound for an
independently established prime of odd valuation in the discriminant.

A second eight-window replay checked a further 43,443,554
eligible primes in \((8\,000\,000\,000,12\,000\,000\,000]\), again
with all product gcds 1. The combined extension checked **87,898,368**
primes, so the stronger cutoff for the individual odd \(R_3\) witness
is **12 billion**.

## Consequence and remaining obligation

The exact \(R_{81}\) unit gcd, the two full low conductor gcds
from #553, and the complete \(a=4\) row coverage imply: if
\(p>n\), \(p\mid U\), and \(p\mid R_{3^j}\) at any complementary
conductor \(2\le j\le12\), then \(v_3(p-1)\ge5\). Indeed, the
canonical cubic root shows \(a\ge1\); if \(a\le4\), use the full norm
when \(j\le a\), and the corresponding relative cap otherwise.
This conclusion does not require the 7-character assumption.
For the 7-inert primes of interest, every conductor divisible by 7
has even valuation by the residue-degree argument in #536/#541.
All discriminant multipliers outside the conductor product are units
above \(n\). Therefore an odd \(R_3\) witness above the stated
prime cutoff survives in the discriminant unless it lies in the
sole remaining possible sector \(p\equiv1\bmod243\).

This addresses one actual degree, not an arbitrary square degree.
The next test is the complete conductor 243 and relative \(a=5\)
rows, or an independent locator of an eligible odd prime outside
the remaining cancellation sector. No universal pointwise selector,
nor a new surviving full-discriminant prime, is asserted.

## Replay and verification

Preserve the stage-1 GMP raw checkpoint as in #525 and rebuild
the upper cofactor \(U\) using #537's `--stage1-r3`. SHA-256:

- Stage 1: `e33a70b571159aba6b9fc6ee30d2e3c45f3eb96e9a6e40dbc66c510f18088ab5`.
- \(U\): `e807662be4d29369206517025e56f4ee098871c9d734cac8d26bfbde6aae0ab3`.
- New 81-fold checkpoint: `cb4bf96c6fe6f8167b7d8712fd3a62112d24689149d84c88b5eef077c80c73af`
  (380,375,615 bytes).

```sh
for name in check_fold81 check_split_cubic_modular check_r3_decimation_caps_packed; do
  g++ -O3 -std=c++17 -pthread "Yamamura/Research/$name.cpp" -lgmpxx -lgmp -o "/tmp/$name"
done
/tmp/check_fold81 "$STAGE1" "$FOLD81"
/tmp/check_split_cubic_modular --control
/tmp/check_split_cubic_modular "$U" "$FOLD81" --full
for j in 9 8 7 6 5; do
  /tmp/check_r3_decimation_caps_packed "$U" 4 "$j" 26040609
done
```

For the prime cutoff, use `Yamamura/Research/check_inert7_small_conductor.cpp`
from #537 at
`e10f04ad34e79ba94fbd35d579970fa56007e3e7` and change only the
sieve limit from `hi<=4000000000ULL` to `hi<=16000000000ULL`.
Compile as in #537 and run its `--pool-r3` mode over inclusive
intervals `[hi-499999999,hi]` with `hi=4500000000,5000000000,...,12000000000`.
The window arithmetic fits `uint64_t` and does not replace any input
arithmetic by floating point. The C++ control mode compares 80
branch-composed residues with independent primitive-root products
(over two primes and five conductors) and checks 36 signed packed
multiplications/squares against dense arithmetic. The fold took
58 seconds; the largest relative test took 3m31s, both with concurrent
work. Window times were roughly 32–56 seconds with concurrent work.

`Yamamura/Research/SplitCubicModular.lean` kernel-checks the branch
identity and resultant multiplicativity, the cubic tower equivalence,
the relative norm identity and transitivity, and determinant-based
base change for monic binomials. It also checks monic-left
resultant base change when the degree of the right argument drops. This does not formalize the actual
GMP inputs, prime sieve, or the final conjecture. On clean main
`00c744462ecc6345bdaab4d24841d3acf07b9029` with this module, Lean and
Mathlib 4.36.0, 8 Python tests and ordinary `scripts/verify.py`
passed (4,206 jobs; two kernel replays; import and axiom audit).
`--require-result` was not run; the conjecture remains open.

For the direct unsplit cross-check, compile
`check_full81_mod_unsplit.cpp` by the same command and run
`/tmp/check_full81_mod_unsplit "$U" "$FOLD81"`. Its terminal
line is `unsplit full conductor 81 gcd_bits=1 UNIT`. The
native replay used GCC 14.2.0 and GMP 6.3.0.

## Lean verification status

`Yamamura.Research.SplitCubicModular` compiles under Lean 4.36 and is kernel-checked: the cubic tower norm formula as a determinant, the binomial norm identity with degree control, and base change of the multiplication matrices. Registered as graph node `split-cubic-modular-input`. The conductor-243 relative rows and the independent odd-prime locator remain unformalized.
