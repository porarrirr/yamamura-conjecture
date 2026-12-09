# Kernel-executable arbitrary-band witness verification

This work formally connects the root-scale and small-band experiments
with the fixed Yamamura polynomial. It uses the exact arbitrary-band
compression from #202 and its #106/#124 discriminant bridge; it does
not propose a universal selection theorem or a new proof route.

## Executable mathematical model

The evaluator stores coefficient lists in descending order. Its ring
representation is proved to preserve addition, multiplication, padding
and trimming. A fuel-bounded long division returns the normalized
mod-by-monic remainder; its proof checks both congruence and the strict
degree bound. Every Euclidean step of the resultant checker is linked
to the Sylvester resultant by

    Res(f,g;m,n) = (−1)^(mn) lc(g)^(m−deg(r)) Res(g,r;n,deg(r))

when f=gQ+r and m,n are the displayed dimensions. Zero and constant
polynomials are handled explicitly, including the empty Sylvester
determinant. This uses no nonzero-resultant assumption. The binary
geometric remainder constructs powers and sums modulo the monic
harmonic polynomial. It does not invert X−1, so the computation also
works when the harmonic polynomial vanishes at 1.

The resulting exact residue in F_p is computed without constructing
the degree-n polynomial or taking its large Sylvester determinant.
The executable list algorithm uses schoolbook arithmetic, so
computability does not by itself make every high leading digit practical.
A binary Euler check detects a nonsquare after multiplying by the
degree scalar required by the discriminant formula.

## Checked examples and limits

- At degree 49, the root-scale candidates p=11 and p=13 give
  squares. This positively checks the bounded counterexample to the
  *unit-residue* criterion from #346; it is not a Yamamura
  counterexample.
- At degree 29², the checker proves the actual discriminant
  nonsquare at the root-scale p=41 (leading digit 20).
- It also proves the actual discriminant nonsquare for the hard
  degree 7103²=50,452,609, with the **independent** prime 12,613,171
  in the third leading band. The p=7109, leading digit 7097
  proof input of #346 remains independently verified C++ data,
  not a checked high-degree polynomial computation in Lean.
- None of these claims address all remaining prime-square degrees.
  To scale the exact original root-scale residue computation, the
  proof-producing evaluator still needs faster multiplication and
  remainder/determinant algorithms or a compact externally generated
  algebraic certificate.

## Verified dependency sources

| Source | Upstream exact commit | Blob |
|---|---|---|
| BandResultantCompression.lean | #202 528846c1bbd1ff21fc23293dbce721190171aadb | 531f5d5269297903d7335b185c27612a94176405 |
| PAdicBandReduction.lean | #106 e181c43eeee89d9cefc434091d44575d518e43f6 | 6eccea0f241193eee91dc8e907ffbff6c6d29dfc |
| DiscriminantObstructions.lean | #124 a7ee29cfa3b6bdcb0758b0ff7700d795343253bc | 004f8374aa3d16bd959c2d72e75a3dd4b662a004 |

BandResultantIntegration.lean is the exact separately supplied
Lean companion in the #202 strategy note, not a new derivation.
The new files are EuclideanResultant, BandExecutableCertificate,
and BandExecutableExamples.

~~~sh
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py
lake env leanchecker --verbose Yamamura.Research.BandExecutableExamples
~~~
