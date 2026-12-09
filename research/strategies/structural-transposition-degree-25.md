# An actual transposition over Q for degree 25, without a discriminant

This is an integration of three pinned results, on the same main base:
- #282 at `2b913e08ed1a4d71e8bbb7ff5e9baad5e73b8574` provides the single
  double residue at 80, the singleton fibers outside it, and the 85th-power
  fixedness for every complementary residue.
- #285 at `f2de7ecb85c127f63eeb688588b6bec227c68800` provides the monic integral
  model, finite extension residue field, equivariant action, and depth-one
  non-base-field-root test.
- #280 at `a24a79dfddf0f79d84d5b3e16215fdb013a43d66` provides the exact
  rational evaluation and restriction of transpositions. The latter is
  extracted unchanged into `StructuralOddTransport`; the unrelated
  quadratic-factor wrapper whose replay failed is not imported.

The normalized polynomial over the 751-adic field is (25F_{25}).
Its value at 80 has norm (751^{-1}). In the local splitting field
exactly two roots counted with multiplicity are at distance less than
one from 80. At least one is not in the base field, since two base roots
at distance less than one would give norm at most (751^{-2}) for the
whole product. Some local Galois element moves that root. Galois
equivariance of reduction and the size-two fiber give a distinct
second root and force the element to exchange the pair. Its 85th
power still exchanges the pair, and fixes each other root because its
residue is fixed and occurs only once. Restricting to the rational
splitting field preserves that exact transposition.

The end declaration is
`Yamamura.Research.Structural25.truncatedLog_25_has_global_swap`.
There is no separability assumption about the input polynomial in the
depth-one argument: distinctness of the two actual roots follows from
the Galois orbit. The local extension is Galois because the splitting
field is normal and characteristic zero is perfect.

This proves one structural instance in the hard odd-square quarter,
not a new degree in the previously proved finite interval. The most
difficult unknown remains finding such a local odd witness, or another
uniform argument, for every remaining odd-square degree.

Replay using Lean/Mathlib 4.36.0 and the repository harness:
```sh
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/structural-transposition25.json
```
