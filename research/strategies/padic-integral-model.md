# A canonical integral model at primes above the degree

Refs #1, #236, #280 and #282. This is a formalization of the bridge
between the rational family and its finite-field reduction, not a
witness-prime theorem.

For every prime p and (0<n<p), `monicModel p n` is monic over
the p-adic integers, maps to (n F_n) over the p-adic field, and reduces
to (n(1+\sum_{i=1}^n i^{-1}X^i)) over the prime field. In particular
the rational roots are unaffected by the nonzero leading-coefficient
normalization. The proof constructs the reciprocal of each denominator
as a specified p-adic unit, rather than asserting that rational
coefficients happen to be integral.

For an algebraic extension of the p-adic field, the spectral norm
bounds each root of the monic model by one. If the model splits in the
extension field, it therefore already splits over the valuation ring.
The valuation-ring residue field has characteristic p, and the reduction
of the resulting model is exactly the base change of the prime-field
model along the canonical prime-field inclusion. The Galois action
preserves the integral ring and induces an action on the residue field
that commutes with reduction and taking powers. The residue action
fixes the prime field. For a finite extension, the residue field is finite:
compactness supplies a finite radius-one net for the integral unit ball,
and points of distance less than one reduce to the same element.

In a separate composition with the pinned #282 endpoint, Lean checks
that the normalized model for n=25, p=751 reduces to the stated square
of (X-80) times the certified complementary factor. The standalone
modules contain no dependency on that unmerged PR.

The generic depth-one cluster lemma obtains a non-base-field root once
two roots counted with multiplicity reduce to the same center, the other
distances are integral, and evaluation at the center has valuation one.
Indeed, two base roots in the cluster would each contribute norm at
most \(p^{-1}\), forcing the product to have norm at most \(p^{-2}\).
Applying the certified fiber count and rational evaluation to the
actual splitting field and isolating the Galois exchange remain a
separate composition task. The general selection
of a prime for every remaining odd-square degree is not claimed.

Replay on the pinned Lean/Mathlib 4.36.0 toolchain:

```sh
lake exe cache get
python3 -m unittest discover -s tests
python3 scripts/verify.py --report .lake/padic-integral-model.json
```

## Pinned degree-25 reduction replay

Use the three verified modules from #282 head
`2b913e08ed1a4d71e8bbb7ff5e9baad5e73b8574` and the corresponding
base certificate, then check the following Lean file:

```lean
import Yamamura.Research.PadicIntegralModel
import Yamamura.Research.StructuralResidue25Orbit

open Polynomial Yamamura.Research.PadicModel Yamamura.Research.Residue25

set_option maxRecDepth 5000
local instance : Fact (Nat.Prime 751) := ⟨by decide +kernel⟩

theorem model25_exact_reduction :
    (monicModel 751 25).map PadicInt.toZMod =
      (((X : (ZMod 751)[X]) - C 80)^2 *
        (((X : (ZMod 751)[X]) - C 261) * (ofCoeffList gs * ofCoeffList hs))) := by
  have hlist : res25 =
      1 :: (List.range' 1 25).map (fun i : ℕ => (i : ZMod 751)⁻¹) := by decide +kernel
  rw [monicModel_toZMod 751 25 (by decide), ← hlist, residue25_factor_geometry,
    ← mul_assoc, ← C_mul]
  have h : ((25 : ℕ) : ZMod 751) * (-30) = 1 := by decide +kernel
  rw [h, C_1, one_mul]
```
