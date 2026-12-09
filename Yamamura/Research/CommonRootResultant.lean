module

public import Mathlib

@[expose] public section

namespace Yamamura.Research.CommonRootResultant

open Polynomial

/-- Over a field, a common root of two nonzero polynomials forces their
resultant to vanish.  This is the finite-field divisibility obstruction
behind common-root norm arguments. -/
public theorem resultant_eq_zero_of_common_root {K : Type*} [Field K]
    {f g : K[X]} (hf : f ≠ 0) (_hg : g ≠ 0) (x : K)
    (hfx : f.eval x = 0) (hgx : g.eval x = 0) :
    f.resultant g = 0 := by
  have hfdiv : X - C x ∣ f := dvd_iff_isRoot.mpr hfx
  have hgdiv : X - C x ∣ g := dvd_iff_isRoot.mpr hgx
  rw [resultant_eq_zero_iff]
  constructor
  · exact Or.inl hf
  · intro hcop
    exact not_isUnit_X_sub_C x (hcop.isUnit_of_dvd' hfdiv hgdiv)

end Yamamura.Research.CommonRootResultant
