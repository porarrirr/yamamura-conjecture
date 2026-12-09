module

public import Mathlib.Tactic

@[expose] public section

namespace Yamamura.Research

/-- Kernel-checked difference-of-squares parametrization used in character counting. The hyperbola
    x²-y²=k has one point for each nonzero value of x-y. -/
noncomputable def nearHalfDifferenceOfSquaresEquiv
    {K : Type*} [Field K] (k : K) (hk : k ≠ 0) (h2 : (2 : K) ≠ 0) :
    {xy : K × K // xy.1 ^ 2 - xy.2 ^ 2 = k} ≃ {a : K // a ≠ 0} where
  toFun xy := ⟨xy.val.1 - xy.val.2, by
    intro hz
    have hxy : xy.val.1 = xy.val.2 := sub_eq_zero.mp hz
    have h := xy.property
    rw [hxy, sub_self] at h
    exact hk h.symm⟩
  invFun a := ⟨((a.val + k / a.val) / 2, (k / a.val - a.val) / 2), by
    change ((a.val + k / a.val) / 2) ^ 2 -
      ((k / a.val - a.val) / 2) ^ 2 = k
    field_simp [a.property, h2]; ring⟩
  left_inv xy := by
    have ha : xy.val.1 - xy.val.2 ≠ 0 := by
      intro hz
      have hxy : xy.val.1 = xy.val.2 := sub_eq_zero.mp hz
      have h := xy.property
      rw [hxy, sub_self] at h
      exact hk h.symm
    have hb : k / (xy.val.1 - xy.val.2) = xy.val.1 + xy.val.2 := by
      apply (div_eq_iff ha).2
      calc k = xy.val.1 ^ 2 - xy.val.2 ^ 2 := xy.property.symm
        _ = (xy.val.1 + xy.val.2) * (xy.val.1 - xy.val.2) := by ring
    apply Subtype.ext
    apply Prod.ext
    · change ((xy.val.1 - xy.val.2) + k / (xy.val.1 - xy.val.2)) / 2 = xy.val.1
      rw [hb]
      field_simp [h2]; ring
    · change (k / (xy.val.1 - xy.val.2) - (xy.val.1 - xy.val.2)) / 2 = xy.val.2
      rw [hb]
      field_simp [h2]; ring
  right_inv a := by
    apply Subtype.ext
    change (a.val + k / a.val) / 2 - (k / a.val - a.val) / 2 = a.val
    field_simp [a.property, h2]; ring

/-- The hyperbola parametrization exists as a kernel-checked equivalence. -/
public theorem exists_differenceOfSquaresEquiv
    {K : Type*} [Field K] (k : K) (hk : k ≠ 0) (h2 : (2 : K) ≠ 0) :
    Nonempty ({xy : K × K // xy.1 ^ 2 - xy.2 ^ 2 = k} ≃ {a : K // a ≠ 0}) :=
  ⟨nearHalfDifferenceOfSquaresEquiv k hk h2⟩

end Yamamura.Research
