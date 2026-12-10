module

public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Yamamura.Research.Conductor189AboveDegree

/-- At a split prime dividing the norm, the second symmetric coefficient
cuts out the columns in which at least two labels vanish. -/
theorem secondSymmetricCap {K : Type*} [CommRing K] [NoZeroDivisors K] (x y z : K)
    (h : x * y * z = 0) :
    x*y + x*z + y*z = 0 ↔
      (x=0 ∧ y=0) ∨ (x=0 ∧ z=0) ∨ (y=0 ∧ z=0) := by
  constructor
  · intro hs
    rcases mul_eq_zero.mp h with hxy | hz
    · rcases mul_eq_zero.mp hxy with hx | hy
      · have hyz : y*z=0 := by simpa [hx] using hs
        rcases mul_eq_zero.mp hyz with hy | hz
        · exact Or.inl ⟨hx,hy⟩
        · exact Or.inr (Or.inl ⟨hx,hz⟩)
      · have hxz : x*z=0 := by simpa [hy] using hs
        rcases mul_eq_zero.mp hxz with hx | hz
        · exact Or.inl ⟨hx,hy⟩
        · exact Or.inr (Or.inr ⟨hy,hz⟩)
    · have hxy : x*y=0 := by simpa [hz] using hs
      rcases mul_eq_zero.mp hxy with hx | hy
      · exact Or.inr (Or.inl ⟨hx,hz⟩)
      · exact Or.inr (Or.inr ⟨hy,hz⟩)
  · rintro (⟨hx,hy⟩ | ⟨hx,hz⟩ | ⟨hy,hz⟩)
    · simp [hx,hy]
    · simp [hx,hz]
    · simp [hy,hz]

/-- The rational angular signs can differ, but the β product
is negative, so the square-angular seed is genuinely probe-marked. -/
theorem markedPairCharacters :
    (247 : ZMod 379)^189 = 378 ∧ (100 : ZMod 379)^189 = 1 ∧
    (210*47*106 : ZMod 379) = 180 ∧ (180 : ZMod 379)^189 = 1 ∧
    (18*144*218 : ZMod 379) = 346 ∧ (346 : ZMod 379)^189 = 378 := by
  decide

/-- The two stations have order exactly 189, and occupy distinct cubic labels. -/
theorem stationOrders :
    (369 : ZMod 379)^189 = 1 ∧ (301 : ZMod 379)^189 = 1 ∧
    (369 : ZMod 379)^63 ≠ 1 ∧ (369 : ZMod 379)^27 ≠ 1 ∧
    (301 : ZMod 379)^63 ≠ 1 ∧ (301 : ZMod 379)^27 ≠ 1 ∧
    (281 : ZMod 379) ≠ 83 := by
  decide

theorem degreeExamples :
    3^6*7^4=1750329 ∧ 3^12*7^2=26040609 ∧ 3^14*7^2=234365481 := by
  decide

end Yamamura.Research.Conductor189AboveDegree
