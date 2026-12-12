module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Tactic.Ring

/-! # Eliminating the largest Smith invariant from a quadratic sign test

The input sign comes from the arithmetic argument in
`research/strategies/odd-square-smith-reciprocity.md`. The following results are
independent of the number of invariant factors and of the size of the first gap.
-/
public section

namespace Yamamura.Research.SmithReciprocity

/-- Extract the scalar modulo a gap from a primitive array of complementary
minors. The Bézout coefficients need no knowledge of the modulus. -/
theorem extract {ι : Type*} (s : Finset ι) (w e f : ι → ℤ)
    {g : ℕ} {β : ℤ} (h : ∀ i ∈ s, f i ≡ β * e i [ZMOD (g : ℤ)])
    (hw : ∑ i ∈ s, w i * e i = 1) :
    jacobiSym (∑ i ∈ s, w i * f i) g = jacobiSym β g := by
  apply jacobiSym.mod_left'
  change (∑ i ∈ s, w i * f i) ≡ β [ZMOD (g : ℤ)]
  rw [Int.modEq_iff_dvd]
  have he : β - ∑ i ∈ s, w i * f i = ∑ i ∈ s, w i * (β * e i - f i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ β (e _)]
    rw [← Finset.mul_sum, hw, mul_one]
  rw [he]
  exact Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (h i hi).dvd _

/-- Only odd indices survive in the square class of the tail. -/
theorem tail_split (s : Finset ℕ) (g : ℕ → ℕ) :
    (∏ j ∈ s, g j ^ j) =
      (∏ j ∈ s, g j ^ (j % 2)) * (∏ j ∈ s, g j ^ (j / 2)) ^ 2 := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_mul, ← pow_add, mul_comm (j / 2), Nat.mod_add_div]

private theorem square_factor {x y : ℕ} (h : x.Coprime y) (hs : IsSquare (x * y)) :
    IsSquare x := by
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp hs
  exact (isSquare_iff_exists_sq _).mpr
    (exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h) hr)

/-- Transfer a compulsory negative sign from the unknown gap `g` to the
known clean part `c`. The discarded part `b` must itself be square. -/
theorem necessary {g b c : ℕ} {a t : ℤ} (hg : g ≠ 0) (hc : c ≠ 0)
    (hb : b.Coprime (g * c)) (ha : a.gcd c = 1)
    (hneg : jacobiSym a g * t = -1) (hs : IsSquare (b * (g * c))) :
    IsSquare b ∧ jacobiSym a c * t = -1 := by
  refine ⟨square_factor hb hs, ?_⟩
  rw [mul_comm] at hs
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp (square_factor hb.symm hs)
  have h : jacobiSym a g * jacobiSym a c = jacobiSym a r ^ 2 := by
    rw [← jacobiSym.mul_right' a hg hc, hr, jacobiSym.pow_right]
  have hn : jacobiSym a g ≠ 0 := by
    intro hz
    simp [hz] at hneg
  have he : jacobiSym a g * jacobiSym a c = 1 := by
    rcases jacobiSym.trichotomy a r with h0 | h1 | h1
    · exact False.elim (mul_ne_zero hn (jacobiSym.ne_zero ha) (by simpa [h0] using h))
    · simpa [h1] using h
    · simpa [h1] using h
  have heq : jacobiSym a c = jacobiSym a g := by
    calc
      _ = (jacobiSym a g * jacobiSym a c) * jacobiSym a c := by rw [he, one_mul]
      _ = _ := by rw [mul_assoc, ← pow_two, jacobiSym.sq_one ha, mul_one]
  rwa [heq]

/-- The nonzero rational scale includes the square contribution of every
tail gap. No assumption about the number of simultaneous contacts is needed. -/
theorem nonsquare {D r : ℚ} {g b c : ℕ} {a t : ℤ} (hr : r ≠ 0)
    (hD : D = (↑(b * (g * c)) : ℚ) * r ^ 2)
    (hg : g ≠ 0) (hc : c ≠ 0) (hb : b.Coprime (g * c)) (ha : a.gcd c = 1)
    (hneg : jacobiSym a g * t = -1)
    (hfail : ¬ (IsSquare b ∧ jacobiSym a c * t = -1)) : ¬ IsSquare D := by
  intro hs
  apply hfail
  apply necessary hg hc hb ha hneg
  rw [← Rat.isSquare_natCast_iff]
  have hd := hs.div (IsSquare.sq r)
  rwa [hD, mul_div_cancel_right₀ _ (pow_ne_zero _ hr)] at hd

end Yamamura.Research.SmithReciprocity
