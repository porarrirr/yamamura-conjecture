module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Base-change step of a factorization-free cross-packet cut. -/

namespace Yamamura.Research.ModularCollisionCut
public section

open Polynomial

/-- Keep the Sylvester sizes when reducing the coefficients. A degree
drop in the second polynomial over the quotient is harmless. -/
theorem reduce_resultant (N : ℕ) (f g : ℤ[X]) (i j : ℕ) :
    (f.map (Int.castRingHom (ZMod N))).resultant
      (g.map (Int.castRingHom (ZMod N))) i j =
    (f.resultant g i j : ZMod N) :=
  Polynomial.resultant_map_map _ _ _ _ _

theorem gcd_cut (a M : ℤ) : (a % M).gcd M = a.gcd M := Int.gcd_emod a M

/-- A unit result after base change rules out each prime divisor
of the anchor modulus. The natural-absolute-value witness is useful
when the integral resultant is presented with an arbitrary sign. -/
theorem unit_cut (N : ℕ) (a : ℤ)
    (h : IsUnit (a.natAbs : ZMod N)) : a.natAbs.Coprime N :=
  (ZMod.isUnit_iff_coprime _ _).mp h

/-- Integral polynomial factorization behind specialized cubic axes. -/
theorem split_cubic_axis {R : Type*} [CommRing R] (t x : R)
    (h : x^2 + x + 1 = 0) :
    (t^3 - x) * (t^3 - x^2) = t^6 + t^3 + 1 := by
  have hx : x^2 = -x - 1 := by
    calc
      x^2 = (x^2+x+1) - x - 1 := by ring
      _ = -x - 1 := by rw [h, zero_sub]
  have h3 : x^3 = 1 := by
    calc
      x^3 = x*x^2 := by ring
      _ = x*(-x-1) := by rw [hx]
      _ = -x^2-x := by ring
      _ = 1 := by rw [hx]; ring
  calc
    (t^3 - x) * (t^3 - x^2) = t^6 - t^3*(x^2+x) + x^3 := by ring
    _ = t^6 + t^3 + 1 := by rw [h3, hx]; ring


open scoped BigOperators

/-- If one contact vanishes in the coefficient ring, the first-jet
linear functional is supported there. This also applies modulo a
full prime power, not only in a residue field. -/
theorem weighted_jet_single_contact {R ι : Type*} [CommRing R] [DecidableEq ι]
    (S : Finset ι) (v w : ι → R) (i₀ : ι) (hi : i₀ ∈ S) (hz : v i₀ = 0) :
    (∑ i ∈ S, w i * ∏ j ∈ S.erase i, v j) =
      w i₀ * (∑ i ∈ S, ∏ j ∈ S.erase i, v j) := by
  have vanish (i : ι) (hne : i ≠ i₀) : (∏ j ∈ S.erase i, v j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, hi⟩) hz
  rw [Finset.sum_eq_single_of_mem i₀ hi, Finset.sum_eq_single_of_mem i₀ hi]
  · intro i _ hne
    exact vanish i hne
  · intro i _ hne
    rw [vanish i hne, mul_zero]


end
end Yamamura.Research.ModularCollisionCut
