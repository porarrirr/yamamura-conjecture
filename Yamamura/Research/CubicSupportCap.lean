import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false

namespace Yamamura.Research.CubicSupportCap

variable {R : Type*} [CommRing R]

/-- A unit linear coefficient makes the root of a vanishing quadratic
norm unique, even over a composite quotient ring. -/
theorem cubic_root_from_norm {a b : R} (hb : IsUnit b) (hN : a^2-a*b+b^2=0) :
    ∃! y : R, a+b*y=0 ∧ y^2+y+1=0 := by
  let u := hb.unit
  let y : R := -(a * ((u⁻¹ : Rˣ) : R))
  have hB : b * ((u⁻¹ : Rˣ) : R) = 1 := by
    rw [← hb.unit_spec, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hy : b*y = -a := by
    dsimp [y]
    rw [mul_neg, mul_left_comm b a, hB, mul_one]
  have hP : y^2+y+1 = 0 := by
    apply (hb.pow 2).mul_right_injective
    change b^2*(y^2+y+1)=b^2*0
    rw [mul_zero]
    calc
      _ = (b*y)^2 + b*(b*y) + b^2 := by ring
      _ = a^2-a*b+b^2 := by rw [hy];ring
      _ = _ := hN
  refine ⟨y, ⟨by rw [hy]; simp, hP⟩, ?_⟩
  intro z hz
  apply hb.mul_right_injective
  change b*z=b*y
  rw [hy]
  linear_combination hz.1

theorem two_cubic_roots_separate {y : R} (hy : y^2+y+1=0) (h3 : IsUnit (3:R)) :
    IsUnit (2*y+1) := by
  have hs : (2*y+1)^2 = -(3:R) := by linear_combination 4*hy
  have h := h3.neg
  rw [← hs, pow_two] at h
  exact isUnit_of_mul_isUnit_left h

/-- A simple primitive cubic root in the residue field forces the actual
split class 1 mod 3. -/
theorem prime_congruence_of_cubic_root {p : ℕ} [Fact p.Prime] (hp3 : p≠3)
    {y : ZMod p} (h : y^2+y+1=0) : 3 ∣ p-1 := by
  have hp : p.Prime := Fact.out
  have h3 : (3:ZMod p)≠0 := by
    rw [show (3:ZMod p)=((3:ℕ):ZMod p) by rfl, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
  have hy1 : y≠1 := by
    intro h1
    rw [h1] at h
    apply h3
    linear_combination h
  have hy3 : y^3=1 := by linear_combination (y-1)*h
  have hy0 : y≠0 := by
    intro he
    simp [he] at h
  have hO : orderOf y=3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
    (orderOf_dvd_of_pow_eq_one hy3)).resolve_left (fun he ↦ hy1 (orderOf_eq_one_iff.mp he))
  exact hO ▸ (ZMod.orderOf_dvd_card_sub_one hy0)

/-- The finite split/nonsplit row index interface used by the arithmetic
cap. For a≤A, the only needed lower fully split conductors are j≤A. -/
theorem stratum_caps {A J a : ℕ} (_ha : 1≤a) (hA : a≤A)
    (canCollide : ℕ → Prop) (split : ∀ j, 2≤j → j≤A → ¬ canCollide j)
    (relative : ∀ j, 2≤j → a<j → j≤J → ¬ canCollide j) :
    ∀ j, 2≤j → j≤J → ¬ canCollide j := by
  intro j hj hJ
  by_cases h : j≤a
  · exact split j hj (h.trans hA)
  · exact relative j hj (by omega) hJ

end Yamamura.Research.CubicSupportCap
