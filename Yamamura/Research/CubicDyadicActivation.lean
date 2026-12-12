module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Ring

/-! Finite and algebraic ingredients for cubic dyadic activation. -/

namespace Yamamura.Research.CubicDyadicActivation

/-- Count the representations k = a + b in two cubic classes.
The zero residue is excluded, and g=3 is the chosen primitive root. -/
public def multiplicity (q h i j k : ℕ) : ℕ :=
  let tag (ell a : ℕ) :=
    a % q != 0 && a ^ h % q == 3 ^ (ell*h) % q
  ((List.range q).filter fun a ↦ tag i a && tag j ((q+k-a)%q)).length

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
set_option exponentiation.threshold 1000 in
/-- The four entries of each row correspond to 0, 1, 3 and 9.
Multiplication by a cubic residue permutes all representations. -/
public theorem concrete_period_multiplicities :
    ([0,1,3,9].map (multiplicity 31 10 0 0) = [10,3,4,2]) ∧
    ([0,1,3,9].map (multiplicity 31 10 0 1) = [0,4,2,4]) ∧
    ([0,1,3,9].map (multiplicity 31 10 1 1) = [10,2,3,4]) ∧
    ([0,1,3,9].map (multiplicity 223 74 0 0) = [74,27,24,22]) ∧
    ([0,1,3,9].map (multiplicity 223 74 0 1) = [0,24,22,28]) ∧
    ([0,1,3,9].map (multiplicity 223 74 1 1) = [74,22,27,24]) := by decide

/-- Derive the small signed norm from the period table at conductor 31.
The third period is -1-x-y. -/
public theorem norm_probe31 {R : Type*} [CommRing R] (x y : R)
    (hx : x^2 = 8+x+2*y) (hxy : x*y = -4-2*y)
    (hy : y^2 = 6-2*x-y) :
    (1+x)*(1+y)*(-x-y) = -2 := by
  calc
    _ = -2-(x^2-(8+x+2*y))-(x+y)*(x*y-(-4-2*y))+(y^2-(6-2*x-y)) := by ring
    _ = _ := by rw [hx,hxy,hy]; ring

/-- Derive the signed norm of 1-x-2y from the period table at conductor 223. -/
public theorem norm_probe223 {R : Type*} [CommRing R] (x y : R)
    (hx : x^2 = 52+5*x+2*y) (hxy : x*y = -28-4*x-6*y)
    (hy : y^2 = 50-2*x+3*y) :
    (1-x-2*y)*(3+2*x+y)*(2-x+y) = 8 := by
  calc
    _ = 8+(-9+2*x-y)*(x^2-(52+5*x+2*y))+
      (-15+4*x-3*y)*(x*y-(-28-4*x-6*y))+(1-2*y)*(y^2-(50-2*x+3*y)) := by ring
    _ = _ := by rw [hx,hxy,hy]; ring

/-- Here the cubic character is the product on 7 and 13, inverted so
the automorphism labelled by the rational residue 3 advances the index. -/
public def multiplicity91 (i j k : ℕ) : ℕ :=
  let tag (l a : ℕ) :=
    let c7 := if a^2%7=1 then 0 else if a^2%7=2 then 1 else 2
    let c13 := if a^4%13=1 then 0 else if a^4%13=3 then 1 else 2
    a%7 != 0 && a%13 != 0 && 2*(c7+c13)%3 == l
  ((List.range 91).filter fun a ↦ tag i a && tag j ((91+k-a)%91)).length

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- The additional outputs 7 and 13 represent the two nonunit strata. -/
public theorem mixed_period_multiplicities :
    ([0,1,3,9,7,13].map (multiplicity91 0 0) = [24,5,6,8,6,4]) ∧
    ([0,1,3,9,7,13].map (multiplicity91 0 1) = [0,6,8,4,8,8]) ∧
    ([0,1,3,9,7,13].map (multiplicity91 1 1) = [24,8,5,6,6,4]) := by decide

/-- Norm of 1+2x+z at conductor 91, where z=1-x-y. -/
public theorem norm_probe91 {R : Type*} [CommRing R] (x y : R)
    (hx : x^2 = 22-3*x-2*y) (hxy : x*y = -12+2*x+4*y)
    (hy : y^2 = 20+2*x-y) :
    (2+x-y)*(1+x+2*y)*(3-2*x-y) = 8 := by
  calc
    _ = 8+(-5-2*x+y)*(x^2-(22-3*x-2*y))+
      (-11-4*x+3*y)*(x*y-(-12+2*x+4*y))+(-1+2*y)*(y^2-(20+2*x-y)) := by ring
    _ = _ := by rw [hx,hxy,hy]; ring

private theorem bit_cases (a : ZMod 2) : a=0 ∨ a=1 := by
  have h := a.val_lt
  have cases : a.val=0 ∨ a.val=1 := by omega
  rcases cases with h0 | h1
  · left; rw [← ZMod.natCast_zmod_val a,h0]; rfl
  · right; rw [← ZMod.natCast_zmod_val a,h1]; rfl

/-- At a dyadic cubic split place the period data have exactly one nonzero
residue, because the sum is 1 and the pair-product sum is 0. -/
public theorem period_one_hot :
    ∀ a b c : ZMod 2, a+b+c=1 → a*b+b*c+c*a=0 →
      (a=1 ∧ b=0 ∧ c=0) ∨ (a=0 ∧ b=1 ∧ c=0) ∨ (a=0 ∧ b=0 ∧ c=1) := by
  intro a b c
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;> decide

/-- The complete lift fibre has zero sum in any field; this is the
vanishing on higher conductor layers, not a numerical cancellation. -/
public theorem lift_fibre_sum_zero {K : Type*} [Field K] {x : K} {m : ℕ}
    (h : x^m=1) (hx : x≠1) :
    ∑ j ∈ Finset.range m, x^j = 0 := by
  have hh := geom_sum_mul x m
  rw [h,sub_self] at hh
  exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hx)

/-- In a square-compatible rational row, the two odd valuation branches
and the two negative character branches must be different. -/
public theorem cubic_collision_parity :
    ∀ a b c x y z : ZMod 2,
      a+b+c=0 → x+y+z=0 → a*x+b*y+c*z=1 →
      ((a=0 ∧ b=1 ∧ c=1 ∧ x=1) ∨
       (a=1 ∧ b=0 ∧ c=1 ∧ y=1) ∨
       (a=1 ∧ b=1 ∧ c=0 ∧ z=1)) := by
  intro a b c x y z
  rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;>
    rcases bit_cases c with rfl | rfl <;>
    rcases bit_cases x with rfl | rfl <;>
    rcases bit_cases y with rfl | rfl <;>
    rcases bit_cases z with rfl | rfl <;> decide

/-- Resolvent test for the same character row. If the three Kummer
square roots have positive sign-product, these are its four conjugates. -/
public theorem tetrahedral_quartic {R : Type*} [CommRing R] (T u v w : R) :
    (T-u-v-w)*(T-u+v+w)*(T+u-v+w)*(T+u+v-w) =
      T^4-2*(u^2+v^2+w^2)*T^2-8*(u*v*w)*T+
      (u^2+v^2+w^2)^2-4*(u^2*v^2+v^2*w^2+w^2*u^2) := by
  ring

end Yamamura.Research.CubicDyadicActivation
