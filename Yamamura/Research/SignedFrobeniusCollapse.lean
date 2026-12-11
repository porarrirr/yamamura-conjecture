import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Yamamura.Research.SignedFrobeniusCollapse

open scoped BigOperators

theorem inverse_factor {F : Type*} [CommRing F] (a z : F) (n v : ℕ)
    (h : a^n * z^v = 1) :
    (a^n-1) * (-(z^v)) = z^v-1 := by
  linear_combination -h

/-- Product over a Frobenius permutation; the numerator transfer is exact
    before taking any quadratic character. -/
theorem inverse_frobenius_num {ι F : Type*} [Fintype ι] [CommRing F]
    (a : ι → F) (σ : Equiv.Perm ι) (n v : ℕ)
    (h : ∀ i, (a i)^n * (a (σ i))^v = 1) :
    (∏ i, ((a i)^n-1)) * (∏ i, -((a i)^v)) = ∏ i, ((a i)^v-1) := by
  calc
    _ = ∏ i, (((a i)^n-1) * -((a (σ i))^v)) := by
      rw [Finset.prod_mul_distrib, Equiv.prod_comp σ (fun i => -((a i)^v))]
    _ = ∏ i, ((a (σ i))^v-1) :=
      Finset.prod_congr rfl (fun i _ => inverse_factor _ _ n v (h i))
    _ = _ := Equiv.prod_comp σ (fun i => (a i)^v-1)

theorem inverse_frobenius_geom {ι F : Type*} [Fintype ι] [Field F]
    (a : ι → F) (σ : Equiv.Perm ι) (n v : ℕ)
    (h : ∀ i, (a i)^n * (a (σ i))^v = 1) :
    (∏ i, ((a i)^n-1)/(a i-1)) * (∏ i, -((a i)^v)) =
      ∏ i, ((a i)^v-1)/(a i-1) := by
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_mul_eq_mul_div,
    inverse_frobenius_num a σ n v h]

/-- The two opposite signed divisibilities following from a nonsplit
    ray n+v*p. The norm order divides p−1, the ratio order divides p+1. -/
theorem torus_divisibilities (A B T p n v : ℤ)
    (hAT : A ∣ T) (hBT : B ∣ T) (hAp : A ∣ p-1) (hBp : B ∣ p+1)
    (h : T ∣ n+v*p) :
    A ∣ n+v ∧ B ∣ n-v := by
  constructor
  · obtain ⟨r,hr⟩ := dvd_trans hAT h
    obtain ⟨s,hs⟩ := hAp
    refine ⟨r-v*s,?_⟩
    linear_combination hr-v*hs
  · obtain ⟨r,hr⟩ := dvd_trans hBT h
    obtain ⟨s,hs⟩ := hBp
    refine ⟨r-v*s,?_⟩
    linear_combination hr-v*hs

theorem inverse_mod_eight (n p : ℕ) (hn : n%8=1) (hp : (n+p)%8=0) :
    p%8=7 := by omega

/-- The depth-two affine-slope completion. A shift p cannot simply be
    bounded as if it were a fixed integer offset. -/
theorem affine_pell (a b p s : ℤ)
    (h : b*s^2+a = a*p^2-b*p) :
    (2*a*p-b)^2-a*b*(2*s)^2=b^2+4*a^2 := by
  linear_combination (-4*a)*h

/-- The squared slope has a fixed nonzero defect; repetition of a
    rational slope therefore cannot produce two different points. -/
theorem affine_positive_slope_inj (x y x' y' D C : ℚ) (hy : 0<y) (hy' : 0<y')
    (h : x/y=x'/y') (h₁ : x^2-D*y^2=C) (h₂ : (x')^2-D*(y')^2=C)
    (hC : 0<C) : x=x' ∧ y=y' := by
  have hm : x*y'=x'*y := (div_eq_div_iff (ne_of_gt hy) (ne_of_gt hy')).1 h
  have hs : x^2*(y')^2=(x')^2*y^2 := by
    have hms := congrArg (fun z : ℚ => z^2) hm
    linear_combination hms
  have hys : C*((y')^2-y^2)=0 := by
    linear_combination hs - (y')^2*h₁ + y^2*h₂
  have he : (y')^2-y^2=0 := (mul_eq_zero.mp hys).resolve_left (ne_of_gt hC)
  have hyEq : y=y' := by nlinarith
  subst y'
  exact ⟨mul_right_cancel₀ (ne_of_gt hy) hm, rfl⟩

theorem norm_controls :
    ((1:ℚ)^2-(3/2)*1*1+3*1^2)=5/2 ∧
    ((-2:ℚ)^2-(3/2)*(-2)*(-1/2)+3*(-1/2)^2)=13/4 ∧
    ((19/4:ℚ)^2-(3/2)*(19/4)*(35/8)+3*(35/8)^2)=781/16 ∧
    ((103/16:ℚ)^2-(3/2)*(103/16)*(-301/32)+3*(-301/32)^2)=25453/64 :=
  by norm_num

theorem v_one_anchor :
    (40357:ℕ)^2=1628687449 ∧
      3*151^4 ≤ 1628687449 ∧ 1628687449<4*151^4 ∧
      6*2^30 ≤ 4*1628687449 ∧ 4*1628687449<7*2^30 ∧
      (1628687449+151)%7600=0 ∧ (3:ℕ)^75%151=150 :=
  by norm_num

theorem v_two_anchor :
    (30470573145037 : ℕ)^2 = 928455827787050013437731369 ∧
      (928455827787050013437731369+2*25367) % 13405931 = 0 := by norm_num

theorem v_two_euler : (23958 : ZMod 25367)^12683 = 25366 := by
  reduce_mod_char

theorem p19_cancel_pair :
    ((-2:ℤ)^9)%19=1 ∧ (((-2:ℤ)^8-1)*6)%19=10 ∧
      (((-2:ℤ)-1)*2)%19=13 ∧ (10:ℕ)^9%19=18 ∧ (2:ℕ)^9%19=18 :=
  by norm_num

end Yamamura.Research.SignedFrobeniusCollapse
