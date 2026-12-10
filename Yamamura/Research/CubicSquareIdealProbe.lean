import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Primality.Lucas

namespace Yamamura.Research.CubicSquareIdealProbe

/-- A cyclic orbit of nonzero dyadic classes whose sum is zero has only
    constant binary tuples in the kernel of the mask-to-class map. -/
theorem only_constant_zero_masks {G : Type*} [AddCommGroup G]
    (x y z : G) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hs : x+y+z=0) (a b c : Bool) :
    (if a then x else 0)+(if b then y else 0)+(if c then z else 0)=0
      ↔ a=b ∧ b=c := by
  have hxy : x+y ≠ 0 := fun e => hz (by simpa [e] using hs)
  have hyz : y+z ≠ 0 := fun e => hx (by simpa [add_assoc,e] using hs)
  have hxz : x+z ≠ 0 := fun e => hy (by
    have hh : (x+z)+y=0 := by simpa only [add_assoc, add_comm, add_left_comm] using hs
    simpa [e] using hh)
  cases a <;> cases b <;> cases c <;> simp [hx,hy,hz,hxy,hxz,hyz,hs]

/-- The additive perturbation in a square-zero digit has only a linear term.
    This is the same algebraic expansion as the one in #469. -/
theorem square_zero_power {R : Type*} [CommRing R]
    (x h : R) (hh : h^2=0) (n : ℕ) :
    (x+h)^(n+1)=x^(n+1)+(n+1:ℕ)*x^n*h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x+h), ih]
    push_cast
    rw [pow_succ x (n+1), pow_succ x n]
    linear_combination ((n:R)+1)*x^n*hh

/-- First half of the reflected-carry identity: the p-th power of p−x
    agrees with that of −x modulo p². -/
theorem reflected_power (p : ℕ) (hp : p ≠ 0) (x : ZMod (p^2)) :
    ((p : ZMod (p^2))-x)^p = (-x)^p := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  have h : ((n+1:ℕ) : ZMod ((n+1)^2))^2=0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have h₁ := square_zero_power (-x) ((n+1:ℕ) : ZMod ((n+1)^2)) h n
  rw [sub_eq_add_neg, add_comm]
  have hz : ((n+1:ℕ) : ZMod ((n+1)^2))*((n+1:ℕ) : ZMod ((n+1)^2))=0 :=
    by simpa only [pow_two] using h
  rw [h₁]
  rw [mul_comm (((n+1:ℕ) : ZMod ((n+1)^2))) ((-x)^n), mul_assoc, hz, mul_zero, add_zero]

theorem cross_case_angular_units :
    (181661030*124468428*43274723 : ℕ)%213128659 = 30483828 := by decide

theorem cross_case_euler :
    Mathlib.Tactic.Primality.powMod 30483828 106564329 213128659
      = 213128658 := by
  norm_num [Mathlib.Tactic.Primality.powMod]

theorem cross_case_degree :
    (106564329 : ℕ)=10323^2 ∧ 2*106564329+1=213128659 ∧
    6*2^26 ≤ 4*106564329 ∧ 4*106564329 < 7*2^26 := by decide

/-- Determinant and three nonzero 2×2 minors for the verified q=733 matrix.
    The minors are read modulo 2, 5 and 139, respectively. -/
theorem relaxed_733_determinant_and_minors :
    (-1122 : ℤ)*(663*635-532*532)
      -574*((-1134)*635-532*(-1106))
      +602*((-1134)*532-663*(-1106)) = -966050 ∧
    (663*635-532*532 : ℤ)%2 ≠ 0 ∧
    (574*532-602*663 : ℤ)%5 ≠ 0 ∧
    ((-1122)*663-574*(-1134) : ℤ)%139 ≠ 0 := by decide

/-- Direct six-term Q3 dyadic arithmetic over Z/8, after clearing
    the Laurent denominator Y^6. -/
theorem dyadic_six_term_product (y : ZMod 8) :
    (4*y+2*y^2+4*y^3+y^4+4*y^5+6*y^6)*
      (4*y^5+2*y^4+4*y^3+y^2+4*y+6) =
      y^6+4*(y^2+y^3+y^9+y^10) := by
  have h : (8 : ZMod 8)=0 := by decide
  calc
    _ = y^6+4*(y^2+y^3+y^9+y^10) +
        8*(3*y^11+3*y^10+4*y^9+5*y^8+6*y^7+11*y^6+
          6*y^5+5*y^4+4*y^3+3*y^2+3*y) := by ring
    _ = _ := by rw [h, zero_mul, add_zero]

theorem relaxed_3823_determinant_and_minors :
    (-2171 : ℤ)*(2875*(-864)-(-842)*2980)
      -3012*((-2084)*(-864)-(-842)*(-2170))
      +(-896)*((-2084)*2980-2875*(-2170)) = -84872 ∧
    ((-2171)*2875-3012*(-2084) : ℤ)%2 ≠ 0 ∧
    ((-2171)*2875-3012*(-2084) : ℤ)%103 ≠ 0 := by decide

end Yamamura.Research.CubicSquareIdealProbe
