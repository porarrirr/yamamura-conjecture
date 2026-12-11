module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

namespace Yamamura.Research.ActualUpperPairTowers

/-- For a Teichmüller lift, complete p-blocks in the normalized
coefficient evaluation advance by one ordinary exponent. -/
theorem teich_block {R : Type*} [Monoid R] (x : R) (p j r : ℕ)
    (h : x^p=x) : x^(p*j+r)=x^(j+r) := by
  rw [pow_add,pow_mul,h,← pow_add]

theorem teich_iteration {R : Type*} [Monoid R] (x : R) (p e : ℕ)
    (h : x^p=x) : x^(p^e)=x := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ p,pow_mul,ih,h]

/-- The two derivative denominators contribute only a known sign,
a factor from (x−1)(y−1), and a square. -/
theorem two_root_regular_class {R : Type*} [Field R]
    (x y n U : R) (hx : x ≠ 0) (hy : y ≠ 0)
    (hx1 : x-1 ≠ 0) (hy1 : y-1 ≠ 0) (hxy : x-y ≠ 0) :
    U/(x*y)*(n/(x*(x-1)*(x-y)))*(n/(y*(y-1)*(y-x))) =
      (-(x-1)*(y-1)*U)*(n/(x*y*(x-y)*(x-1)*(y-1)))^2 := by
  have hyx : y-x ≠ 0 := by
    intro h
    apply hxy
    exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm
  field_simp
  ring

/-- An exponent recurrence need only preserve one reduced period. -/
theorem add_period {R : Type*} [Monoid R] (x : R) (a T j : ℕ)
    (h : x^T=1) : x^(a+T*j)=x^a := by rw [pow_add,pow_mul,h,one_pow,mul_one]

/-- Arithmetic of the two actual opposite-label angular products. -/
theorem exact_words :
    (687*33905*26837)%37447 = 14343 ∧
    (26415*7391*6937)%37447 = 17603 ∧
    (14255^2)%37447 = 17603 ∧
    (5620138369233828-528)%9900 = 0 := by decide

end Yamamura.Research.ActualUpperPairTowers
