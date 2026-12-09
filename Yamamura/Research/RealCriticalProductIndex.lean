import Mathlib

/-! Elementary algebra candidates for the real critical-product index.
The cyclotomic and integral bridges are not formalized in this module. -/
namespace Yamamura.Research.RealCriticalProductIndex

theorem cubic_twice {R : Type*} [CommRing R]
    (h q dq delta : R)
    (hv : delta = h ^ 2 * q)
    (hd : 2 * q + h * dq = 0) :
    2 * delta = -(h ^ 3 * dq) := by
  have hq : 2 * q = -(h * dq) := by
    linear_combination hd
  calc
    2 * delta = h ^ 2 * (2 * q) := by rw [hv]; ring
    _ = -(h ^ 3 * dq) := by rw [hq]; ring

theorem kernel_difference (a b t : ℝ)
    (ha : 1 - 2 * t * a + t ^ 2 ≠ 0)
    (hb : 1 - 2 * t * b + t ^ 2 ≠ 0) :
    (b - t) / (1 - 2 * t * b + t ^ 2) -
        (a - t) / (1 - 2 * t * a + t ^ 2) =
      (b - a) * (1 - t ^ 2) /
        ((1 - 2 * t * a + t ^ 2) * (1 - 2 * t * b + t ^ 2)) := by
  rw [div_sub_div _ _ hb ha, mul_comm (1 - 2 * t * a + t ^ 2) (1 - 2 * t * b + t ^ 2)]
  congr 1
  ring

theorem inverse_kernel_difference (a b t : ℝ)
    (ha : 1 - 2 * t * a + t ^ 2 ≠ 0)
    (hb : 1 - 2 * t * b + t ^ 2 ≠ 0) :
    (1 - t * b) / (1 - 2 * t * b + t ^ 2) -
        (1 - t * a) / (1 - 2 * t * a + t ^ 2) =
      t * (b - a) * (1 - t ^ 2) /
        ((1 - 2 * t * a + t ^ 2) * (1 - 2 * t * b + t ^ 2)) := by
  rw [div_sub_div _ _ hb ha, mul_comm (1 - 2 * t * a + t ^ 2) (1 - 2 * t * b + t ^ 2)]
  congr 1
  ring

end Yamamura.Research.RealCriticalProductIndex
