module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Nat.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

namespace Yamamura.Research.SquareRootEdge

theorem lower_band (P : ℕ) (hP : 4 ≤ P) :
    3 * P ^ 2 ≤ (2 * P - 1) ^ 2 ∧
      (2 * P - 1) ^ 2 < 4 * P ^ 2 := by
  have h : 2 * P - 1 + 1 = 2 * P := by omega
  have hEq : 4 * P = 2 * (2 * P - 1) + 2 := by omega
  have h' : 2 * P - 1 < 2 * P := by omega
  have hil : (2 * P - 1) ^ 2 + 4 * P = 4 * P ^ 2 + 1 := by
    calc
      (2 * P - 1) ^ 2 + 4 * P = (2 * P - 1 + 1) ^ 2 + 1 := by
        rw [hEq]; ring
      _ = _ := by rw [h]; ring
  have hh : 4 * P ≤ P ^ 2 := by
    simpa [pow_two, Nat.mul_comm] using Nat.mul_le_mul_right P hP
  constructor
  · omega
  · have hev : (2 * P) ^ 2 = 4 * P ^ 2 := by ring
    rw [← hev]
    exact Nat.pow_lt_pow_left h' (by decide : 2 ≠ 0)

theorem upper_band (P : ℕ) (hP : 5 ≤ P) :
    4 * P ^ 2 ≤ (2 * P + 1) ^ 2 ∧
      (2 * P + 1) ^ 2 < 5 * P ^ 2 := by
  have h : (2 * P + 1) ^ 2 = 4 * P ^ 2 + 4 * P + 1 := by ring
  have hh : 5 * P ≤ P ^ 2 := by
    simpa [pow_two, Nat.mul_comm] using Nat.mul_le_mul_right P hP
  omega

theorem lower_exponent (P : ℕ) (hP : 0 < P) :
    (2 * P - 1) ^ 2 + 4 * P = 4 * P ^ 2 + 1 := by
  have h : 2 * P - 1 + 1 = 2 * P := by omega
  have hEq : 4 * P = 2 * (2 * P - 1) + 2 := by omega
  calc
    (2 * P - 1) ^ 2 + 4 * P = (2 * P - 1 + 1) ^ 2 + 1 := by rw [hEq]; ring
    _ = _ := by rw [h]; ring

theorem lower_frobenius {F : Type*} [CommMonoid F]
    (x : F) (P : ℕ) (hP : 0 < P) :
    x ^ ((2 * P - 1) ^ 2) * (x ^ P) ^ 4 = (x ^ (P ^ 2)) ^ 4 * x := by
  rw [← pow_mul, ← pow_mul, ← pow_add]
  calc
    x ^ ((2 * P - 1) ^ 2 + P * 4) = x ^ (4 * P ^ 2 + 1) := by
      rw [Nat.mul_comm P 4, lower_exponent P hP]
    _ = x ^ (P ^ 2 * 4) * x := by rw [Nat.mul_comm 4, pow_add, pow_one]

theorem upper_frobenius {F : Type*} [CommMonoid F] (x : F) (P : ℕ) :
    x ^ ((2 * P + 1) ^ 2) = (x ^ (P ^ 2)) ^ 4 * (x ^ P) ^ 4 * x := by
  rw [← pow_mul, ← pow_mul, ← pow_add]
  calc
    x ^ ((2 * P + 1) ^ 2) = x ^ (P ^ 2 * 4 + P * 4 + 1) := by
      congr 1; ring
    _ = _ := by rw [pow_add, pow_one]

theorem trace_step {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    x ^ (k + 2) + y ^ (k + 2) =
      (x + y) * (x ^ (k + 1) + y ^ (k + 1)) -
        x * y * (x ^ k + y ^ k) := by
  simp only [pow_add, pow_one]; ring

def trace (s t : ℚ) : ℕ → ℚ
  | 0 => 2
  | 1 => s
  | k + 2 => s * trace s t (k + 1) - t * trace s t k

theorem trace9 : trace (-3 / 2) 3 9 = 111537 / 512 := by
  norm_num [trace]

theorem inert_representative :
    (3 ^ 9 + (81 : ℚ) ^ 2 - 81 * trace (-3 / 2) 3 9) /
      (81 ^ 2 * (11 / 2)) = 61 / 256 := by rw [trace9]; norm_num

theorem upper_cycle {R : Type*} [CommRing R] (x y z : R) (hv : x * y * z = -4) :
    (z ^ 4 * y ^ 4 * x) * x ^ 3 = 256 := by
  calc
    (z ^ 4 * y ^ 4 * x) * x ^ 3 = (x * y * z) ^ 4 := by ring
    _ = _ := by rw [hv]; norm_num

theorem swapped_pair {R : Type*} [CommRing R] (x y k : R) :
    (k * x - 1) * (k * y - 1) =
      1 - k * (x + y) + k ^ 2 * (x * y) := by ring

theorem cubic_discriminant :
    let a : ℚ := 4 / 3
    let b : ℚ := 2
    let c : ℚ := 4
    a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c - 27 * c ^ 2 + 18 * a * b * c
      = -8176 / 27 := by norm_num

def cubicNorm (u v w : ℚ) : ℚ :=
  let a : ℚ := 4 / 3
  let f := u - 2 * w
  let g := v - a * w
  let h := u - a * v + (a ^ 2 - 2) * w
  let i := 2 * (a * w - v) - 4 * w
  let j := 4 * (a * w - v)
  u * (f * h - i * g) + 4 * w * (v * h - i * w) + j * (v * g - f * w)

theorem split_cubic_constant :
    cubicNorm (1231 / 243) (-4675 / 243) (-1757 / 729) = 203832571 / 6561 := by
  norm_num [cubicNorm]

theorem three_cycle_constant :
    cubicNorm 260 2 (4 / 3) / ((-4 : ℚ) ^ 3 * (-25 / 3)) = 1451327 / 45 := by
  norm_num [cubicNorm]

theorem transposition_norm :
    cubicNorm (190798681 / 6075) (-934864 / 6075) (802624 / 18225) =
      278775892608825295892209 / 8968066875 := by
  norm_num [cubicNorm]

theorem independence_coordinates :
    203832571 % 103 = 0 ∧ 203832571 % 10609 ≠ 0 ∧
    278775892608825295892209 % 103 = 0 ∧
    278775892608825295892209 % 10609 ≠ 0 ∧
    1451327 % 5 ≠ 0 ∧ 45 % 5 = 0 ∧ 45 % 25 ≠ 0 := by decide

theorem norm_order_obstruction {G : Type*} [Monoid G]
    (x : G) (n r : ℕ) (h : n.Coprime r) (hn : x ^ n = 1) (hr : x ^ r = 1) :
    x = 1 := by
  have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hn) (orderOf_dvd_of_pow_eq_one hr)
  rw [h.gcd_eq_one] at d
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp d)

theorem paired_edge_arithmetic :
    (2 * 223 - 1) ^ 2 = 198025 ∧ (2 * 223 + 1) ^ 2 = 199809 ∧
    6 * 2^17 ≤ 4 * 198025 ∧ 4 * 199809 < 7 * 2^17 := by decide

theorem paired_edge_characters :
    (137 : ZMod 223) ^ 111 = -1 ∧ (219 : ZMod 223) ^ 111 = -1 := by
  constructor <;> reduce_mod_char

theorem interval_control_characters :
    (19 : ZMod 41)^2 = 33 ∧ (5 : ZMod 47)^2 = 25 ∧
      (1443 : ZMod 2339)^1169 = -1 := by
  constructor
  · reduce_mod_char
  · constructor <;> reduce_mod_char

end Yamamura.Research.SquareRootEdge
