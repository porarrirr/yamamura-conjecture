module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-! # The nonidentity rows in a ramified fibre

After extracting the common p-power from a row, its normalized step is
b = p^(k-l). The unweighted geometric sum vanishes. Over a commutative
ring the exact remainder below is a multiple of b^3.
-/

public section
namespace Yamamura.Research.RamifiedOddSupport

open Finset

variable {R : Type*} [CommRing R]

/-- The weighted sum, including the boundary term. -/
theorem first_moment (z : R) (n : ℕ) :
    (1 - z) * (∑ i ∈ range n, (i : R) * z ^ i) =
      z * (∑ i ∈ range n, z ^ i) - (n : R) * z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih, Nat.cast_succ, pow_succ]
    ring

/-- Exact second-order expansion. The inverses can be taken in a quotient
ring, so no division by a nonunit or cancellation of b is needed. -/
theorem row_identity (n : ℕ) (z s b c : R) (v : ℕ → R)
    (hz : z ^ n = 1) (hsum : ∑ i ∈ range n, z ^ i = 0)
    (hc : c * s = 1) (hv : ∀ i ∈ range n, (s + b * (i : R)) * v i = 1) :
    (1 - z) * (b * ∑ i ∈ range n, z ^ i * v i) =
      b ^ 2 * c ^ 2 * (n : R) +
      b ^ 3 * c ^ 2 * (1 - z) * ∑ i ∈ range n, (i : R) ^ 2 * z ^ i * v i := by
  have hterm : ∀ i ∈ range n, b * (z ^ i * v i) =
      b * c * z ^ i - b ^ 2 * c ^ 2 * ((i : R) * z ^ i) +
      b ^ 3 * c ^ 2 * ((i : R) ^ 2 * z ^ i * v i) := by
    intro i hi
    have h : v i = c - b * (i : R) * c * v i := by
      calc
        v i = (c * s) * v i := by rw [hc, one_mul]
        _ = c * ((s + b * (i : R)) * v i) - b * (i : R) * c * v i := by ring
        _ = _ := by rw [hv i hi, mul_one]
    calc
      _ = b * (z ^ i * (c - b * (i : R) * c * (c - b * (i : R) * c * v i))) := by
        rw [← h, ← h]
      _ = _ := by ring
  have hm := first_moment z n
  rw [hsum, hz, mul_one, mul_zero, zero_sub] at hm
  rw [mul_sum, sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, hsum, mul_zero, zero_sub]
  calc
    _ = -(b ^ 2 * c ^ 2) * ((1 - z) * (∑ i ∈ range n, (i : R) * z ^ i)) +
        b ^ 3 * c ^ 2 * (1 - z) * ∑ i ∈ range n, (i : R) ^ 2 * z ^ i * v i := by ring
    _ = _ := by rw [hm, neg_mul_neg]

/-- Finite harmonic tail. The exponent p - 2 is used only for prime p
and for a tail shorter than p in the two specializations. -/
def tailMod (p x : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => (tailMod p x j + x ^ (j+1) * (j+1) ^ (p-2)) % p

/-- After complete blocks have been summed, every second digit works. -/
theorem digit31 : ∀ b : Fin 31, (15 + 7 ^ 7 * tailMod 31 7 b.val) % 31 ≠ 0 := by
  decide +kernel

/-- The exceptional second digit at 37 is unique. -/
theorem digit37 : ∀ b : Fin 37, (27 + tailMod 37 26 b.val) % 37 = 0 ↔ b.val = 10 := by
  decide +kernel

end Yamamura.Research.RamifiedOddSupport
