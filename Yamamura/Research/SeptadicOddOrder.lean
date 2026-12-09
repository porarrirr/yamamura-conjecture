module

public import Mathlib

@[expose] public section

/-! Candidate only: the finite quotient certificates are not yet linked to
the polynomial resultant. Use kernel reduction, not native_decide. -/

namespace Yamamura.Research.Septadic

theorem odd_order_excluded {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0)
    {z : K} {k d : ℕ} (hd : Odd d) (hk : z ^ k = -1)
    (hz : z ^ d = 1) : False := by
  have hpow : (-1 : K) ^ d = 1 := by
    calc
      (-1 : K) ^ d = (z ^ k) ^ d := by rw [hk]
      _ = z ^ (k * d) := (pow_mul z k d).symm
      _ = z ^ (d * k) := by rw [Nat.mul_comm k d]
      _ = (z ^ d) ^ k := pow_mul z d k
      _ = 1 := by rw [hz, one_pow]
  have hneg : (-1 : K) ^ d = -1 := by
    rcases hd with ⟨r, hr⟩
    rw [hr, pow_add, pow_mul]
    norm_num
  rw [hneg] at hpow
  apply h₂
  linear_combination -hpow

-- Ascending monomial basis; b contains the nonleading coefficients
-- of the monic modulus. All entries are reduced modulo seven.
def mulX (b v : List Nat) : List Nat :=
  (List.range b.length).map fun i =>
    ((if i = 0 then 0 else v[i - 1]!) + 7 -
      ((v[b.length - 1]! * b[i]!) % 7)) % 7

def xPower (b : List Nat) : Nat → List Nat
  | 0 => 1 :: List.replicate (b.length - 1) 0
  | k + 1 => mulX b (xPower b k)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem quadratic_certificate :
    xPower [3, 5] 24 = [6, 0] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem quartic_certificate :
    xPower [5, 6, 4, 3] 1200 = [6, 0, 0, 0] := by decide

end Yamamura.Research.Septadic
