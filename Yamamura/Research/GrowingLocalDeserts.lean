module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Yamamura.Research.GrowingLocalDeserts

def geo {R : Type*} [Ring R] (x : R) : ℕ → R
  | 0 => 0
  | k+1 => geo x k + x^k

theorem geo_mul {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (x-1)*geo x k = x^k-1 := by
  induction k with
  | zero => simp [geo]
  | succ k ih =>
    rw [geo, mul_add, ih, pow_succ]
    ring

theorem geo_one {R : Type*} [Ring R] (n : ℕ) :
    geo (1:R) n = (n:R) := by
  induction n with
  | zero => simp [geo]
  | succ n ih => simp [geo, ih, Nat.cast_succ]

theorem period_value {F : Type*} [Field F] (x : F) (d k : ℕ)
    (hx : x ≠ 1) (hd : x^d = 1) :
    geo x (1+d*k) = 1 := by
  have hpow : x^(1+d*k)=x := by rw [pow_add, pow_mul, hd, one_pow, mul_one, pow_one]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
  rw [geo_mul, hpow, mul_one]

theorem residue_at_identity (p k : ℕ) :
    geo (1:ZMod p) (1+p*k) = 1 := by
  rw [geo_one, Nat.cast_add, Nat.cast_mul]
  simp

theorem leading_scaling_is_square {R : Type*} [Monoid R] (x : R) (k : ℕ) :
    x^(2*k) = (x^k)^2 := by rw [← pow_mul, Nat.mul_comm]

theorem modulo_eight_trace_check (n : ℤ) (hn : n%2=1) :
    (1+2*(-10)+4*(4-n))%8=1 := by omega

theorem new_rescue_is_negative :
    (3011:ZMod 4259)^2129 = -1 ∧ (3609:ZMod 4259)^2129 = -1 := by
  constructor <;> reduce_mod_char

end Yamamura.Research.GrowingLocalDeserts

