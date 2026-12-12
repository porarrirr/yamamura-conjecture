module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Primality.Lucas

@[expose] public section

namespace Yamamura.Research.SplitStationaryDFT

theorem rectangular_twiddle {R : Type*} [CommSemiring R]
    (q a b c d : R) :
    (a+q*b)*(c+q*d) = a*c+q*(a*d+b*c)+q^2*(b*d) := by ring

theorem chirp_exponent {R : Type*} [CommRing R]
    (i j h : R) (hh : h+h=1) :
    h*i^2+h*j^2-h*(i-j)^2=i*j := by
  calc
    _ = (h+h)*(i*j) := by ring
    _ = i*j := by rw [hh, one_mul]

theorem q7307_witness_arithmetic :
    7307^2 = 53392249 ∧ 20395839119 = 382 * 53392249 + 1 ∧
    0 < 8331716090 ∧ 8331716090 < 20395839119 ∧
    20395839119 * 8331716090 = 169932340956823724710 := by decide

theorem q7307_prime : Nat.Prime 7307 := by norm_num

theorem q7307_witness_prime : Nat.Prime 20395839119 := by
  apply Mathlib.Tactic.Primality.prime_of_lucasCheck
    (a := 13) (factorization := [(2, 1), (191, 1), (7307, 2)])
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> norm_num
  · decide +kernel

end Yamamura.Research.SplitStationaryDFT
