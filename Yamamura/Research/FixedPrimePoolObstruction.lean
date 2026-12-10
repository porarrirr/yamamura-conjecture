import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Algebraic and interval interfaces for the finite fixed-prime obstruction.
The simultaneous recurrence and p-adic normalization are in the strategy note. -/
namespace Yamamura.Research.FixedPrimePoolObstruction

open Polynomial

theorem bandOne_resultant {R : Type*} [CommRing R] (f : R[X]) (k e : ℕ)
    (hd : f.natDegree ≤ 2*k) (h0 : f.coeff 0 = 1) :
    f.resultant (X^e) (2*k) e = 1 := by
  rw [Polynomial.resultant_X_pow_right _ _ _ hd, h0, one_pow, mul_one,
    Nat.mul_assoc, pow_mul]
  simp

theorem window_inside (a b n : ℕ) (lower : 7*b < 8*a)
    (upper : 7*a < 8*b) (left : 6*a ≤ 4*n) (right : 4*n < 7*a) :
    b ≤ n ∧ n < 2*b := by
  omega

set_option exponentiation.threshold 10000 in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
theorem sevenThousandBitControl :
    let a := 2^7386
    [(3,4660), (5,3181), (7,2631), (11,2135), (13,1996), (17,1807)].all
      (fun (p,e) => decide (7*p^e < 8*a ∧ 7*a < 8*p^e)) = true := by
  decide

end Yamamura.Research.FixedPrimePoolObstruction
