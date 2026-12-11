module
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section
namespace Yamamura.Research.FrobeniusTraceCut

open scoped BigOperators

theorem moment_criterion {R : Type*} [CommRing R] [IsDomain R]
    {m : Nat} (root val : Fin m → R) (hroot : Function.Injective root) :
    (∀ j : Fin m, (∑ i : Fin m, val i * root i ^ (j : Nat)) = 0) ↔
      val = 0 := by
  constructor
  · exact Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hroot
  · intro h j
    simp [h]

/-- The leading digit is strictly below the square root, even outside squares. -/
theorem leading_square_lt {n p P b : Nat} (hb : 0 < b) (hpP : p ≤ P)
    (hlo : b*P ≤ n) (hhi : n < p*P) : b*b < n := by
  have hbp : b < p := by
    by_contra! h
    have hmul : p*P ≤ b*P := Nat.mul_le_mul_right P h
    omega
  exact (Nat.mul_lt_mul_of_pos_left (hbp.trans_le hpP) hb).trans_le hlo

theorem all_prime_capacity_below {n b f t : Nat}
    (hb : b*b < n) (hf : f < b) (ht : t ≤ f) :
    f * (t+1) ≤ n :=
  (Nat.mul_le_mul (show f ≤ b by omega) (show t+1 ≤ b by omega)).trans (by omega)

theorem capacity_no_large_kernel {s f t : Nat} (hs : 0 < s)
    (htf : t ≤ f) (hbound : f * (t+1) ≤ s*s) : t < s := by
  by_contra! ht
  have h1 : s*s < s*(s+1) := Nat.mul_lt_mul_of_pos_left (by omega) hs
  have h2 : s*(s+1) ≤ f*(t+1) := Nat.mul_le_mul (ht.trans htf) (by omega)
  omega

theorem capacity_transfer {n q t f0 f : Nat}
    (hn : n = t*q) (hf : f = t*f0) (h : (t+1)*f0 ≤ q) :
    f * (t+1) ≤ n := by
  rw [hn, hf, Nat.mul_assoc, Nat.mul_comm f0]
  exact Nat.mul_le_mul_left t h

end Yamamura.Research.FrobeniusTraceCut
