module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Yamamura.Research.BandThreeDoubleSupport

/-- Once a stationary root is rational over the residue field in a
tame below-degree chart, primitive order q² is impossible. -/
theorem split_order_at_prime_square {p q d : ℕ}
    (hq : q.Prime) (hp : 1 < p) (hbound : p ≤ q^2)
    (hd : d ∣ q^2) (hs : d ∣ p-1) (hd1 : d ≠ 1) :
    d = q := by
  obtain ⟨k,hk,rfl⟩ := Nat.dvd_prime_pow hq |>.mp hd
  interval_cases k
  · exact False.elim (hd1 (by simp))
  · simp
  · have h := Nat.le_of_dvd (by omega : 0 < p-1) hs
    omega

/-- The order-q interval p≡1 mod q cannot come from a higher prime
power in the leading band. -/
theorem first_exponent {p q a : ℕ} (hq : 2 ≤ q) (hp : 1 < p)
    (hcong : q ∣ p-1) (hband : p^a ≤ q^2) (ha : 0 < a) :
    a = 1 := by
  have h := Nat.le_of_dvd (by omega : 0 < p-1) hcong
  by_contra hne
  have ha2 : 2 ≤ a := by omega
  have hm := Nat.pow_le_pow_right (by omega : 0 < p) ha2
  have hk := mul_pos (show 0 < (p:ℤ)-q by omega)
    (show (0:ℤ) < (p:ℤ)+q by omega)
  have hb : (p:ℤ)^2 ≤ (q:ℤ)^2 := by exact_mod_cast (hm.trans hband)
  nlinarith only [hk,hb]

/-- Multiplication in the cleared quadratic basis u=4α. -/
theorem quadratic_multiplication {R : Type*} [CommRing R]
    (u a b c d : R) (hu : u^2 + 6*u + 48 = 0) :
    (a+b*u)*(c+d*u) = (a*c-48*b*d)+(a*d+b*c-6*b*d)*u := by
  linear_combination b*d*hu

/-- In mixed degree A*q^E, the full q-order case has a bounded
cofactor, uniformly in q. -/
theorem bounded_top_cofactors {A q E p : ℕ} (hp : 1 < p)
    (hbound : p ≤ A*q^E) (hd : q^E ∣ p-1) :
    ∃ k, 0 < k ∧ k < A ∧ p = k*q^E+1 := by
  obtain ⟨k,hk⟩ := hd
  rw [Nat.mul_comm] at hk
  have hp' : p = k*q^E+1 := by omega
  have hlt : k*q^E < A*q^E := by omega
  refine ⟨k, ?_, Nat.lt_of_mul_lt_mul_right hlt, hp'⟩
  by_contra! hh
  have hz : k = 0 := by omega
  simp [hz] at hp'
  omega

end Yamamura.Research.BandThreeDoubleSupport
