module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.Parity

public section

namespace Yamamura.Research.Anchor231ProtectedParity

/-- Euler-character obstruction to an odd residue degree. The applications
use the image of the rational prime in the smaller field ZMod r. -/
theorem even_degree_of_negative_power {K : Type*} [Ring K]
    (a : K) (k f : ℕ) (hneg : (-1 : K) ≠ 1)
    (ha : a ^ k = -1) (hf : a ^ f = 1) : Even f := by
  apply (neg_one_pow_eq_one_iff_even hneg).mp
  calc
    (-1 : K) ^ f = (a ^ k) ^ f := by rw [ha]
    _ = (a ^ f) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k f]
    _ = 1 := by rw [hf, one_pow]

/-- Coordinates of Phi_9(X^k) in the quadratic algebra at 7.
The exponent reductions follow from the verified order-48 relation. -/
def quadCoordinates7 : ℕ → ZMod 7 × ZMod 7
  | 0 => (1, 0)
  | n+1 => let a := quadCoordinates7 n; (4*a.2, a.1 + 2*a.2)

def ninthCoordinates (k : ℕ) : ZMod 7 × ZMod 7 :=
  let u := quadCoordinates7 ((3*k) % 48)
  let v := quadCoordinates7 ((6*k) % 48)
  (1+u.1+v.1, u.2+v.2)

def quadNorm (a : ZMod 7 × ZMod 7) : ZMod 7 :=
  a.1^2 + 2*a.1*a.2 + 3*a.2^2

/-- The three finite-field numerators; after the two exact norm divisions
they give the nonresidue marks 5, 5, 3. -/
theorem marked_ninth_packet_arithmetic :
    ninthCoordinates 1 = (0,5) ∧
    ninthCoordinates 11 = (2,1) ∧
    ninthCoordinates 121 = (5,3) ∧
    quadNorm (ninthCoordinates 1) = 5 ∧
    quadNorm (ninthCoordinates 11) = 4 ∧
    quadNorm (ninthCoordinates 121) = 5 ∧
    (5 : ZMod 7)*5 = 4 ∧
    (3 : ZMod 7)*4 = 5 ∧
    (5 : ZMod 7)^3 = -1 ∧ (3 : ZMod 7)^3 = -1 := by
  decide

theorem explicit_degree_and_ramified_parity :
    (53361 : ℕ) = 231^2 ∧
    3 ∣ (17787 : ℕ) ∧ 7 ∣ (17787 : ℕ) ∧
    3 ∣ (53361 : ℕ) ∧ 7 ∣ (53361 : ℕ) ∧
    Even (6 : ℕ) ∧ Even (10 : ℕ) ∧ Even (110 : ℕ) ∧
    (11 : ZMod 3) = -1 := by
  decide

end Yamamura.Research.Anchor231ProtectedParity
