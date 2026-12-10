import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Yamamura.Research.StreamedStationaryIdentities

/-- The row-zero coefficient can be formed at degree n/f rather than n. -/
theorem scale_row_zero {K : Type*} [Field K] {f j : K}
    (hf : f ≠ 0) (hj : j ≠ 0) : f * (1 / (f*j)) = 1 / j := by
  field_simp

/-- Exponent folding in the binomial quotient X^f=y. -/
theorem fold_binomial {R : Type*} [CommMonoid R] {x y : R}
    {f : ℕ} (h : x^f = y) (j r : ℕ) :
    x^(f*j+r) = y^j*x^r := by
  rw [pow_add, pow_mul, h]

/-- One backwards step of batch inversion; the product inverse is shared. -/
theorem batch_inverse_step {K : Type*} [Field K] {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    a * (a*b)⁻¹ = b⁻¹ := by
  field_simp

/-- If the first inverse is correct mod p, this correction is correct mod p². -/
theorem corrected_inverse {R : Type*} [CommRing R] {a u p q : R}
    (h : a*u = 1+p*q) :
    a*(u*(1-p*q)) = 1-p^2*q^2 := by
  calc
    a*(u*(1-p*q)) = (a*u)*(1-p*q) := by ring
    _ = 1-p^2*q^2 := by rw [h]; ring

/-- Field-independent local mass of the binomial inventory.
    The first case has q*base roots; each additional layer
    contributes q^j times the number (q-1)*base of full q-parts. -/
def radixMass (q base : ℤ) : ℕ → ℤ
  | 0 => q*base
  | j+1 => radixMass q base j + (q*base-base)*q^(j+1)

theorem radixMass_eq (q base : ℤ) (j : ℕ) :
    radixMass q base j = base*q^(j+1) := by
  induction j with
  | zero => simp [radixMass]; ring
  | succ j ih => rw [radixMass, ih, pow_succ q (j+1)]; ring

/-- Logarithmic derivative for an arbitrary commutative ring: the hypothesis
    is explicit, so this also applies to composite CRT products. -/
theorem eval_derivative_linear_prod {R ι : Type*} [CommRing R]
    (s : Finset ι) (a u : ι → R) (x : R)
    (hu : ∀ i ∈ s, (x+a i)*u i = 1) :
    Polynomial.eval x (Polynomial.derivative
      (∏ i ∈ s, (Polynomial.X + Polynomial.C (a i)))) =
      (∏ i ∈ s, (x+a i)) * ∑ i ∈ s, u i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hhead := hu i (Finset.mem_insert_self _ _)
    have htail := ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
      Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, htail]
    have h_eval :
        Polynomial.eval x (∏ j ∈ s, (Polynomial.X + Polynomial.C (a j))) =
          ∏ j ∈ s, (x+a j) := by simp [Polynomial.eval_prod]
    rw [h_eval]
    simp only [map_add, Polynomial.derivative_X, Polynomial.derivative_C, add_zero,
      Polynomial.eval_one, one_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    let P := ∏ j ∈ s, (x+a j)
    let S := ∑ j ∈ s, u j
    change P + (x+a i)*(P*S) = ((x+a i)*P)*(u i+S)
    calc
      _ = ((x+a i)*u i)*P + (x+a i)*(P*S) := by rw [hhead, one_mul]
      _ = _ := by ring

/-- Degree and split-base arithmetic of the exact-computation control. -/
theorem new_witness_degree_arithmetic :
    (26040609 : ℕ) = 5103^2 ∧
    6*2^24 ≤ 4*26040609 ∧ 4*26040609 < 7*2^24 ∧
    26040609 < 62797519 ∧
    Nat.gcd 26040609 (62797519-1) = 107163 := by decide

end Yamamura.Research.StreamedStationaryIdentities
