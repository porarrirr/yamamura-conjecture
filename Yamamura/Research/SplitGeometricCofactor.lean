module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open Polynomial Finset
open scoped BigOperators

namespace Yamamura.Research.SplitGeometricCofactor

variable {K : Type*} [Field K]

/-- The actual leading harmonic polynomial of degree b. -/
noncomputable def harmonic (b : ℕ) : K[X] :=
  ∑ j ∈ range b, C ((j + 1 : K)⁻¹) * X ^ (j + 1)

/-- Its derivative is the finite geometric sum whenever the denominators
are units (in characteristic p this is automatic for b<p). -/
theorem derivative_harmonic (b : ℕ) (h : ∀ j < b, (j+1 : K) ≠ 0) :
    derivative (harmonic b : K[X]) = ∑ j ∈ range b, X ^ j := by
  unfold harmonic
  rw [derivative_sum]
  apply sum_congr rfl
  intro j hj
  rw [derivative_C_mul, derivative_pow_succ, derivative_X, mul_one, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (h j (mem_range.mp hj)), C_1, one_mul]

/-- Before division, the normalized cofactor is governed by the first two
ordinary derivatives at each proposed support root. -/
theorem leading_cofactor_values (G V : K[X]) (y : K) (hy : G.eval y = 0) :
    (derivative (X*G*V)).eval y = y * G.derivative.eval y * V.eval y ∧
    (derivative (derivative (X*G*V))).eval y =
      (2 * G.derivative.eval y + y * G.derivative.derivative.eval y) * V.eval y +
        2 * y * G.derivative.eval y * V.derivative.eval y := by
  constructor
  · simp [derivative_mul, hy]
  · simp only [derivative_mul, derivative_add, derivative_X,
      zero_mul, mul_zero, add_zero, zero_add, one_mul, eval_mul, eval_add, eval_X, hy]
    ring

/-- First two jets of a cofactor determined from the geometric derivative. -/
theorem force_first_two (H S G V : K[X]) (y : K)
    (hH : H = X*G*V) (hS : derivative H = S) (hy : G.eval y = 0)
    (h0 : y ≠ 0) (hg : G.derivative.eval y ≠ 0) (h2 : (2 : K) ≠ 0) :
    V.eval y = S.eval y / (y * G.derivative.eval y) ∧
    V.derivative.eval y =
      (S.derivative.eval y / 2 -
        (G.derivative.eval y + y * G.derivative.derivative.eval y / 2) * V.eval y) /
      (y * G.derivative.eval y) := by
  obtain ⟨a,b⟩ := leading_cofactor_values G V y hy
  rw [← hH, hS] at a b
  constructor
  · exact (eq_div_iff (mul_ne_zero h0 hg)).mpr (by rw [a]; ring)
  · apply (eq_div_iff (mul_ne_zero h0 hg)).mpr
    rw [b]
    field_simp
    ring

/-- Pass from a value cofactor to its first correction modulo G². -/
theorem second_remainder_digit (G V V₀ U : K[X]) (y : K)
    (hy : G.eval y = 0) (hg : G.derivative.eval y ≠ 0) (h : V = V₀ + G*U) :
    U.eval y = (V.derivative.eval y-V₀.derivative.eval y)/G.derivative.eval y := by
  rw [h, derivative_add, derivative_mul]
  simp only [eval_add, eval_mul, hy, zero_mul, add_zero]
  apply (eq_div_iff hg).mpr
  ring

/-- An ordinary derivative has a unique antiderivative with fixed constant
term among polynomials of degree strictly below the characteristic. -/
theorem antiderivative_unique (A B : K[X]) (b : ℕ)
    (ha : A.natDegree ≤ b) (hb : B.natDegree ≤ b)
    (h : ∀ j < b, (j+1 : K) ≠ 0)
    (h0 : A.coeff 0 = B.coeff 0) (hD : derivative A = derivative B) : A = B := by
  ext j
  cases j with
  | zero => exact h0
  | succ j =>
    by_cases hj : j < b
    · have hc := congrArg (fun P : K[X] => P.coeff j) hD
      simp only [coeff_derivative] at hc
      exact mul_right_cancel₀ (h j hj) hc
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < j+1),
        coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < j+1)]

/-- The modular remainder is the cofactor itself when a cutoff is decisive. -/
theorem quotient_degree_certificate (G V R : K[X]) (h : ℕ) (hG : G.Monic)
    (hV : V.degree < (G^h).degree) (hrem : V %ₘ G^h = R) : V = R := by
  rwa [(modByMonic_eq_self_iff (hG.pow h)).mpr hV] at hrem

/-- If the reconstructed derivative has enough zero jets, the congruence
is an identity. Together with the constant at zero this is a converse. -/
theorem derivative_of_enough_jets (A S G : K[X]) (h : ℕ)
    (hdvd : G^h ∣ derivative A - S)
    (hdeg : (derivative A - S).degree < (G^h).degree) :
    derivative A = S := by
  by_contra he
  exact (not_le_of_gt hdeg) (degree_le_of_dvd hdvd (sub_ne_zero.mpr he))

section QuadraticTrace

variable {R : Type*} [CommRing R]

/-- Multiplication by X in the quadratic trace algebra X²−zX+b. -/
def tracePower (b z : R) : ℕ → R × R
  | 0 => (1,0)
  | k+1 => (-b * (tracePower b z k).2, (tracePower b z k).1 + z*(tracePower b z k).2)

theorem tracePower_eval (b z x : R) (h : x*x = z*x-b) (k : ℕ) :
    x^k = (tracePower b z k).1 + x*(tracePower b z k).2 := by
  induction k with
  | zero => simp [tracePower]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [tracePower]
    calc
      _ = (tracePower b z k).1*x + (x*x)*(tracePower b z k).2 := by ring
      _ = _ := by rw [h]; ring

/-- A negative centered exponent is evaluated by the reciprocal conjugate
z−x. This is the algebraic reason the two trace rows have only half-degree. -/
theorem tracePower_inverse (b z x : K) (h : x*x=z*x-b) (hb : b ≠ 0) (k : ℕ) :
    (x⁻¹)^k = (b⁻¹)^k *
      ((tracePower b z k).1 + (z-x)*(tracePower b z k).2) := by
  have hxprod : x*(z-x)=b := by
    calc
      _ = z*x-x*x := by ring
      _ = b := by rw [h]; ring
  have hx : x ≠ 0 := by
    intro hz
    have hzero : (0 : K)=b := by simpa [hz] using hxprod
    exact hb hzero.symm
  have hz : (z-x)*(z-x)=z*(z-x)-b := by
    calc
      _ = z*(z-x)-x*(z-x) := by ring
      _ = _ := by rw [hxprod]
  have hinv : x⁻¹=b⁻¹*(z-x) := by
    apply mul_left_cancel₀ hx
    rw [mul_inv_cancel₀ hx, mul_left_comm, hxprod, inv_mul_cancel₀ hb]
  rw [hinv, mul_pow, tracePower_eval b z (z-x) hz]

end QuadraticTrace

/-- The formal exponential is characterized by its logarithmic derivative
and first coefficient through any range of unit indices. This works over the
composite modular ring used for the exterior determinant certificate. -/
theorem formal_exponential_prefix {R : Type*} [CommRing R] (A B U : R[X]) (N : ℕ)
    (h0 : A.coeff 0 = B.coeff 0)
    (hA : ∀ i < N, (derivative A).coeff i = (U*A).coeff i)
    (hB : ∀ i < N, (derivative B).coeff i = (U*B).coeff i)
    (hN : ∀ i < N, IsUnit (i+1 : R)) :
    ∀ i ≤ N, A.coeff i = B.coeff i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    cases i with
    | zero => exact h0
    | succ j =>
      have hj : j < N := by omega
      have he : (U*A).coeff j = (U*B).coeff j := by
        rw [coeff_mul, coeff_mul]
        refine sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_antidiagonal.mp hk
        rw [ih k.2 (by omega) (by omega)]
      apply (hN j hj).mul_right_cancel
      rw [← coeff_derivative, ← coeff_derivative, hA j hj, hB j hj, he]

/-- Strict-Q3 arithmetic for the individual and paired second-jet controls. -/
theorem two_anchor_dimensions :
    6*2^16 ≤ 4*331^2 ∧ 4*331^2 < 7*2^16 ∧ 331^2/4483=24 ∧
    11-1 ≤ 24-1-11 ∧ 24-1-11 < 2*11-1 ∧
    6*2^17 ≤ 4*457^2 ∧ 4*457^2 < 7*2^17 ∧ 457^2/2069=100 ∧
    38-1 ≤ 100-1-38 ∧ 100-1-38 < 2*38-1 := by decide

end Yamamura.Research.SplitGeometricCofactor
