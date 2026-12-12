module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Local cofactor jets at high-multiplicity coset roots

The translated ordinary differential operator has a triangular coefficient system.
We also check the transition from the first two Taylor coefficients of the divided
polynomial to the canonical remainder modulo the square of a separable factor.
-/

public section

set_option autoImplicit false

open Polynomial Finset
open scoped BigOperators

namespace Yamamura.Research.CosetCofactorJets

variable {K : Type*} [Field K]

/-- A polynomial-coefficient ordinary differential operator of order at most `j`. -/
noncomputable def diffOp (j : ℕ) (A : ℕ → K[X]) (T : K[X]) : K[X] :=
  ∑ i ∈ range (j + 1), A i * (derivative^[i] T)

/-- The first possibly nonzero coefficient is controlled by the leading operator
coefficient and the ordinary falling factorial. No assumption on lower terms. -/
theorem first_shifted_coefficient (A : ℕ → K[X]) (T : K[X]) (j k : ℕ)
    (hvan : ∀ i < k + j, T.coeff i = 0) :
    (diffOp j A T).coeff k =
      (A j).coeff 0 * ((k + j).descFactorial j : K) * T.coeff (k + j) := by
  classical
  unfold diffOp
  rw [finsetSum_coeff, Finset.sum_eq_single j]
  · rw [coeff_mul, Finset.sum_eq_single (0, k)]
    · simp only [coeff_iterate_derivative, nsmul_eq_mul]
      ring
    · intro u hu hne
      have hu' := Finset.mem_antidiagonal.mp hu
      have hpos : 0 < u.1 := by
        by_contra! h
        apply hne
        exact Prod.ext (by omega) (by omega)
      rw [coeff_iterate_derivative, hvan _ (by omega), smul_zero, mul_zero]
    · intro h
      exact (h (Finset.mem_antidiagonal.mpr (by simp))).elim
  · intro i hi hne
    have hi' := Finset.mem_range.mp hi
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro u hu
    have hu' := Finset.mem_antidiagonal.mp hu
    rw [coeff_iterate_derivative, hvan _ (by omega), smul_zero, mul_zero]
  · simp

/-- The kernel of the translated operator is determined by its initial jet.
This version needs only the falling-factorial units up to the desired depth. -/
theorem shifted_jet_uniqueness (A : ℕ → K[X]) (T : K[X]) (j depth : ℕ)
    (hlead : (A j).coeff 0 ≠ 0)
    (hun : ∀ i < depth, ((i + j).descFactorial j : K) ≠ 0)
    (hinit : ∀ i < j, T.coeff i = 0)
    (hrhs : ∀ i < depth, (diffOp j A T).coeff i = 0) :
    ∀ i < j + depth, T.coeff i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases hij : i < j
    · exact hinit i hij
    let k := i - j
    have hk : k + j = i := by dsimp [k]; omega
    have hkd : k < depth := by omega
    have hz := first_shifted_coefficient A T j k (fun l hl => ih l (by omega) (by omega))
    rw [hrhs k hkd] at hz
    have hprod : (A j).coeff 0 * ((k + j).descFactorial j : K) ≠ 0 :=
      mul_ne_zero hlead (hun k hkd)
    exact hk ▸ (mul_eq_zero.mp hz.symm).resolve_left hprod

private theorem coeff_one_product (P Q : K[X]) :
    (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  rw [coeff_mul]
  rw [show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]
  simp

private theorem pow_coeff_zero (H : K[X]) (r : ℕ) :
    (H ^ r).coeff 0 = H.coeff 0 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => simp [pow_succ, mul_coeff_zero, ih]

private theorem coeff_one_power_succ (H : K[X]) (r : ℕ) :
    (H ^ (r + 1)).coeff 1 = (r + 1 : K) * H.coeff 0 ^ r * H.coeff 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, coeff_one_product]
    rw [pow_coeff_zero, ih, pow_succ, Nat.cast_succ]
    ring

/-- Local Taylor coefficients of `T = G^(r+1) V` at a simple root of `G`. -/
theorem two_factor_coefficients (G H V T : K[X]) (y : K) (r : ℕ)
    (hG : taylor y G = X * H) (hT : T = G ^ (r + 1) * V) :
    (taylor y T).coeff (r + 1) = H.coeff 0 ^ (r + 1) * V.eval y ∧
      (taylor y T).coeff (r + 2) =
        H.coeff 0 ^ (r + 1) * V.derivative.eval y +
          (r + 1 : K) * H.coeff 0 ^ r * H.coeff 1 * V.eval y := by
  rw [hT, taylor_mul, taylor_pow, hG, mul_pow, mul_assoc]
  constructor
  · have hc := coeff_X_pow_mul (H ^ (r + 1) * taylor y V) (r + 1) 0
    rw [zero_add] at hc
    rw [hc]
    simp [mul_coeff_zero, pow_coeff_zero]
  · rw [show r + 2 = 1 + (r + 1) by omega, coeff_X_pow_mul, coeff_one_product]
    simp [coeff_one_power_succ, pow_coeff_zero]

/-- If two cofactors agree in value and first derivative at a root of `G`, the
usual correction from a remainder modulo `G` to one modulo `G^2` is unique. -/
theorem cofactor_correction (G V V₀ W : K[X]) (y : K) (hroot : G.eval y = 0)
    (hder : G.derivative.eval y ≠ 0) (hv : V = V₀ + G * W) :
    W.eval y = (V.derivative.eval y - V₀.derivative.eval y) / G.derivative.eval y := by
  rw [hv, derivative_add, derivative_mul]
  simp only [eval_add, eval_mul, hroot, zero_mul, add_zero]
  field_simp
  ring

/-- Scalar identity turning the second ordinary jet into the Euler cofactor
constraint. The geometric right-hand side and top two operator coefficients
are supplied by the actual coset equation in the companion proof. -/
theorem second_jet_ratio (j m y a b : K) (hy : y ≠ 0) (hy1 : y ≠ 1)
    (h : b + (j + 1) ^ 2 / (2 * y) * a =
        ((m + 1) / y - 2 / (y - 1)) * a) (h2 : (2 : K) ≠ 0) :
    2 * y * (y - 1) * b =
      ((2 * (m + 1) - (j + 1) ^ 2) * (y - 1) - 4 * y) * a := by
  have hu : y - 1 ≠ 0 := sub_ne_zero.mpr hy1
  have he := congrArg (fun v => 2 * y * (y - 1) * v) h
  change 2 * y * (y - 1) * _ = 2 * y * (y - 1) * _ at he
  field_simp [hy, hu, h2] at he
  linear_combination he

/-- Falling powers of an arbitrary Euler operator. -/
noncomputable def fallingOp (D : K[X] → K[X]) (T : K[X]) : ℕ → K[X]
  | 0 => T
  | k + 1 => D (fallingOp D T k) - C (k : K) * fallingOp D T k

private theorem XaddOne_pow_derivative (k : ℕ) :
    (X + 1 : K[X]) * derivative ((X + 1) ^ k) = C (k : K) * (X + 1) ^ k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_pow_succ]
    simp only [derivative_add, derivative_X, derivative_one, add_zero, mul_one]
    rw [pow_succ]
    push_cast
    ring

/-- On writing the local parameter as `1+u`, the falling powers of the
Euler operator are exactly ordinary derivatives multiplied by a power. -/
theorem fallingOp_XaddOne (H : K[X]) (k : ℕ) :
    fallingOp (fun P => (X + 1) * derivative P) H k =
      (X + 1) ^ k * (derivative^[k] H) := by
  induction k with
  | zero => simp [fallingOp]
  | succ k ih =>
    rw [fallingOp, ih, derivative_mul, Function.iterate_succ_apply', pow_succ]
    calc
      _ = ((X + 1 : K[X]) * derivative ((X + 1) ^ k)) * (derivative^[k] H) +
          (X + 1) ^ k * (X + 1) * derivative (derivative^[k] H) -
          C (k : K) * ((X + 1) ^ k * (derivative^[k] H)) := by ring
      _ = _ := by rw [XaddOne_pow_derivative]; ring

/-- The binomial change `Y=y*(1+u)^J` conjugates the two Euler operators. -/
theorem Euler_binomial_change (T : K[X]) (J : ℕ) (y : K) :
    (C (J : K) * X * derivative T).comp (C y * (X + 1) ^ J) =
      (X + 1) * derivative (T.comp (C y * (X + 1) ^ J)) := by
  rw [mul_comp, mul_comp, C_comp, X_comp, derivative_comp, derivative_mul]
  simp only [derivative_C, zero_mul, zero_add]
  calc
    _ = C y * (C (J : K) * (X + 1 : K[X]) ^ J) *
        (derivative T).comp (C y * (X + 1) ^ J) := by ring
    _ = _ := by rw [← XaddOne_pow_derivative]; ring

/-- This is the operator part of the all-order cofactor reconstruction. -/
theorem falling_binomial_change (T : K[X]) (J k : ℕ) (y : K) :
    (fallingOp (fun P => C (J : K) * X * derivative P) T k).comp (C y * (X + 1) ^ J) =
      (X + 1) ^ k * (derivative^[k] (T.comp (C y * (X + 1) ^ J))) := by
  rw [← fallingOp_XaddOne]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [fallingOp, sub_comp]
    rw [Euler_binomial_change, mul_comp, C_comp, ih]

/-- Transfer the Euler equation to an ordinary derivative equation after
cancelling the factor `(1+u)^J`. -/
theorem transferred_ordinary_equation (T S : K[X]) (J : ℕ) (y a : K)
    (heq : fallingOp (fun P => C (J : K) * X * derivative P) T J = C a * X * S) :
    derivative^[J] (T.comp (C y * (X + 1) ^ J)) =
      C (a * y) * S.comp (C y * (X + 1) ^ J) := by
  have h := falling_binomial_change T J J y
  rw [heq, mul_comp, mul_comp, C_comp, X_comp] at h
  have hn : ((X + 1 : K[X]) ^ J) ≠ 0 := by
    apply pow_ne_zero
    simpa using (X_add_C_ne_zero (1 : K))
  apply mul_left_cancel₀ hn
  rw [← h, C_mul]
  ring

/-- Each requested coefficient of the transported solution is obtained by
division by just the corresponding falling factorial. -/
theorem forced_ordinary_coefficient (T S : K[X]) (J i : ℕ) (y a : K)
    (heq : fallingOp (fun P => C (J : K) * X * derivative P) T J = C a * X * S)
    (hu : ((i + J).descFactorial J : K) ≠ 0) :
    (T.comp (C y * (X + 1) ^ J)).coeff (i + J) =
      (a * y) * (S.comp (C y * (X + 1) ^ J)).coeff i / ((i + J).descFactorial J : K) := by
  have h := congrArg (fun P : K[X] => P.coeff i) (transferred_ordinary_equation T S J y a heq)
  simp only [coeff_iterate_derivative, coeff_C_mul, nsmul_eq_mul] at h
  apply (eq_div_iff hu).mpr
  rwa [mul_comm]

/-- A computed remainder above the capacity of the cofactor disproves the
claimed support once the branch has fixed the congruence. -/
theorem reject_by_remainder_degree (G V rem : K[X]) (h : ℕ) (hG : G.Monic)
    (hV : V.degree < (G ^ h).degree) (hrem : V %ₘ (G ^ h) = rem) :
    rem = V := by
  rwa [(modByMonic_eq_self_iff (hG.pow h)).mpr hV, eq_comm] at hrem

/-- Degree capacity controls for the two strict-Q3 quadratic-sector anchors. -/
theorem strict_q3_four_jet_dimensions :
    6 * 2 ^ 15 ≤ 4 * 235 ^ 2 ∧ 4 * 235 ^ 2 < 7 * 2 ^ 15 ∧
    235 ^ 2 = 47 * 1175 ∧ 1175 - (47 + 1) * 23 = 71 ∧
    3 * 23 ≤ 71 ∧ 71 < 4 * 23 ∧
    6 * 2 ^ 22 ≤ 4 * 2629 ^ 2 ∧ 4 * 2629 ^ 2 < 7 * 2 ^ 22 ∧
    2629 ^ 2 = 239 * 28919 ∧ 28919 - (239 + 1) * 119 = 359 ∧
    3 * 119 ≤ 359 ∧ 359 < 4 * 119 := by decide

/-- The strict third-quarter control survives the first-jet degree cutoff
but is in the range of the second-jet cutoff. -/
theorem strict_q3_two_jet_dimensions :
    6 * 2 ^ 20 ≤ 4 * 1335 ^ 2 ∧ 4 * 1335 ^ 2 < 7 * 2 ^ 20 ∧
      1335 ^ 2 = 89 * 20025 ∧ 55 + 165 = 220 ∧
      20025 - (89 + 1) * 220 = 225 ∧ 220 ≤ 225 ∧ 225 < 2 * 220 := by decide

end Yamamura.Research.CosetCofactorJets
