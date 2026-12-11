module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

public section

namespace Yamamura.Research

/-- The dilogarithm term is anti-invariant after multiplying the harmonic
value by the norm-one torsion root. -/
theorem norm_one_dilog_term_cancels {K : Type*} [Field K] {x l : K}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    x * l / (x-1) + x⁻¹ * (x*l) / (x⁻¹-1) = 0 := by
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hx2 : x⁻¹ - 1 ≠ 0 := by
    intro h
    have h' := sub_eq_zero.mp h
    apply hx1
    simpa [h'] using (mul_inv_cancel₀ hx0 : x * x⁻¹ = 1)
  field_simp
  ring

/-- The square-of-logarithm correction descends to the midpoint coordinate. -/
theorem norm_one_log_trace {K : Type*} [Field K] (x u : K) (hx : x ≠ 0) :
    x * ((1-x⁻¹)*u) + x⁻¹ * ((1-x)*u) = (x+x⁻¹-2)*u := by
  field_simp
  ring

/-- Algebraic form of the derivative cancellation in the finite
Mirimanoff identity. -/
theorem norm_one_mirimanoff_derivative {R : Type*} [CommRing R]
    (x b l h k : R) (hb : x*b = k) (hh : (1-x)*h = 1-b) :
    x*(1-x)*l*h + k*(1-x)*l - (1-k)*x*l = 0 := by
  calc
    _ = x*l*((1-x)*h) + k*(1-x)*l - (1-k)*x*l := by ring
    _ = (k-x*b)*l := by rw [hh]; ring
    _ = 0 := by rw [hb]; ring

/-- The quadratic coordinate used in the scalar binomial quotient. -/
theorem norm_one_trace_square {K : Type*} [Field K] (x : K) (hx : x ≠ 0) :
    (1-x)^2 / x = x + x⁻¹ - 2 := by
  field_simp
  ring


/-- With the two half-row conjugates in view, the sum test is not enough:
both finite-log coordinates must separately equal half the constant. -/
theorem norm_one_half_row_pair {K : Type*} [Field K] {y y' a b c : K}
    (hyy : y ≠ y')
    (h1 : c + a + b + (b-a)*y = 0)
    (h2 : c + a + b + (b-a)*y' = 0) :
    a = b ∧ 2*a = -c := by
  have h : (b-a)*(y-y') = 0 := by linear_combination h1 - h2
  have hab : b-a = 0 := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hyy)
  have he : b = a := sub_eq_zero.mp hab
  rw [he] at h1
  refine ⟨he.symm, ?_⟩
  linear_combination h1


open Polynomial in
/-- The last step of the polynomial Mirimanoff argument: a characteristic-p
derivative test with two endpoints, not just evaluation on the prime field. -/
theorem norm_one_zmod_derivative_endpoint {p : ℕ} [Fact p.Prime]
    (P : (ZMod p)[X]) (hdeg : P.natDegree < 2*p)
    (hder : P.derivative = 0) (h0 : P.eval 0 = 0) (h1 : P.eval 1 = 0) :
    P = 0 := by
  have hp : Nat.Prime p := Fact.out
  have hf : ∀ j : ℕ, j ≠ 0 → j ≠ p → P.coeff j = 0 := by
    intro j hj hne
    by_cases hlo : j ≤ P.natDegree
    · have hcast : (j : ZMod p) ≠ 0 := by
        intro hc
        obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff j p).mp hc
        have hsmall : j < 2*p := hlo.trans_lt hdeg
        have hk0 : k ≠ 0 := by
          intro hk0
          apply hj
          simp [hk,hk0]
        have hk1 : k ≠ 1 := by
          intro hk1
          apply hne
          simp [hk,hk1]
        have hk2 : 2 ≤ k := by omega
        have hbound : p*2 ≤ p*k := Nat.mul_le_mul_left p hk2
        omega
      have he := congrArg (fun q : (ZMod p)[X] => q.coeff (j-1)) hder
      change P.derivative.coeff (j-1) = (0 : (ZMod p)[X]).coeff (j-1) at he
      rw [coeff_derivative, show j-1+1=j by omega, coeff_zero] at he
      have hc : ((j-1 : ℕ) : ZMod p) + 1 = (j : ZMod p) := by
        have hn : j-1+1=j := by omega
        simpa only [Nat.cast_add, Nat.cast_one] using
          congrArg (fun u : ℕ => (u : ZMod p)) hn
      rw [hc] at he
      exact (mul_eq_zero.mp he).resolve_right hcast
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hpoly : P = C (P.coeff 0) + C (P.coeff p) * X^p := by
    ext j
    by_cases j0 : j = 0
    · subst j
      simp [hp.ne_zero.symm]
    · by_cases jp : j = p
      · subst j
        simp [coeff_C, hp.ne_zero]
      · simp [coeff_C, j0,jp,hf j j0 jp]
  have hc0 : P.coeff 0 = 0 := P.coeff_zero_eq_eval_zero.trans h0
  have hcp : P.coeff p = 0 := by
    rw [hpoly] at h1
    simpa [hc0] using h1
  rw [hpoly, hc0, hcp]
  simp


/-- Two scalar traces determine the norm, including its angular unit after
division by the common stationary depth. -/
theorem norm_one_norm_from_two_traces {R : Type*} [CommRing R] (s a b : R) :
    4*(s^2-4)*(a^2+s*a*b+b^2) =
      (s^2-4)*(2*a+s*b)^2 -
        (2*(s*a+(s^2-2)*b)-s*(2*a+s*b))^2 := by
  ring

end Yamamura.Research
