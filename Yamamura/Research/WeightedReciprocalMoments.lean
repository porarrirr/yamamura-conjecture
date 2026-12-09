module

public import Yamamura.Research.WeightedReciprocalJet
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Divisibility.Units
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public noncomputable section

open Finset Polynomial
open scoped Function

namespace Yamamura.Research.WeightedReciprocalMoments

variable {R : Type*} [CommRing R]

private theorem iterate_derivative_linear_mul (u : R) (S : R[X]) (k : ℕ) :
    (derivative^[k]) ((1-C u*X)*S) =
      (1-C u*X)*(derivative^[k]) S - C ((k : R)*u)*(derivative^[k-1]) S := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_sub, derivative_mul,
      derivative_sub, derivative_one, derivative_C_mul, derivative_X, mul_one,
      zero_sub, derivative_C_mul, Function.iterate_succ_apply' derivative k S]
    cases k with
    | zero => simp; ring
    | succ k =>
      simp only [Nat.add_one_sub_one]
      rw [← Function.iterate_succ_apply' derivative k S]
      simp only [Nat.cast_add, Nat.cast_one, add_mul, C_add, one_mul]
      ring

private def geomPolynomial (u : R) (N : ℕ) : R[X] :=
  ∑ i ∈ range N, (C u*X)^i

private theorem geom_polynomial_mul (u : R) (N : ℕ) (hu : u^N = 1) :
    (1-C u*X)*geomPolynomial u N = 1-X^N := by
  rw [mul_comm, geomPolynomial, geom_sum_mul_neg, mul_pow, ← C_pow, hu, C_1, one_mul]

private theorem nat_dvd_desc (N k : ℕ) : N ∣ Nat.descFactorial N (k+1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.descFactorial_succ]; exact dvd_mul_of_dvd_right ih _

private theorem eval_iterate_geom_dvd (u : R) (N : ℕ) (hu : u^N = 1)
    (hu1 : IsUnit (1-u)) (k : ℕ) :
    (N : R) ∣ ((derivative^[k]) (geomPolynomial u N)).eval 1 := by
  induction k with
  | zero =>
    have he := congrArg (fun Q : R[X] => Q.eval 1) (geom_polynomial_mul u N hu)
    simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, mul_one, eval_pow,
      one_pow, sub_self] at he
    apply hu1.dvd_mul_left.mp
    simp [he]
  | succ k ih =>
    have he := congrArg (fun Q : R[X] => Q.eval 1)
      (congrArg (derivative^[k+1]) (geom_polynomial_mul u N hu))
    rw [iterate_derivative_linear_mul, iterate_derivative_sub,
      iterate_derivative_one (Nat.succ_pos k), zero_sub, iterate_derivative_X_pow_eq_C_mul] at he
    simp only [eval_mul, eval_sub, eval_one, eval_C, eval_X, mul_one, eval_pow,
      one_pow, eval_neg, Nat.add_one_sub_one] at he
    have hdesc : (N : R) ∣ (Nat.descFactorial N (k+1) : R) := by
      obtain ⟨z,hz⟩ := nat_dvd_desc N k
      exact ⟨(z:R), by rw [hz, Nat.cast_mul]⟩
    have hleft := dvd_add (dvd_neg.mpr hdesc)
      (dvd_mul_of_dvd_right ih (((k+1 : ℕ) : R)*u))
    exact hu1.dvd_mul_left.mp ((sub_eq_iff_eq_add.mp he).symm ▸ hleft)

/-- Every falling-factorial moment of a nonidentity geometric block is
divisible by the block length, without dividing by a factorial. -/
theorem falling_moment_dvd (u : R) (N : ℕ) (hu : u^N = 1)
    (hu1 : IsUnit (1-u)) (k : ℕ) :
    (N : R) ∣ ∑ i ∈ range N, (Nat.descFactorial i k : R)*u^i := by
  have h := eval_iterate_geom_dvd u N hu hu1 k
  simp only [geomPolynomial, mul_pow, ← C_pow, iterate_derivative_sum,
    iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul, eval_finsetSum,
    eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at h
  simpa only [mul_comm] using h

private theorem cast_mul_desc (i k : ℕ) :
    (i : R)*(Nat.descFactorial i k : R) =
      (Nat.descFactorial i (k+1) : R)+(k : R)*(Nat.descFactorial i k : R) := by
  by_cases h : k ≤ i
  · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h]
    ring
  · have hlt : i < k := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt,
      Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : i < k+1)]
    simp

/-- The ordinary weighted moments are likewise divisible by the block
length; this does not require the residue characteristic to exceed k. -/
theorem power_mul_falling_moment_dvd (u : R) (N : ℕ) (hu : u^N = 1)
    (hu1 : IsUnit (1-u)) (j k : ℕ) :
    (N : R) ∣ ∑ i ∈ range N, (i : R)^j*(Nat.descFactorial i k : R)*u^i := by
  induction j generalizing k with
  | zero => simpa only [pow_zero,one_mul] using falling_moment_dvd u N hu hu1 k
  | succ j ih =>
    have hsplit :
        (∑ i ∈ range N, (i : R)^(j+1)*(Nat.descFactorial i k : R)*u^i) =
          (∑ i ∈ range N, (i : R)^j*(Nat.descFactorial i (k+1) : R)*u^i) +
          (k : R)*(∑ i ∈ range N, (i : R)^j*(Nat.descFactorial i k : R)*u^i) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [pow_succ, mul_assoc ((i : R)^j) (i : R), cast_mul_desc]
      ring
    rw [hsplit]
    exact dvd_add (ih (k+1)) (dvd_mul_of_dvd_right (ih k) _)

theorem power_moment_dvd (u : R) (N : ℕ) (hu : u^N = 1)
    (hu1 : IsUnit (1-u)) (j : ℕ) :
    (N : R) ∣ ∑ i ∈ range N, (i : R)^j*u^i := by
  simpa only [Nat.descFactorial_zero, Nat.cast_one, mul_one] using
    power_mul_falling_moment_dvd u N hu hu1 j 0


private def moment (u : R) (N k : ℕ) : R :=
  ∑ i ∈ range N, (i : R)^k*u^i

private theorem reciprocal_truncation {b c P x a : R} (hbc : b*c = 1)
    (hx : (b+P*a)*x = 1) (D : ℕ) :
    x = (∑ k ∈ range D, c*((-P*c)*a)^k) + x*((-P*c)*a)^D := by
  let z := (-P*c)*a
  have hz : (1-z)*x = c := by
    calc
      _ = c*((b+P*a)*x) := by unfold z; rw [← hbc]; ring
      _ = _ := by rw [hx,mul_one]
  change x = (∑ k ∈ range D, c*z^k) + x*z^D
  rw [← mul_sum, ← hz]
  calc
    x = x * ((∑ k ∈ range D, z^k)*(1-z)+z^D) := by
      rw [geom_sum_mul_neg, sub_add_cancel, mul_one]
    _ = _ := by ring

private theorem weighted_truncation (b c P u : R) (N D : ℕ) (x : ℕ → R)
    (hbc : b*c = 1) (hx : ∀ i ∈ range N, (b+P*(i : R))*x i = 1) :
    (∑ i ∈ range N, u^i*x i) =
      (∑ k ∈ range D, (c*(-P*c)^k)*moment u N k) +
      ∑ i ∈ range N, u^i*x i*((-P*c)*(i : R))^D := by
  calc
    _ = ∑ i ∈ range N, u^i *
        ((∑ k ∈ range D, c*((-P*c)*(i : R))^k)+x i*((-P*c)*(i : R))^D) := by
      refine sum_congr rfl fun i hi => ?_
      rw [← reciprocal_truncation hbc (hx i hi) D]
    _ = _ := by
      simp only [mul_add, sum_add_distrib, mul_sum, mul_assoc]
      congr 1
      rw [sum_comm]
      simp only [moment, mul_sum]
      refine sum_congr rfl fun k hk => sum_congr rfl fun i hi => ?_
      rw [mul_pow]
      ring

private theorem moment_zero (u : R) (N : ℕ) (hu : u^N = 1) (hu1 : IsUnit (1-u)) :
    moment u N 0 = 0 := by
  have hg := geom_sum_mul_neg u N
  rw [hu,sub_self,mul_comm] at hg
  have hz := hu1.mul_left_cancel (hg.trans (mul_zero _).symm)
  simpa only [moment,pow_zero,one_mul] using hz

private theorem moment_one (u : R) (N : ℕ) (hu : u^N = 1) (hu1 : IsUnit (1-u)) :
    moment u N 1*(1-u) = -(N : R) := by
  have h := WeightedReciprocalJet.weighted_geometric_identity u N
  have h0 : ∑ i ∈ range N, u^i = 0 := by
    simpa only [moment,pow_zero,one_mul] using moment_zero u N hu hu1
  simp only [hu, h0, mul_one, zero_sub] at h
  rw [moment]
  simp only [pow_one]
  calc
    _ = -1+(1-(N : R)) := h
    _ = _ := by ring

/-- High-precision twisted reciprocal block. This uses all integer
moments rather than a depth induction. The cross-multiplied difference
is divisible by any common divisor of N P² and a sufficiently high
power of P. -/
theorem weighted_reciprocal_congruence (b c P u D₀ : R) (N D : ℕ) (x : ℕ → R)
    (hbc : b*c = 1) (hu : u^N = 1) (hu1 : IsUnit (1-u))
    (hx : ∀ i ∈ range N, (b+P*(i : R))*x i = 1)
    (hA : D₀ ∣ (N : R)*P^2) (hB : D₀ ∣ P^(D+2)) :
    D₀ ∣ (∑ i ∈ range N, u^i*x i)*(1-u) - (N : R)*P*c^2 := by
  rw [weighted_truncation b c P u N (D+2) x hbc hx,
    sum_range_succ', sum_range_succ', moment_zero u N hu hu1]
  simp only [Nat.zero_add, pow_zero, mul_one, mul_zero, add_zero, pow_one]
  have htail : D₀ ∣ ∑ d ∈ range D, c*(-P*c)^(d+1+1)*moment u N (d+1+1) := by
    apply dvd_sum
    intro d hd
    obtain ⟨m,hm⟩ := power_moment_dvd u N hu hu1 (d+1+1)
    apply hA.trans
    refine ⟨c*(-P*c)^d*c^2*m, ?_⟩
    have hm' : moment u N (d+1+1) = (N : R)*m := hm
    rw [hm', show d+1+1 = d+2 by omega, pow_add]
    ring
  have hrem : D₀ ∣ ∑ i ∈ range N, u^i*x i*((-P*c)*(i : R))^(D+2) := by
    apply dvd_sum
    intro i hi
    apply hB.trans
    refine ⟨u^i*x i*(-c*(i : R))^(D+2), ?_⟩
    rw [show (-P*c)*(i : R) = P*(-c*(i : R)) by ring, mul_pow]
    ring
  have hresult := dvd_mul_of_dvd_left (dvd_add htail hrem) (1-u)
  convert hresult using 1
  · linear_combination (c*(-P*c)) * (moment_one u N hu hu1)

/-- The p-power modulus appearing in the weighted block of #293.
Only inverse equations in the chosen coefficient ring are assumed. -/
theorem weighted_prime_power_block (b c u : R) (n p j d : ℕ) (x : ℕ → R)
    (hj : 1 ≤ j) (hbc : b*c = 1)
    (hu : u^(n*p^d) = 1) (hu1 : IsUnit (1-u))
    (hx : ∀ i ∈ range (n*p^d), (b+(p : R)^j*(i : R))*x i = 1) :
    (p : R)^(j+d+1) ∣
      (∑ i ∈ range (n*p^d), u^i*x i)*(1-u) -
        ((n*p^d : ℕ) : R)*(p : R)^j*c^2 := by
  apply weighted_reciprocal_congruence b c ((p : R)^j) u _ (n*p^d) d x hbc hu hu1 hx
  · rw [Nat.cast_mul, Nat.cast_pow, ← pow_mul, mul_assoc, ← pow_add]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : j+d+1 ≤ d+j*2)) _
  · rw [← pow_mul]
    have h := Nat.mul_le_mul_right (d+1) hj
    rw [one_mul] at h
    exact pow_dvd_pow _ (by
      rw [show d+2 = 1+(d+1) by omega,Nat.mul_add,mul_one]
      omega)


/-- Assemble the individual weighted congruences into a polynomial layer.
The polynomials F may encode both the unramified weight and the
ramified difference (X^b-1). No normalization division is needed. -/
theorem weighted_layer_decomposition {ι : Type*} (B : Finset ι)
    (b c : ι → R) (F : ι → R[X]) (u : R)
    (n p j d : ℕ) (x : ι → ℕ → R) (hj : 1 ≤ j)
    (hbc : ∀ z ∈ B, b z*c z = 1)
    (hu : u^(n*p^d) = 1) (hu1 : IsUnit (1-u))
    (hx : ∀ z ∈ B, ∀ i ∈ range (n*p^d),
      (b z+(p : R)^j*(i : R))*x z i = 1) :
    ∃ Q : R[X],
      C (1-u) * (∑ z ∈ B, C (∑ i ∈ range (n*p^d), u^i*x z i)*F z) =
      C ((p : R)^(j+d)) *
        ((∑ z ∈ B, C ((n : R)*(c z)^2)*F z) + C (p : R)*Q) := by
  have hd :
      C ((p : R)^(j+d+1)) ∣
        C (1-u) * (∑ z ∈ B, C (∑ i ∈ range (n*p^d), u^i*x z i)*F z) -
        C ((p : R)^(j+d))*(∑ z ∈ B, C ((n : R)*(c z)^2)*F z) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply dvd_sum
    intro z hz
    obtain ⟨w,hw⟩ := weighted_prime_power_block (b z) (c z) u n p j d (x z)
      hj (hbc z hz) hu hu1 (hx z hz)
    have he : ((n*p^d : ℕ) : R)*(p : R)^j*(c z)^2 =
        (p : R)^(j+d)*((n : R)*(c z)^2) := by
      rw [Nat.cast_mul,Nat.cast_pow,pow_add]
      ring
    let S := ∑ i ∈ range (n*p^d), u^i*x z i
    have hf : (1-u)*S-(p : R)^(j+d)*((n : R)*(c z)^2) =
        (p : R)^(j+d+1)*w := by
      rw [← he, mul_comm (1-u)]
      exact hw
    refine ⟨C w*F z, ?_⟩
    calc
      C (1-u)*(C S*F z) - C ((p : R)^(j+d))*(C ((n : R)*(c z)^2)*F z) =
        C ((1-u)*S-(p : R)^(j+d)*((n : R)*(c z)^2))*F z := by
          simp only [C_sub,C_mul,sub_mul,mul_assoc]
      _ = _ := by rw [hf,C_mul,mul_assoc]
  obtain ⟨Q,hQ⟩ := hd
  refine ⟨Q, ?_⟩
  rw [sub_eq_iff_eq_add.mp hQ,pow_succ,C_mul,mul_add,mul_assoc,add_comm]

end Yamamura.Research.WeightedReciprocalMoments
