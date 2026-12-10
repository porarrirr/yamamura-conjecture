module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div

public section

set_option autoImplicit false

namespace Yamamura.Research.SplitNormOneBands

open Polynomial Finset

/-- An orbit whose order is coprime to p−1 has norm one, without requiring
that its degree be the entire leading harmonic digit. -/
theorem orbit_product_one {R : Type*} [CommMonoid R] {p f d : ℕ}
    (hp : 2 ≤ p) (x : R) (hx : x^d = 1)
    (hc : d.Coprime (p-1)) (hd : d ∣ p^f-1) :
    (∏ i ∈ range f, x^(p^i)) = 1 := by
  have hpow : 0 < p^f := pow_pos (by omega) _
  have hsum : (∑ i ∈ range f, p^i) * (p-1) = p^f-1 := by
    have H := geom_sum_mul_add (p-1) f
    rw [show p-1+1 = p by omega] at H
    omega
  have huv : d ∣ ∑ i ∈ range f, p^i := hc.dvd_mul_right.mp (hsum ▸ hd)
  obtain ⟨a, ha⟩ := huv
  rw [prod_pow_eq_pow_sum, ha, pow_mul, hx, one_pow]

section Polynomial
variable {K : Type*} [Field K]

/-- The short harmonic polynomial H_b divided by X and made monic
when the denominators are units. -/
noncomputable def shortMonic (K : Type*) [Field K] (b : ℕ) : K[X] :=
  ∑ j ∈ range b, monomial j ((b : K) / ((j+1 : ℕ) : K))

theorem shortMonic_coeff (b j : ℕ) :
    (shortMonic K b).coeff j =
      if j < b then (b : K) / ((j+1 : ℕ) : K) else 0 := by
  classical
  simp [shortMonic, coeff_monomial, Finsupp.single_apply]

theorem shortMonic_monic_degree {b : ℕ} (hb : 0 < b) (hbu : (b : K) ≠ 0) :
    (shortMonic K b).Monic ∧ (shortMonic K b).natDegree = b-1 := by
  have ht : (shortMonic K b).coeff (b-1) = 1 := by
    rw [shortMonic_coeff, ite_eq_left (by omega), show b-1+1=b by omega, div_self hbu]
  have hd : (shortMonic K b).natDegree ≤ b-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [shortMonic_coeff, ite_eq_right (by omega)]
  have he := natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [ht]; exact one_ne_zero)
  exact ⟨by rw [Monic,← coeff_natDegree,he,ht],he⟩

theorem shortMonic_const {b : ℕ} (hb : 0 < b) :
    (shortMonic K b).coeff 0 = (b : K) := by
  simp [shortMonic, coeff_monomial, Finsupp.single_apply, hb]

/-- Two factors with constant −1 cannot exhaust the leading harmonic
polynomial: its constant is b, not 1. -/
theorem norm_one_saturation {b : ℕ} (hb : 0 < b) (hb1 : (b : K) ≠ 1)
    (A B : K[X]) (hA : A.coeff 0 = -1) (hB : B.coeff 0 = -1) :
    shortMonic K b ≠ A*B := by
  intro h
  apply hb1
  rw [← shortMonic_const (K := K) hb, h, mul_coeff_zero, hA, hB, neg_one_mul, neg_neg]

/-- The sum-of-orbit-degrees capacity is strict when both orbits
have norm one and the leading harmonic constant is not one. -/
theorem norm_one_pair_strict_capacity {b f : ℕ} (hb : 0 < b) (hb1 : (b : K) ≠ 1)
    (hpm : (shortMonic K b).Monic) (hpd : (shortMonic K b).natDegree = b-1)
    (A B : K[X]) (ha : A.Monic) (hb' : B.Monic)
    (had : A.natDegree = f) (hbd : B.natDegree = f)
    (hA : A.coeff 0 = -1) (hB : B.coeff 0 = -1) (hdiv : A*B ∣ shortMonic K b) :
    2*f < b-1 := by
  obtain ⟨T,hT⟩ := hdiv
  have hTm : T.Monic := (ha.mul hb').of_mul_monic_left (hT ▸ hpm)
  have hdeg : b-1 = f+f+T.natDegree := by
    rw [← hpd,hT,(ha.mul hb').natDegree_mul hTm,ha.natDegree_mul hb',had,hbd]
  have hTpos : 0 < T.natDegree := by
    by_contra! h
    have he : T.natDegree = 0 := by omega
    have hT1 : T = 1 := hTm.natDegree_eq_zero.mp he
    exact norm_one_saturation hb hb1 A B hA hB (by simpa [hT1] using hT)
  omega

/-- If only a monic linear complementary factor is left, its root is −b. -/
theorem norm_one_linear_complement {b : ℕ} (hb : 0 < b)
    (A B C : K[X]) (hA : A.coeff 0 = -1) (hB : B.coeff 0 = -1)
    (hC : C.Monic) (hd : C.natDegree = 1) (h : shortMonic K b = A*B*C) :
    (shortMonic K b).eval (-(b : K)) = 0 := by
  have hCb : C.coeff 0 = b := by
    rw [← shortMonic_const (K := K) hb, h, mul_coeff_zero, mul_coeff_zero, hA, hB]
    simp
  have hCshape : C = X + Polynomial.C (b : K) := by
    rw [hC.eq_X_add_C hd, hCb]
  rw [h, hCshape]
  simp

end Polynomial

section Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every row all of whose entries are p-divisible contributes one
factor p to the determinant, with no assumption on the remaining rows. -/
theorem pow_dvd_det_of_rows {R : Type*} [CommRing R] (p : R) (s : Finset ι) (A : Matrix ι ι R)
    (h : ∀ i ∈ s, ∀ j, p ∣ A i j) :
    p^s.card ∣ A.det := by
  classical
  let d : ι → R := fun i ↦ if i ∈ s then p else 1
  let U : Matrix ι ι R := fun i j ↦ if hi : i ∈ s then
    Classical.choose (h i hi j) else A i j
  have hAU : A = Matrix.diagonal d * U := by
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hi : i ∈ s
    · simpa [d,U,hi] using (Classical.choose_spec (h i hi j))
    · simp [d,U,hi]
  have hdet : (Matrix.diagonal d).det = p^s.card := by
    rw [Matrix.det_diagonal]
    simp [d]
  rw [hAU, Matrix.det_mul, hdet]
  exact dvd_mul_right _ _

/-- Lifted row reduction is allowed: a row operation matrix prime to p
cannot fake the p-power contributed by the reduced zero rows. -/
theorem pow_dvd_det_of_lifted_rows (p : ℤ) (s : Finset ι)
    (A B : Matrix ι ι ℤ) (hcop : IsCoprime p B.det)
    (h : ∀ i ∈ s, ∀ j, p ∣ (B*A) i j) :
    p^s.card ∣ A.det := by
  have hd := pow_dvd_det_of_rows p s (B*A) h
  rw [Matrix.det_mul] at hd
  exact (hcop.pow_left).dvd_of_dvd_mul_left hd

/-- Two polynomial rows vanishing at the target force a derivative
zero as well as determinant zero. A constant invertible row reduction
can produce these rows from a two-dimensional nullspace. -/
theorem eval_det_derivative_zero_of_rows {K : Type*} [Field K] (a : K)
    (s : Finset ι) (A : Matrix ι ι K[X]) (hs : 2 ≤ s.card)
    (h : ∀ i ∈ s, ∀ j, (A i j).eval a = 0) :
    A.det.derivative.eval a = 0 := by
  have hd := pow_dvd_det_of_rows (X - C a) s A
    (fun i hi j ↦ dvd_iff_isRoot.mpr (h i hi j))
  have h2 : (X - C a : K[X])^2 ∣ A.det :=
    (pow_dvd_pow _ hs).trans hd
  exact dvd_iff_isRoot.mp (by simpa using pow_sub_one_dvd_derivative_of_pow_dvd h2)

end Matrix

/-- A cyclotomic height bound strictly below 2p^phi rules out a split
candidate in a digit >=2 when the band exponent is at least phi. -/
theorem exponent_lt_of_cyclotomic_height {p q e phi b value : ℕ}
    (hp : 1 ≤ p) (hb : 2 ≤ b) (hband : b*p^e ≤ q^2)
    (hdiv : q^2 ≤ value) (hheight : value < 2*p^phi) : e < phi := by
  by_contra! H
  have hp' : p^phi ≤ p^e := Nat.pow_le_pow_right hp H
  have hlow : 2*p^e ≤ b*p^e := Nat.mul_le_mul_right _ hb
  have hhigh : 2*p^phi ≤ 2*p^e := Nat.mul_le_mul_left _ hp'
  omega

/-- The strict-Q3 control passes the old relative-splitting congruence
and degree-capacity tests; arithmetic alone had not excluded it. -/
theorem strict_Q3_split_control :
    let q : ℕ := 1291
    let p : ℕ := 135119
    let n := q*q
    6*2^20 ≤ 4*n ∧ 4*n < 7*2^20 ∧
      12*p ≤ n ∧ n < 13*p ∧ n < p^2 ∧
      p^5 % n = 1 ∧ p % q ≠ 1 ∧ 2*5 ≤ 12-1 := by decide

end Yamamura.Research.SplitNormOneBands
