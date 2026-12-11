module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section

namespace Yamamura.Research.HarmonicNumeratorOverlap

/-- Coefficient extraction from the numerator overlap yields a kernel;
    any nonzero coordinate makes every maximal minor vanish. -/
theorem minor_zero_of_overlap {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (v : Fin n → F) (i : Fin n)
    (hv : v i ≠ 0) (h : A.mulVec v = 0) (rows : Fin n → Fin m) :
    (A.submatrix rows id).det = 0 := by
  by_contra hm
  have hu : IsUnit (A.submatrix rows id) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hm)
  have hh : (A.submatrix rows id).mulVec v = (A.submatrix rows id).mulVec 0 := by
    ext j
    simpa [Matrix.mulVec, Matrix.submatrix] using congrFun h (rows j)
  exact hv (congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hu hh) i)

/-- A Euclidean remainder with a scaled divisor preserves a common root. -/
theorem common_root_remainder {F : Type*} [Field F]
    (A B C R : Polynomial F) (z : F) (u : F)
    (h : A = (Polynomial.C u * B) * C + R)
    (ha : A.eval z = 0) (hb : B.eval z = 0) : R.eval z = 0 := by
  rw [h] at ha
  simpa [hb] using ha

/-- Splitting a composite modulus does not require coprime child moduli. -/
theorem prime_support_split (p a b : ℕ) (hp : p.Prime) (hab : p ∣ a*b) :
    p ∣ a ∨ p ∣ b :=
  hp.dvd_mul.mp hab

/-- Extending the clipped interval inserts zeros by multiplication, but the
    newly admitted interpolation point must be nonzero. -/
theorem incompatible_overlap {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    (A B L : Polynomial F) (f : ι → F) (hf : Function.Injective f)
    (hz : ∀ i, (A*L).eval (f i) = B.eval (f i))
    (hd : max (A*L).natDegree B.natDegree < Fintype.card ι)
    (z : F) (hL : L.eval z = 0) (hB : B.eval z ≠ 0) : False := by
  have he : A*L = B := Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hf hz hd
  apply hB
  rw [← he]
  simp [hL]

/-- Exact threshold after the last excluded quotient offset. -/
theorem digit_bound (t q r M : ℤ) (ht : 1 ≤ t)
    (hq : t+M+2 ≤ 2*q) (hr : t-q+2 ≤ r) :
    t^2+(M+3)*t+2-M ≤ 2*(t*q+r) := by
  have hprod : 0 ≤ (t-1)*(2*q-t-M-2) := mul_nonneg (by omega) (by omega)
  nlinarith

theorem high_quotient_bound (t b M : ℤ) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (htM : M+3 ≤ t) (hb : t^2+1 ≤ b) :
    t^2+(M+3)*t+2-M ≤ 2*b := by
  have hprod : 0 ≤ t*(t-M-3) := mul_nonneg ht (by omega)
  nlinarith

theorem defect_anchor :
    3824042917977 % 18 = 9 ∧
    6 * (2:ℕ)^83 ≤ 4 * 3824042917977^2 ∧
    4 * 3824042917977^2 < 7 * (2:ℕ)^83 ∧
    75 * (131:ℕ)^11 ≤ 3824042917977^2 ∧ 3824042917977^2 < 76 * (131:ℕ)^11 ∧
    (60*107 : ℕ)%131 ≠ (119*119 : ℕ)%131 := by norm_num

end Yamamura.Research.HarmonicNumeratorOverlap
