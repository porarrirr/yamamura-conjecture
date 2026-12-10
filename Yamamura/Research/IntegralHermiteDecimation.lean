import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Yamamura.Research.IntegralHermiteDecimation

open scoped BigOperators Matrix
open Finset

variable {R : Type*} [CommRing R]

/-- Weighted moment of a row vector. -/
def moment {t : ℕ} (a w v : Fin t → R) (k : ℕ) : R :=
  ∑ i, w i * a i ^ k * v i

private theorem moment_step {t : ℕ} (a w : Fin t → R) (T : R)
    (P : Fin t → ℕ → R) (W : ℕ → R)
    (hP : ∀ i j, T * P i (j+1) = a i * P i j + W j)
    (k j : ℕ) :
    T * moment a w (fun i ↦ P i (j+1)) k =
    moment a w (fun i ↦ P i j) (k+1) + W j * moment a w (fun _ ↦ 1) k := by
  unfold moment
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  calc
    _ = w i * a i ^ k * (T * P i (j+1)) := by ring
    _ = _ := by rw [hP, pow_succ]; ring

/-- Euler jets and weighted value moments differ only by unit powers of
the relative degree. The forcing term disappears below the last moment. -/
theorem jet_eq_moment {t : ℕ} (a w : Fin t → R) (T : R)
    (P : Fin t → ℕ → R) (W : ℕ → R)
    (hP : ∀ i j, T * P i (j+1) = a i * P i j + W j)
    (h0 : ∀ k, k < t-1 → moment a w (fun _ ↦ 1) k = 0)
    {j k : ℕ} (hk : k + j < t) :
    T^j * moment a w (fun i ↦ P i j) k = moment a w (fun i ↦ P i 0) (k+j) := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_assoc, moment_step a w T P W hP,
      h0 k (by omega), mul_zero, add_zero]
    rw [ih (by omega : (k+1)+j<t)]
    congr 1
    omega

private theorem sum_vandermonde_injective {t : ℕ} (a : Fin t → R)
    (ha : ∀ i j, i < j → IsUnit (a j-a i)) (v : Fin t → R)
    (hv : ∀ k : Fin t, ∑ i, a i ^ k.val * v i = 0) :
    v = 0 := by
  let M := (Matrix.vandermonde a)ᵀ
  have hM : IsUnit M.det := by
    change IsUnit ((Matrix.vandermonde a)ᵀ.det)
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    apply Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
    intro i _
    exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
      (fun j h ↦ ha i j (Finset.mem_Ioi.mp h))
  have hvec : M *ᵥ v = M *ᵥ 0 := by
    ext k
    simpa [M, Matrix.mulVec, dotProduct, Matrix.vandermonde] using hv k
  exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).mpr hM) hvec

/-- Unit-weight Vandermonde transform of the recurrence, over a ring
that need not be a domain. -/
theorem zero_jets_iff {t : ℕ} (a w : Fin t → R) (T : R)
    (P : Fin t → ℕ → R) (W : ℕ → R)
    (hP : ∀ i j, T * P i (j+1) = a i * P i j + W j)
    (h0 : ∀ k, k < t-1 → moment a w (fun _ ↦ 1) k = 0)
    (hT : IsUnit T) (hw : ∀ i, IsUnit (w i))
    (ha : ∀ i j, i < j → IsUnit (a j-a i)) :
    (∀ i, P i 0 = 0) ↔ ∀ j : Fin t, moment a w (fun i ↦ P i j.val) 0 = 0 := by
  constructor
  · intro h j
    have hJ := jet_eq_moment a w T P W hP h0 (j:=j.val) (k:=0) (by simp)
    rw [show moment a w (fun i ↦ P i 0) (0+j.val) = 0 by simp [moment,h]] at hJ
    exact (hT.pow _).mul_right_injective (hJ.trans (mul_zero _).symm)
  · intro h i
    have M (j : Fin t) : moment a w (fun i ↦ P i 0) j.val = 0 := by
      have hJ := jet_eq_moment a w T P W hP h0 (j:=j.val) (k:=0) (by simp)
      rw [h j, mul_zero, zero_add] at hJ
      exact hJ.symm
    let v (i : Fin t) := w i * P i 0
    have hv : ∀ j : Fin t, ∑ i, a i^j.val * v i = 0 := by
      intro j
      unfold moment at M
      simpa only [v, mul_left_comm, mul_assoc] using M j
    have hVi := congrFun (sum_vandermonde_injective a ha v hv) i
    change w i * P i 0 = 0 at hVi
    exact (hw i).mul_right_injective (hVi.trans (mul_zero _).symm)

private theorem map_moment {S : Type*} [CommRing S] (f : R →+* S)
    {t : ℕ} (a w v : Fin t → R) (k : ℕ) :
    f (moment a w v k) = moment (fun i ↦ f (a i)) (fun i ↦ f (w i)) (fun i ↦ f (v i)) k := by
  simp [moment, map_sum, map_mul, map_pow]

/-- Equality of the two content ideals, not merely an equivalence of
vanishing in a residue field. In particular every prime-power level
gives the same divisibility test. -/
theorem rows_mem_ideal_iff_jets {t : ℕ} (I : Ideal R) (a w : Fin t → R) (T : R)
    (P : Fin t → ℕ → R) (W : ℕ → R)
    (hP : ∀ i j, T * P i (j+1) = a i * P i j + W j)
    (h0 : ∀ k, k < t-1 → moment a w (fun _ ↦ 1) k = 0)
    (hT : IsUnit T) (hw : ∀ i, IsUnit (w i))
    (ha : ∀ i j, i < j → IsUnit (a j-a i)) :
    (∀ i, P i 0 ∈ I) ↔ ∀ j : Fin t, moment a w (fun i ↦ P i j.val) 0 ∈ I := by
  let f := Ideal.Quotient.mk I
  have hQ := zero_jets_iff (fun i ↦ f (a i)) (fun i ↦ f (w i)) (f T)
    (fun i j ↦ f (P i j)) (fun j ↦ f (W j))
    (fun i j ↦ by simpa only [map_mul, map_add] using congrArg f (hP i j))
    (fun k hk ↦ by simpa only [map_moment, map_one, map_zero] using congrArg f (h0 k hk))
    (hT.map f) (fun i ↦ (hw i).map f)
    (fun i j h ↦ by simpa only [map_sub] using (ha i j h).map f)
  simpa only [← map_moment, Ideal.Quotient.eq_zero_iff_mem, f] using hQ

/-- Canonical finite-difference weights in increasing offset order. -/
def alternatingWeights (d : ℕ) (i : Fin (d+1)) : R :=
  (-1 : R)^(d-i.val) * (d.choose i.val : R)

theorem alternating_moments_zero {d k : ℕ} (hk : k < d) :
    moment (fun i : Fin (d+1) ↦ (i.val : R)) (alternatingWeights d) (fun _ ↦ 1) k = 0 := by
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := R) hk) 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  unfold moment alternatingWeights
  simp only [mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (-1 : R)^(d-i)*(d.choose i : R)*(i:R)^k)]
  simpa only [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, Pi.zero_apply] using h

private theorem factorial_cast_isUnit {d m : ℕ} (hm : m ≤ d)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ d → IsUnit (k : R)) : IsUnit ((m.factorial : ℕ) : R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact (h _ (by omega) hm).mul (ih (by omega))

theorem alternatingWeights_isUnit {d : ℕ} (h : ∀ k : ℕ, 1 ≤ k → k ≤ d → IsUnit (k : R))
    (i : Fin (d+1)) : IsUnit (alternatingWeights (R := R) d i) := by
  have H : IsUnit (((d.choose i.val * i.val.factorial * (d-i.val).factorial : ℕ)) : R) := by
    rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
    exact factorial_cast_isUnit (le_refl _) h
  simp only [Nat.cast_mul] at H
  exact (isUnit_one.neg.pow _).mul (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left H))

/-- In the harmonic ordering r=t−i, the Vandermonde abscissae are i.
Inverting their differences and the degree suffices for every ideal. -/
theorem integral_harmonic_order {d : ℕ} (I : Ideal R)
    (P : Fin (d+1) → ℕ → R) (W : ℕ → R)
    (hP : ∀ i j, ((d+1 : ℕ) : R) * P i (j+1) = (i.val : R) * P i j + W j)
    (hUnits : ∀ k : ℕ, 1 ≤ k → k ≤ d+1 → IsUnit (k : R)) :
    (∀ i, P i 0 ∈ I) ↔
      ∀ j : Fin (d+1),
        moment (fun i : Fin (d+1) ↦ (i.val : R)) (alternatingWeights d) (fun i ↦ P i j.val) 0 ∈ I := by
  apply rows_mem_ideal_iff_jets I _ _ _ P W hP
  · intro k hk
    exact alternating_moments_zero (by omega : k < d)
  · exact hUnits _ (by omega) (le_refl _)
  · exact alternatingWeights_isUnit (fun k h1 h2 ↦ hUnits k h1 (by omega))
  · intro i j h
    have hh : i.val < j.val := h
    rw [← Nat.cast_sub hh.le]
    exact hUnits _ (by omega) (by omega)

/-- An integral evaluation grid with unit differences recovers coefficient
content modulo every ideal. This is the scalar-extraction step for a
one-parameter norm pencil. -/
theorem coefficient_mem_ideal_iff_values {t : ℕ} (I : Ideal R)
    (a v : Fin t → R) (ha : ∀ i j, i < j → IsUnit (a j-a i)) :
    (∀ i, v i ∈ I) ↔ ∀ j, (∑ i, a j ^ i.val * v i) ∈ I := by
  let f := Ideal.Quotient.mk I
  have hU : ∀ i j, i < j → IsUnit (f (a j)-f (a i)) := by
    intro i j h
    simpa only [map_sub] using (ha i j h).map f
  constructor
  · intro hv j
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f (∑ i, a j ^ i.val * v i) = 0
    rw [map_sum]
    apply sum_eq_zero
    intro i _
    have hvi : f (v i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hv i)
    rw [map_mul, hvi, mul_zero]
  · intro H i
    let M := Matrix.vandermonde (fun j ↦ f (a j))
    have hM : IsUnit M.det := by
      change IsUnit (Matrix.vandermonde (fun j ↦ f (a j))).det
      rw [Matrix.det_vandermonde]
      apply Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
      intro i _
      exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
        (fun j h ↦ hU i j (Finset.mem_Ioi.mp h))
    have he : M *ᵥ (fun i ↦ f (v i)) = M *ᵥ 0 := by
      ext j
      simpa [M, Matrix.mulVec, dotProduct, Matrix.vandermonde, map_sum, map_mul, map_pow]
        using (Ideal.Quotient.eq_zero_iff_mem.mpr (H j) :
        f (∑ i, a j ^ i.val * v i) = 0)
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (congrFun (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M).mpr hM) he) i)

open Polynomial

/-- Euler derivative as an integral linear endomorphism. -/
noncomputable def euler : Module.End R R[X] where
  toFun P := X * derivative P
  map_add' P Q := by simp [mul_add]
  map_smul' r P := by simp

theorem coeff_euler (P : R[X]) (k : ℕ) : (euler P).coeff k = (k : R)*P.coeff k := by
  cases k with
  | zero => simp [euler]
  | succ k => simp [euler, coeff_X_mul, coeff_derivative, mul_comm]

private theorem euler_monomial (k : ℕ) (a : R) :
    euler (monomial k a) = monomial k ((k : R)*a) := by
  ext i
  rw [coeff_euler]
  by_cases h : k = i
  · subst i
    simp
  · simp [coeff_monomial, h]

private theorem euler_C (a : R) : euler (C a) = 0 := by simp [euler]

/-- For row r=t−i in a power-basis grouping, the degree-zero coefficient
is allowed only when i=0. The other coefficients are harmonic terms
cleared by the common numerator b. -/
noncomputable def harmonicRow {d : ℕ} (m : ℕ) (c : Fin (d+1) → R)
    (A : Fin (d+1) → ℕ → R) (i : Fin (d+1)) : R[X] :=
  C (c i) + ∑ k ∈ range m, monomial (k+1) (A i k)

noncomputable def geomPositive (m : ℕ) (b : R) : R[X] :=
  ∑ k ∈ range m, monomial (k+1) b

/-- The common-source Euler recurrence for the actual decimated
coefficient shape, allowing a common denominator-clearing scalar. -/
theorem harmonic_row_recurrence {d m : ℕ} (c : Fin (d+1) → R)
    (A : Fin (d+1) → ℕ → R) (b : R)
    (hC : ∀ i, (i.val : R)*c i = 0)
    (hA : ∀ i k, k < m →
      ((((d+1 : ℕ) : R) * ((k+1 : ℕ) : R))-(i.val : R))*A i k = b)
    (i : Fin (d+1)) :
    ((d+1 : ℕ) : R) • euler (harmonicRow m c A i) =
      (i.val : R) • harmonicRow m c A i + geomPositive m b := by
  calc
    _ = ∑ k ∈ range m, monomial (k+1)
        (((d+1 : ℕ) : R) * (((k+1 : ℕ) : R)* A i k)) := by
      simp only [harmonicRow, map_add, euler_C, zero_add, map_sum, smul_sum,
        euler_monomial, smul_monomial, smul_eq_mul]
    _ = ∑ k ∈ range m, monomial (k+1) ((i.val : R)* A i k + b) := by
      refine sum_congr rfl fun k hk ↦ congrArg (monomial (k+1)) ?_
      linear_combination hA i k (mem_range.mp hk)
    _ = _ := by
      simp [harmonicRow, geomPositive, smul_add, smul_sum, smul_monomial, smul_C, smul_eq_mul,
        hC, map_add, sum_add_distrib]

/-- A single polynomial replaces the full row vector at every ideal
depth; the first d+1 Euler jets are sufficient. -/
noncomputable def compressed {d : ℕ} (P : Fin (d+1) → R[X]) : R[X] :=
  ∑ i, alternatingWeights (R:=R) d i • P i

theorem polynomial_euler_ideal_iff {d : ℕ} (I : Ideal R) (y : R)
    (P : Fin (d+1) → R[X]) (G : R[X])
    (hP : ∀ i, ((d+1 : ℕ) : R) • euler (P i) = (i.val : R) • P i + G)
    (hUnits : ∀ k : ℕ, 1 ≤ k → k ≤ d+1 → IsUnit (k : R)) :
    (∀ i, (P i).eval y ∈ I) ↔
      ∀ j : Fin (d+1), ((euler ^ j.val) (compressed P)).eval y ∈ I := by
  let S (i : Fin (d+1)) (j : ℕ) := ((euler ^ j) (P i)).eval y
  let W (j : ℕ) := ((euler ^ j) G).eval y
  have hS (i : Fin (d+1)) (j : ℕ) :
      ((d+1 : ℕ) : R) * S i (j+1) = (i.val : R) * S i j + W j := by
    have eq := congrArg (fun A : R[X] ↦ ((euler ^ j) A).eval y) (hP i)
    simpa only [map_add, LinearMap.map_smul, eval_add, eval_smul, smul_eq_mul,
      S, W, pow_succ, mul_apply_eq_comp] using eq
  have h := integral_harmonic_order I S W hS hUnits
  simpa only [S, compressed, pow_zero, one_apply_eq_self, map_sum, LinearMap.map_smul,
    eval_finsetSum, eval_smul, smul_eq_mul, moment, mul_one] using h

private theorem small_cast_unit {p b a : ℕ} (hp : Nat.Prime p) (ha : 0 < a) (h : a < p) :
    IsUnit (a : ZMod (p^b)) := by
  apply (ZMod.isUnit_iff_coprime _ _).mpr
  have H : p.Coprime a := hp.coprime_iff_not_dvd.mpr (fun H ↦ (not_le_of_gt h) (Nat.le_of_dvd ha H))
  exact H.symm.pow_right _

/-- Exact p-power content by scalar samples at 0, …, t−1, for a
coefficient vector of length t≤p. This also works with b=0. -/
theorem integer_grid_divisibility {p b t : ℕ} (hp : Nat.Prime p) (ht : t ≤ p)
    (v : Fin t → ℤ) :
    (∀ i, ((p^b : ℕ) : ℤ) ∣ v i) ↔
      ∀ j : Fin t, ((p^b : ℕ) : ℤ) ∣ ∑ i, (j.val : ℤ)^i.val * v i := by
  let a (i : Fin t) : ZMod (p^b) := i.val
  have hU : ∀ i j, i < j → IsUnit (a j-a i) := by
    intro i j h
    have hh : i.val < j.val := h
    unfold a
    rw [← Nat.cast_sub hh.le]
    exact small_cast_unit hp (by omega) (by omega)
  have h := coefficient_mem_ideal_iff_values
    (⊥ : Ideal (ZMod (p^b))) a (fun i ↦ (v i : ZMod (p^b))) hU
  simp only [Ideal.mem_bot] at h
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast]
  exact h

private theorem sum_harmonic_block_index (d m : ℕ) (f : ℕ → R) :
    (∑ i : Fin (d+1), ∑ k ∈ range m, f ((d+1)*(k+1)-i.val)) =
      ∑ j ∈ range ((d+1)*m), f (j+1) := by
  classical
  rw [← Finset.sum_product']
  let t := d+1
  have hT : 0 < t := by omega
  apply Finset.sum_bij (fun v _ ↦ t*(v.2+1)-(v.1.val+1))
  · intro v hv
    have hk := Finset.mem_range.mp (Finset.mem_product.mp hv).2
    exact Finset.mem_range.mpr (by
      have hp := Nat.mul_le_mul_left t (show v.2+1 ≤ m by omega)
      have hi : v.1.val < t := v.1.isLt
      have hpos : 0 < t*(v.2+1) := Nat.mul_pos hT (by omega)
      change t*(v.2+1)-(v.1.val+1) < t*m
      omega)
  · intro u hu v hv he
    change t*(u.2+1)-(u.1.val+1) = t*(v.2+1)-(v.1.val+1) at he
    have huN : u.1.val < t := u.1.isLt
    have hvN : v.1.val < t := v.1.isLt
    have hk : u.2 = v.2 := by
      rcases lt_trichotomy u.2 v.2 with h | h | h
      · have hh := Nat.mul_le_mul_left t (show u.2+1 ≤ v.2 by omega)
        have hp : 0 < t*(u.2+1) := Nat.mul_pos hT (by omega)
        rw [Nat.mul_succ t v.2] at he
        omega
      · exact h
      · have hh := Nat.mul_le_mul_left t (show v.2+1 ≤ u.2 by omega)
        have hp : 0 < t*(v.2+1) := Nat.mul_pos hT (by omega)
        rw [Nat.mul_succ t u.2] at he
        omega
    have hi : u.1 = v.1 := by
      rw [hk] at he
      have hmul : t ≤ t*(v.2+1) := (by simpa using Nat.mul_le_mul_left t (show 1 ≤ v.2+1 by omega))
      exact Fin.ext (by omega)
    exact Prod.ext hi hk
  · intro j hj
    have hjl := Finset.mem_range.mp hj
    change j < t*m at hjl
    let k := j/t
    let r := j%t
    have hr : r < t := Nat.mod_lt _ hT
    have hJ : t*k+r = j := Nat.div_add_mod j t
    have hk : k < m := by
      by_contra! h
      have hh := Nat.mul_le_mul_left t h
      omega
    let i : Fin (d+1) := ⟨t-1-r,by omega⟩
    refine ⟨(i,k),Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hk⟩,?_⟩
    change t*(k+1)-(t-1-r+1)=j
    rw [Nat.mul_succ]
    omega
  · intro v _
    have hv : v.1.val < t := v.1.isLt
    have hm : t ≤ t*(v.2+1) := by
      simpa using Nat.mul_le_mul_left t (show 1 ≤ v.2+1 by omega)
    change f (t*(v.2+1)-v.1.val) = f (t*(v.2+1)-(v.1.val+1)+1)
    congr 1
    omega

/-- The rows used by the Euler recurrence are exactly the power-basis
grouping of a length-(tm) harmonic polynomial, after multiplying by y=x^t. -/
theorem harmonic_grouping_identity {d m : ℕ} (c x : R) (A : ℕ → R) :
    let t := d+1
    let y := x^t
    y*(c+∑ j ∈ range (t*m), A (j+1)*x^(j+1)) =
      ∑ i : Fin (d+1), x^(t-i.val) *
        (harmonicRow m (fun i ↦ if i.val=0 then c else 0)
          (fun i k ↦ A (t*(k+1)-i.val)) i).eval y := by
  let t := d+1
  let y := x^t
  change y*(c+∑ j ∈ range (t*m), A (j+1)*x^(j+1)) = _
  have hC : (∑ i : Fin (d+1), x^(t-i.val)*(if i.val=0 then c else 0)) = y*c := by
    rw [Finset.sum_eq_single (0 : Fin (d+1))]
    · simp [y]
    · intro i _ hi
      have h : i.val ≠ 0 := fun H ↦ hi (Fin.ext H)
      simp [h]
    · simp
  have hTerm (i : Fin (d+1)) (k : ℕ) :
      x^(t-i.val)*(A (t*(k+1)-i.val)*y^(k+1))
        = y*(A (t*(k+1)-i.val)*x^(t*(k+1)-i.val)) := by
    dsimp [y]
    rw [← pow_mul]
    have hi : i.val < t := i.isLt
    have hm : t ≤ t*(k+1) := by
      simpa using Nat.mul_le_mul_left t (show 1 ≤ k+1 by omega)
    calc
      _ = A (t*(k+1)-i.val)*x^((t-i.val)+t*(k+1)) := by rw [pow_add]; ring
      _ = A (t*(k+1)-i.val)*x^(t+(t*(k+1)-i.val)) := by
        rw [show (t-i.val)+t*(k+1)=t+(t*(k+1)-i.val) by omega]
      _ = _ := by rw [pow_add]; ring
  simp only [harmonicRow, eval_add, eval_C, eval_finsetSum, eval_monomial, mul_add, mul_sum,
    sum_add_distrib]
  rw [hC]
  have hTerm' (i : Fin (d+1)) (k : ℕ) :
      x^(d+1-i.val)*(A ((d+1)*k+(d+1)*1-i.val)*(x^(d+1))^(k+1)) =
        y*(A (t*(k+1)-i.val)*x^(t*(k+1)-i.val)) := by
    rw [← Nat.mul_add]
    exact hTerm i k
  simp_rw [hTerm', ← mul_sum]
  rw [sum_harmonic_block_index d m (fun j ↦ A j*x^j)]

/-- Content orders add in a product after normalizing each factor by
a power of a nonzero uniformizer. The proof only needs a reduction map
to a domain whose kernel contains that uniformizer. -/
theorem product_uniformizer_content {S : Type*} [IsDomain R] [CommRing S] [IsDomain S]
    {ι : Type*} (I : Finset ι) (p : R) (hp : p ≠ 0)
    (f : R →+* S) (hf : f p = 0)
    (P Q : ι → R[X]) (a : ι → ℕ)
    (hP : ∀ i ∈ I, P i = C (p^a i)*Q i)
    (hQ : ∀ i ∈ I, (Q i).map f ≠ 0) :
    let m := ∑ i ∈ I, a i
    C (p^m) ∣ (∏ i ∈ I, P i) ∧ ¬ C (p^(m+1)) ∣ (∏ i ∈ I, P i) := by
  classical
  let m := ∑ i ∈ I, a i
  have hPow (J : Finset ι) : (∏ i ∈ J, p^a i) = p^(∑ i ∈ J, a i) := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert i J hi ih => rw [prod_insert hi, sum_insert hi, pow_add, ih]
  have hW : (∏ i ∈ I, C (p^a i)) = C (p^m) := by
    rw [← map_prod, hPow I]
  have hFactor : (∏ i ∈ I, P i) = C (p^m)*(∏ i ∈ I, Q i) := by
    calc
      _ = ∏ i ∈ I, C (p^a i)*Q i := prod_congr rfl hP
      _ = _ := by rw [prod_mul_distrib,hW]
  refine ⟨⟨_,hFactor⟩,?_⟩
  intro hd
  obtain ⟨B,hB⟩ := hd
  rw [hFactor, pow_succ, C_mul, mul_assoc] at hB
  have hQB : (∏ i ∈ I, Q i) = C p * B :=
    mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero _ hp)) hB
  have hNZ : (∏ i ∈ I, (Q i).map f) ≠ 0 := Finset.prod_ne_zero_iff.mpr hQ
  apply hNZ
  rw [← Polynomial.map_prod, hQB, Polynomial.map_mul, Polynomial.map_C, hf, C_0, zero_mul]

/-- Grouped polynomials for the actual harmonic coefficient pattern
when b is any common multiple of 1,...,(d+1)m. -/
noncomputable def integralHarmonicRow (d m b : ℕ) (i : Fin (d+1)) : R[X] :=
  harmonicRow m (fun i ↦ if i.val=0 then (b : R) else 0)
    (fun i k ↦ ((b/((d+1)*(k+1)-i.val) : ℕ) : R)) i

/-- The single-polynomial Hermite ideal criterion specialized to the
denominator-cleared actual coefficients. -/
theorem integral_harmonic_jets_iff {d m b : ℕ} (I : Ideal R) (y : R)
    (hb : ∀ k : ℕ, 1 ≤ k → k ≤ (d+1)*m → k ∣ b)
    (hU : ∀ k : ℕ, 1 ≤ k → k ≤ d+1 → IsUnit (k : R)) :
    (∀ i, (integralHarmonicRow d m b i).eval y ∈ I) ↔
      ∀ j : Fin (d+1),
        ((euler^j.val) (compressed (integralHarmonicRow d m b))).eval y ∈ I := by
  apply polynomial_euler_ideal_iff I y _ (geomPositive m (b : R)) _ hU
  intro i
  apply harmonic_row_recurrence
  · intro j
    split
    · rename_i h
      simp [h]
    · simp
  · intro j k hk
    let t := d+1
    let l := t*(k+1)-j.val
    have hj : j.val < t := j.isLt
    have hmul : t ≤ t*(k+1) := by
      simpa using Nat.mul_le_mul_left t (show 1 ≤ k+1 by omega)
    have hs : 1 ≤ l := by dsimp [l]; omega
    have hle : l ≤ t*m := by
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (by omega))
    have H := Nat.mul_div_cancel' (hb l hs hle)
    have hcast : (l : R) = (t : R)*((k+1 : ℕ) : R)-(j.val : R) := by
      dsimp [l]
      rw [Nat.cast_sub (by omega), Nat.cast_mul]
    change ((t : R)*((k+1 : ℕ) : R)-(j.val : R))*((b/l : ℕ) : R) = (b : R)
    rw [← hcast, ← Nat.cast_mul, H]

end Yamamura.Research.IntegralHermiteDecimation
