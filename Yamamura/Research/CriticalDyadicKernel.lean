module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! The dyadic coefficient obstruction for the curve of harmonic critical values.
All statements allow an arbitrary field of characteristic two. -/

@[expose] public section
namespace Yamamura.Research.CriticalDyadicKernel

open Polynomial

variable {K : Type*} [Field K] [CharP K 2]

/-- Only adjacent pairs of coefficients contribute, at even degrees. -/
noncomputable def paired (f : K[X]) : K[X] :=
  f + X * derivative f + X * (X * derivative f)

private theorem two : (2 : K) = 0 := by
  simpa using (CharP.cast_eq_zero K 2)

private theorem twice (a : K) : a + a = 0 := by
  rw [← two_mul, two, zero_mul]

theorem coeff_odd (f : K[X]) (j : ℕ) : (paired f).coeff (2*j+1) = 0 := by
  simp only [paired, coeff_add, coeff_X_mul, coeff_derivative]
  rw [Nat.cast_mul, Nat.cast_ofNat, two, zero_mul, zero_add, mul_one, twice, zero_add]
  cases j with
  | zero => simp
  | succ k =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega, coeff_X_mul, coeff_derivative]
    simp [two, twice]

theorem coeff_even (f : K[X]) (j : ℕ) :
    (paired f).coeff (2*j+2) = f.coeff (2*j+2) + f.coeff (2*j+1) := by
  simp only [paired, coeff_add, coeff_X_mul, coeff_derivative, Nat.cast_add,
    Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, two, zero_mul, zero_add, twice,
    mul_zero, mul_one, add_zero]

/-- The cleared mod-four logarithm identity, including the two possible
coefficients of the multiple of X^n - 1. -/
def LogIdentity (n : ℕ) (f : K[X]) (b c a d : K) : Prop :=
  paired f + X * paired f + X * (X * paired f) =
    (C b + X * (C (b+c) + X * (C (b+c) + X * C b))) +
      (X^n - 1) * (C a + X * C d)

private theorem first_six {n : ℕ} (hn : 6 ≤ n) (f : K[X]) (hf : f.coeff 0 = 0)
    {b c a d : K} (h : LogIdentity n f b c a d) :
    b = 0 ∧ c = 0 ∧ a = 0 ∧ d = 0 := by
  have h0 : (paired f).coeff 0 = 0 := by simp [paired, hf]
  have h1 : (paired f).coeff 1 = 0 := coeff_odd f 0
  have h3 : (paired f).coeff 3 = 0 := coeff_odd f 1
  have h5 : (paired f).coeff 5 = 0 := coeff_odd f 2
  unfold LogIdentity at h
  rw [sub_mul, one_mul] at h
  have haux (j : ℕ) (hj : j ≤ 5) := by
    have t := congrArg (fun p : K[X] => p.coeff j) h
    simp only [coeff_add, coeff_sub, coeff_X_pow_mul', ite_eq_right (show ¬ n ≤ j by omega),
      zero_sub] at t
    exact t
  have t0 := haux 0 (by decide)
  have t1 := haux 1 (by decide)
  have t2 := haux 2 (by decide)
  have t3 := haux 3 (by decide)
  have t4 := haux 4 (by decide)
  have t5 := haux 5 (by decide)
  norm_num [coeff_X_mul, coeff_C, h0, h1, h3, h5] at t0 t1 t2 t3 t4 t5
  constructor
  · linear_combination -t3 + t4 - t5
  refine ⟨?_, ?_, ?_⟩
  · linear_combination t3 - t2
  · linear_combination t0 - t3 + t4 - t5
  · linear_combination t1 - t2 + t4 - t5


/-- An indicator on the roots of unity has coefficients with the displayed
Frobenius law. The identity then forces a constant on every nonzero index.
No Galois stability assumption on the subset is required. -/
theorem kernel {n : ℕ} (hn : 6 ≤ n) (hodd : n % 2 = 1)
    (f : K[X]) (hf : f.coeff 0 = 0)
    (hsq : ∀ i : ℕ, 2*i < n → f.coeff (2*i) = f.coeff i ^ 2)
    {b c a d : K} (h : LogIdentity n f b c a d) :
    b = 0 ∧ c = 0 ∧ a = 0 ∧ d = 0 ∧
      ∀ i : ℕ, 0 < i → i < n → f.coeff i = f.coeff 1 := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := first_six hn f hf h
  have hg : paired f = 0 := by
    unfold LogIdentity at h
    simp only [map_zero, mul_zero, add_zero] at h
    have hh : (1 + X + X*X) * paired f = 0 := by
      rw [add_mul, add_mul, one_mul, mul_assoc, h]
    refine (mul_eq_zero.mp hh).resolve_left ?_
    intro hx
    have ht := congrArg (fun p : K[X] => p.coeff 0) hx
    simp at ht
  have he (j : ℕ) : f.coeff (2*j+2) = f.coeff (2*j+1) := by
    have ht := coeff_even f j
    rw [hg, coeff_zero] at ht
    exact add_right_cancel (ht.symm.trans (twice _).symm)
  have hfix : f.coeff 1 ^ 2 = f.coeff 1 :=
    (hsq 1 (by omega)).symm.trans (he 0)
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi hlt
    by_cases h1 : i = 1
    · rw [h1]
    let j := (i + 1) / 2
    have hj : 0 < j ∧ j < i ∧ 2*j < n := by unfold j; omega
    have ht : f.coeff (2*j) = f.coeff 1 := by
      rw [hsq _ hj.2.2, ih _ hj.2.1 hj.1 (by omega), hfix]
    by_cases h2 : i = 2*j
    · rw [h2, ht]
    have hh := he (j-1)
    rw [show 2*(j-1)+2 = 2*j by omega, show 2*(j-1)+1 = i by unfold j at *; omega] at hh
    exact hh.symm.trans ht


/-- Apply the kernel calculation to a Fourier expansion of a branch subset.
The polynomial takes one value at every nontrivial nth root. -/
theorem indicator {n : ℕ} (hn : 6 ≤ n) (hodd : n % 2 = 1)
    (f : K[X]) (hf : f.coeff 0 = 0) (hdeg : f.natDegree < n) (S : Finset K)
    (hexp : ∀ i : ℕ, i < n → f.coeff i = ∑ x ∈ S, (x⁻¹)^i)
    {b c a d : K} (h : LogIdentity n f b c a d) :
    b = 0 ∧ ∀ x : K, x^n = 1 → x ≠ 1 → f.eval x = f.coeff 1 := by
  have hsq (i : ℕ) (hi : 2*i < n) : f.coeff (2*i) = f.coeff i ^ 2 := by
    rw [hexp _ hi, hexp i (by omega), mul_comm 2 i]
    change _ = frobenius K 2 (∑ x ∈ S, (x⁻¹)^i)
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => pow_mul x⁻¹ i 2
  obtain ⟨hb, _, _, _, he⟩ := kernel hn hodd f hf hsq h
  refine ⟨hb, ?_⟩
  intro x hx hx1
  have hgeom : ∑ i ∈ Finset.range n, x^i = 0 :=
    (mul_eq_zero.mp ((geom_sum_mul x n).trans (sub_eq_zero.mpr hx))).resolve_right
      (sub_ne_zero.mpr hx1)
  have hs : ∑ i ∈ Finset.range n, f.coeff i * x^i + f.coeff 1 =
      f.coeff 1 * ∑ i ∈ Finset.range n, x^i := by
    rw [Finset.mul_sum]
    have hn' : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_erase_add _ _ hn', ← Finset.sum_erase_add _
      (fun i => f.coeff 1 * x^i) hn', hf, zero_mul, add_zero, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    obtain ⟨hi0, hi'⟩ := Finset.mem_erase.mp hi
    rw [he i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hi')]
  rw [hgeom, mul_zero] at hs
  rw [eval_eq_sum_range' hdeg]
  exact add_right_cancel (hs.trans (twice _).symm)

end Yamamura.Research.CriticalDyadicKernel
