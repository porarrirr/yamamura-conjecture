module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Factorization.Root
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public section

namespace Yamamura.Research.PolylogRootWindows

open scoped BigOperators

/-- A primitive Gaussian representation supplies a square root of minus one
at every odd prime divisor of the represented integer. -/
theorem residue_root_of_neg_one {p : ℕ} [Fact p.Prime]
    {a b : ZMod p} (hb : b ≠ 0) (h : a^2+b^2=0) :
    (a/b)^2 = -1 := by
  field_simp
  linear_combination h

theorem prime_divisor_not_three_mod_four {p : ℕ} [Fact p.Prime]
    {a b : ZMod p} (hb : b ≠ 0) (h : a^2+b^2=0) :
    p % 4 ≠ 3 := by
  apply ZMod.exists_sq_eq_neg_one_iff.mp
  refine ⟨a/b, ?_⟩
  simpa [pow_two] using (residue_root_of_neg_one hb h).symm

/-- Integer identity for one odd-prime lift of a square root of minus one. -/
theorem hensel_square_step {p m c k t : ℤ} (hm : p ∣ m)
    (h : c^2+1=m*k) (hk : p ∣ k+2*c*t) :
    p*m ∣ (c+t*m)^2+1 := by
  obtain ⟨u, hu⟩ := hm
  obtain ⟨v, hv⟩ := hk
  refine ⟨v+t^2*u, ?_⟩
  calc
    (c+t*m)^2+1 = m*(k+2*c*t)+t^2*m*m := by linear_combination h
    _ = p*m*(v+t^2*u) := by rw [hv]; linear_combination (t^2*m)*hu

/-- Inversion reverses the geometric sign, including zeros. -/
theorem inversion_reverses_sign {K : Type*} [Field K] {χ : K →*₀ ℤ}
    {z b : K} (hz : z ≠ 0) (hb : b ≠ 0)
    (hχ : χ z = 1) (hm : χ (-1) = -1) :
    χ ((z⁻¹-1)/b) = -χ ((z-1)/b) := by
  have he : (z⁻¹-1)/b = (-1)*z⁻¹*((z-1)/b) := by
    field_simp
    ring
  have hi : χ z⁻¹ = 1 := by
    calc
      χ z⁻¹ = χ z⁻¹ * χ z := by rw [hχ, mul_one]
      _ = χ (z⁻¹*z) := (map_mul χ _ _).symm
      _ = 1 := by rw [inv_mul_cancel₀ hz, map_one]
  rw [he, map_mul, map_mul, hi, hm]
  simp

/-- The modular square pairing changes the geometric argument to its inverse. -/
theorem power_inverse_of_dvd_sum {K : Type*} [Field K] {x : K} (hx : x ≠ 0)
    {M a b : ℕ} (hM : x^M=1) (hs : M ∣ a+b) :
    x^a = (x^b)⁻¹ := by
  obtain ⟨j, hj⟩ := hs
  apply mul_right_cancel₀ (pow_ne_zero b hx)
  rw [← pow_add, hj, pow_mul, hM, one_pow, inv_mul_cancel₀ (pow_ne_zero b hx)]

/-- Actual Band-2 polynomial factor behind the normalized root product. -/
theorem band_two_factors {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (z : K) :
    z+z^2/2 = (1/2)*z*(z+2) := by
  field_simp
  ring

theorem geometric_fraction {K : Type*} [Field K] (n : ℕ) {z : K} (hz : z ≠ 1) :
    (∑ i ∈ Finset.range n, z^i) = (z^n-1)/(z-1) := by
  exact (eq_div_iff (sub_ne_zero.mpr hz)).mpr (geom_sum_mul z n)

theorem zero_period (M s : ℕ) : M ∣ s^2 ↔ Nat.ceilRoot 2 M ∣ s :=
  Nat.dvd_pow_iff_ceilRoot_dvd (by decide)

theorem zero_period_large {M : ℕ} (hM : 0 < M) :
    M ≤ (Nat.ceilRoot 2 M)^2 := by
  have hn : Nat.ceilRoot 2 M ≠ 0 :=
    Nat.ceilRoot_ne_zero.mpr ⟨by decide, hM.ne'⟩
  exact Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hn) _)
    (Nat.dvd_ceilRoot_pow (by decide))

/-- Count both signs without discarding the non-unit root classes. -/
theorem exact_sign_split {S : Type*} [Fintype S] (r : S ≃ S) (f : S → ℤ)
    (hval : ∀ x, f x = -1 ∨ f x = 0 ∨ f x = 1)
    (hpair : ∀ x, f (r x) = -f x) :
    2 * ((Finset.univ.filter fun s => f s = -1).card) +
      ((Finset.univ.filter fun s => f s = 0).card) = Fintype.card S := by
  classical
  have hnp : (Finset.univ.filter fun s => f s = -1).card =
      (Finset.univ.filter fun s => f s = 1).card := by
    refine Finset.card_bij (fun x _ => r x) ?_ ?_ ?_
    · intro x hx
      have hxx := (Finset.mem_filter.mp hx).2
      simp [hpair, hxx]
    · intro x _ y _ h
      exact r.injective h
    · intro x hx
      have hxx := (Finset.mem_filter.mp hx).2
      have hc := hpair (r.symm x)
      rw [r.apply_symm_apply, hxx] at hc
      exact ⟨r.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, r.apply_symm_apply _⟩
  have hflt : (Finset.univ.filter fun s => f s ≠ 0) =
      (Finset.univ.filter fun s => f s = -1) ∪ (Finset.univ.filter fun s => f s = 1) := by
    ext x
    rcases hval x with h|h|h <;> simp [h]
  have hd : Disjoint (Finset.univ.filter fun s => f s = -1)
      (Finset.univ.filter fun s => f s = 1) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    omega
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S))
    (fun s => f s = 0)
  rw [hflt, Finset.card_union_of_disjoint hd, Finset.card_univ] at htot
  omega

/-- Uniform Band-2 margin for all roots in the selected interval. -/
theorem band_two_window {T s A : ℝ} (hn : 0 ≤ T) (hlo : T ≤ s)
    (hhi : s ≤ (21/20)*T) (hA : (2/5)*T^2 < A)
    (hB : A ≤ (1/2)*T^2) :
    2*A ≤ s^2 ∧ s^2 < 3*A := by
  have hs : 0 ≤ s := hn.trans hlo
  have h₀ := mul_le_mul hlo hlo hn hs
  have h₁ := mul_le_mul hhi hhi hs (by positivity : 0 ≤ (21/20 : ℝ)*T)
  constructor <;> nlinarith [sq_nonneg T]

theorem detector_scale_exponent : (11 : ℚ) * (1 - 10/11) = 1 := by norm_num

/-- No independence is needed to pass from average detector count to a
positive fraction of classes with many detectors. -/
theorem many_detectors_fraction {q : Type*} [Fintype q] (hits : q → ℕ)
    {m : ℕ} (hm : 0 < m) (hmax : ∀ x, hits x ≤ m)
    (hmean : 2*m*Fintype.card q ≤ 5*(∑ x, hits x)) :
    Fintype.card q ≤ 4 * (Finset.univ.filter fun x => m ≤ 5*hits x).card := by
  classical
  have hp (x : q) : 5*hits x ≤ m + 4*m * (if m ≤ 5*hits x then 1 else 0) := by
    by_cases h : m ≤ 5*hits x
    · have h' : 5*hits x ≤ 5*m := Nat.mul_le_mul_left _ (hmax x)
      simp [h]
      omega
    · simp [h]
      omega
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset q))
    (fun x _ => hp x)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Finset.sum_boole] at hs
  have hh : m*Fintype.card q ≤
      m*(4*(Finset.univ.filter fun x => m ≤ 5*hits x).card) := by
    nlinarith [hs]
  exact le_of_mul_le_mul_left hh hm

end Yamamura.Research.PolylogRootWindows
