import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Unbundled.Basic

open scoped BigOperators

namespace Yamamura.Research.ShortPalindromicGap

theorem reflected_interval {K : Type*} [AddCommMonoid K]
    (p n : Nat) (hn : n < p) (g : Nat → K) :
    (∑ j ∈ Finset.Ico 1 (n+1), g (p-j)) =
      ∑ j ∈ Finset.Ico (p-n) p, g j := by
  apply Finset.sum_bij' (fun j _ => p-j) (fun j _ => p-j)
  · intro j hj
    simp only [Finset.mem_Ico] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ico] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    omega
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    omega
  · intro j hj
    rfl

noncomputable def reflectSum {K : Type*} [Field K] (p n : Nat) (z : K) : K :=
  ∑ j ∈ Finset.Ico 1 (n+1), (j : K)⁻¹ * (z^j + z^(p-j))

theorem complement_reflect_sum {K : Type*} [Field K]
    (p n : Nat) (hn : n < p) (hp : (p : K) = 0) (z : K) :
    reflectSum p n z = reflectSum p (p-n-1) z := by
  let g : Nat → K := fun j => (j:K)⁻¹ * z^j
  have haux (m : Nat) (hm : m < p) :
      reflectSum p m z =
        (∑ j ∈ Finset.Ico 1 (m+1), g j) - ∑ j ∈ Finset.Ico (p-m) p, g j := by
    simp only [reflectSum, mul_add, Finset.sum_add_distrib, sub_eq_add_neg]
    congr 1
    rw [← reflected_interval p m hm g, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjp : j ≤ p := by
      simp only [Finset.mem_Ico] at hj
      omega
    have hc : ((p-j : Nat):K) = -(j:K) := by
      rw [Nat.cast_sub hjp, hp, zero_sub]
    simp [g, hc]
  have hnd : p-n-1 < p := by omega
  rw [haux n hn, haux (p-n-1) hnd,
      show p-(p-n-1) = n+1 by omega,
      show p-n-1+1 = p-n by omega]
  have hn₁ := Finset.sum_Ico_consecutive g
    (show 1 ≤ n+1 by omega) (show n+1 ≤ p by omega)
  have hd₁ := Finset.sum_Ico_consecutive g
    (show 1 ≤ p-n by omega) (show p-n ≤ p by omega)
  apply sub_eq_sub_iff_add_eq_add.mpr
  exact hn₁.trans hd₁.symm

noncomputable def harmonicValue {K : Type*} [Field K] (n : Nat) (z : K) : K :=
  1 + ∑ j ∈ Finset.Ico 1 (n+1), (j : K)⁻¹*z^j

theorem trace_reflectSum {K : Type*} [Field K] (p m : Nat) (hm : m < p)
    (z : K) (hz : z ≠ 0) :
    harmonicValue m z + z^p*harmonicValue m z⁻¹ =
      1+z^p+reflectSum p m z := by
  have hs :
      z^p * (∑ j ∈ Finset.Ico 1 (m+1), (j:K)⁻¹*(z⁻¹)^j) =
        ∑ j ∈ Finset.Ico 1 (m+1), (j:K)⁻¹*z^(p-j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjp : j ≤ p := by
      simp only [Finset.mem_Ico] at hj
      omega
    rw [pow_sub₀ z hz hjp, inv_pow]
    ring
  simp only [harmonicValue, reflectSum, mul_add, mul_one, Finset.sum_add_distrib, hs]
  ring

theorem short_trace {K : Type*} [Field K] (p n : Nat) (hn : n < p) (hp : (p:K) = 0)
    (z : K) (hz : z ≠ 0) (horder : z^n = 1) :
    harmonicValue n z + z^(p-n)*harmonicValue n z⁻¹ =
      harmonicValue (p-n-1) z + z^(p-n)*harmonicValue (p-n-1) z⁻¹ := by
  have hpow : z^(p-n) = z^p := by rw [pow_sub₀ z hz hn.le, horder, inv_one, mul_one]
  rw [hpow, trace_reflectSum p n hn z hz, trace_reflectSum p (p-n-1) (by omega) z hz,
    complement_reflect_sum p n hn hp z]

theorem inverse_contact_iff_short {K : Type*} [Field K] (p n : Nat) (hn : n < p)
    (hp : (p:K) = 0) (z : K) (hz : z ≠ 0) (horder : z^n = 1)
    (hcontact : harmonicValue n z = 0) :
    harmonicValue n z⁻¹ = 0 ↔
      harmonicValue (p-n-1) z + z^(p-n)*harmonicValue (p-n-1) z⁻¹ = 0 := by
  rw [← short_trace p n hn hp z hz horder, hcontact, zero_add, mul_eq_zero]
  simp [pow_ne_zero _ hz]

/-- Comparison of the first and last coefficients
in two short residue blocks. -/
theorem matched_block_extremes {K : Type*} [Field K] (s c : K) (hs : s ≠ 0)
    (h1 : 1+c/s=0) (h2 : 1/s+c=0) : s*s=1 := by
  have h1' := congrArg (fun z : K => z*s) h1
  have h2' := congrArg (fun z : K => z*s) h2
  simp only [add_mul, one_mul, div_mul_cancel₀ _ hs, zero_mul] at h1'
  simp only [add_mul, div_mul_cancel₀ _ hs, zero_mul] at h2'
  calc
    s*s = (-c)*s := congrArg (fun z : K => z*s) (eq_neg_of_add_eq_zero_left h1')
    _ = -(c*s) := neg_mul _ _
    _ = 1 := (eq_neg_of_add_eq_zero_left h2').symm

/-- In the normalized band b=p−2 the inverse trace shortens
to x+x^(p−1). -/
theorem top_minus_one_trace {K : Type*} [Field K]
    (p : Nat) (hp' : 3 ≤ p) (hp : (p : K) = 0) (z : K) :
    reflectSum p (p-2) z = z + z^(p-1) := by
  rw [complement_reflect_sum p (p-2) (by omega) hp z,
    show p-(p-2)-1 = 1 by omega]
  have hI : Finset.Ico 1 2 = {1} := by decide
  simp [reflectSum, hI]

/-- The four consecutive residue segments in the
short complement give a square-root relative-degree budget. -/
theorem four_segment_budget (a b c d t : Nat)
    (h : a*(a+1)+b*(b+1)+c*(c+1)+d*(d+1) ≤ 2*t) :
    (a+b+c+d)^2 + 4*(a+b+c+d) ≤ 8*t := by
  nlinarith [two_mul_le_add_sq a b, two_mul_le_add_sq a c,
    two_mul_le_add_sq a d, two_mul_le_add_sq b c,
    two_mul_le_add_sq b d, two_mul_le_add_sq c d]

end Yamamura.Research.ShortPalindromicGap
